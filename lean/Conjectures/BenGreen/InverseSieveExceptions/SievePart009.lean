import Conjectures.BenGreen.InverseSieveExceptions.SievePart008

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- PeriodCost
/-!
The absolute period loss is polynomial in the full modulus. In particular, the fourth power of the product of all small primes pays for both spectator and energy suprema.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {Q L H : ℕ} {B P E : Finset ℕ}

lemma oneSup_le (hp : primeList P) : oneSup P ≤ (massOf P:ℝ)^2 := by
  have h : 2^P.card ≤ massOf P :=
    (prod_const (s:=P) (2:ℕ)).symm.trans_le
      (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p he => (hp p he).two_le))
  rw [oneSup,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma period_pos (hq : 0 < Q) (hb : primeList B) (hp : primeList P) (he : primeList E) :
    0 < totalMod Q B P E :=
  Nat.mul_pos (Nat.mul_pos hq (pow_pos (massOf_pos hb) _))
    (Nat.mul_pos (massOf_pos hp) (massOf_pos he))

lemma period_majorant (hq : 0 < Q) (hb : primeList B) (hp : primeList P) (he : primeList E) :
    (massOf B:ℝ)*(oneSup P ^ 2 * oneSup E) ≤ (totalMod Q B P E:ℝ)^4 := by
  have h₁ : 1 ≤ (massOf B:ℝ) := by exact_mod_cast massOf_pos hb
  have h₂ : 1 ≤ (massOf E:ℝ) := by exact_mod_cast massOf_pos he
  have h₃ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have h₄ := oneSup_nn P
  have h₅ := oneSup_nn E
  have h₆ : (massOf B:ℝ) ≤ ((Q:ℝ)*massOf B^2)^4 :=
    (le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans
      ((le_mul_of_one_le_left (by positivity) h₃).trans
        (le_self_pow₀ (one_le_mul_of_one_le_of_one_le h₃ (one_le_pow₀ h₁)) (by decide)))
  simp only [totalMod,Nat.cast_mul,Nat.cast_pow]
  rw [mul_pow _ ((massOf P:ℝ)*massOf E),mul_pow (massOf P:ℝ)]
  refine mul_le_mul h₆ (mul_le_mul ?_ ?_ h₅ (by positivity)) (by positivity) (by positivity)
  · exact (pow_le_pow_left₀ h₄ (oneSup_le hp) 2).trans_eq (by ring)
  · exact (oneSup_le he).trans (pow_le_pow_right₀ h₂ (by decide))

def uniformCost (L H : ℕ) (w : Giant) (D J : ℝ) :=
  2 * (H:ℝ)^5 * J * (L:ℝ)⁻¹ * (w.size*D+4)

lemma windowCost_le (hq : 0 < Q) (hh : totalMod Q B P E ≤ H) (hc : CRTok Q B P E)
    (w : Giant) {J D : ℝ} (hJ : 0 ≤ J) (hD : 0 ≤ D) :
    windowCost L Q B P E w D J ≤ uniformCost L H w D J := by
  let m := totalMod Q B P E
  have h : (massOf B:ℝ)*(oneSup P^2*oneSup E) * m ≤ (H:ℝ)^5 := by
    refine (mul_le_mul_of_nonneg_right (period_majorant hq hc.pB hc.pP hc.pE)
      (Nat.cast_nonneg m)).trans ?_
    rw [show (totalMod Q B P E:ℝ)^4*m = (m:ℝ)^5 by ring]
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hh) _
  calc
    _ = ((massOf B:ℝ)*(oneSup P^2*oneSup E)*m) * (2*J*(L:ℝ)⁻¹*(w.size*D+4)) := by
      unfold windowCost m; ring
    _ ≤ (H:ℝ)^5 * (2*J*(L:ℝ)⁻¹*(w.size*D+4)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by unfold uniformCost;ring

end
end Inverse47

-- TopSetup
/-!
Size and disjointness conditions for one pair of histories. They are independent of the bulk draws.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

variable {a b n m N t H : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m}

def pairQ (u v : Assignment S n m) := treeModulus S n u.freq v.freq

structure TopSetup (D : ℝ) (N t a b H : ℕ) (C P : Finset ℕ)
    (u v : Assignment S n m) : Prop where
  budget : FreqBudget S N D
  compat : Compatible N t C P u v
  band : BulkRange a b
  height : 2 ≤ N
  freq : N < a
  avoid : Disjoint C (primeBand a b)
  above : ∀ q ∈ pivotSet u v, b < q
  small : bulkQ (pairQ u v) P < a
  cap : pairQ u v * massOf (pivotSet u v)^2 *
    (massOf C * b^Fintype.card (Slots n m)) ≤ H
  cut : N ≤ H

variable (h : TopSetup D N t a b H C P u v)

namespace TopSetup
include h

lemma freq_pos : 0 < pairQ u v :=
  pow_pos (pairBase_pos h.budget _ _) _

lemma wide : Wide (pairQ u v) N := fun _ hp hn => tree_coprime h.budget hp hn _ _

lemma ctr : BulkCRT (pairQ u v) P :=
  bulk_crt h.wide h.compat.prime (fun _ hq =>
    h.compat.one.1.primes.2 _ (h.compat.inside hq))

lemma common : primeList C := h.compat.one.1.primes.1
lemma restored : primeList (pivotSet u v) := pivotSet_prime h.compat.one h.compat.two

lemma free : Disjoint (pivotSet u v) C :=
  disjoint_union_left.mpr ⟨h.compat.one.2.free,h.compat.two.2.free⟩

lemma free_band : Disjoint (pivotSet u v) (primeBand a b) :=
  disjoint_left.mpr fun q hq he => (h.above q hq).not_ge (primeBand_mem.mp he).2.1

omit h in
lemma bulk_prime {x : Slots n m → primeBand a b} : primeList (bulkValues x) :=
  fun _ hq => (primeBand_mem.mp (bulkValues_sub x hq)).2.2

lemma small_bound (q : ℕ) {x : Slots n m → primeBand a b} (hq : q ∈ C ∪ bulkValues x) :
    N < q := by
  rcases mem_union.mp hq with hq|hq
  · exact h.compat.one.1.primes.2 q hq
  exact h.freq.trans_le (primeBand_mem.mp (bulkValues_sub x hq)).1

lemma restored_bound (q : ℕ) (hq : q ∈ pivotSet u v) : N < q :=
  (h.freq.trans_le h.band.2.1).trans (h.above q hq)

lemma bulkValues_free (x : Slots n m → primeBand a b) : Disjoint C (bulkValues x) :=
  h.avoid.mono_right (bulkValues_sub x)

lemma sample_valid (x : Slots n m → primeBand a b) (hx : Function.Injective x) :
    LeafOK S (C ∪ pivots n u.parts) (u.leaf (bulkInt ∘ x)) ∧
      LeafOK S (C ∪ pivots n v.parts) (v.leaf (bulkInt ∘ x)) := by
  have he : primeList (C ∪ pivotSet u v) := h.common.union h.restored
  have he' := disjoint_union_left.mpr ⟨h.avoid,h.free_band⟩
  exact ⟨(sample_ok u h.budget h.freq he he' hx).weaken (union_subset_union_right
    (show pivots n u.parts ⊆ pivotSet u v from subset_union_left)),
    (sample_ok v h.budget h.freq he he' hx).weaken (union_subset_union_right
    (show pivots n v.parts ⊆ pivotSet u v from subset_union_right))⟩

end TopSetup

end
end Inverse47

-- TopCRT
/-!
All four sets of congruences are independent for every sample, and the full period is below the prescribed progression height.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b n m N t H : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m}

def exposed (C P : Finset ℕ) (x : Slots n m → primeBand a b) := (C \ P) ∪ bulkValues x

lemma bulk_product_le (ha : BulkRange a b) (x : Slots n m → primeBand a b) :
    massOf (bulkValues x) ≤ b^Fintype.card (Slots n m) := by
  have hb := ha.1.trans ha.2.1
  calc
    _ ≤ ∏ _ ∈ bulkValues x, b := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun _ hq => (primeBand_mem.mp (bulkValues_sub x hq)).2.1)
    _ ≤ _ := by
      rw [prod_const]
      exact pow_le_pow_right₀ (by omega) (bulkValues_card x)

namespace TopSetup
variable (h : TopSetup D N t a b H C P u v)
include h

lemma exposed_eq (x : Slots n m → primeBand a b) : P ∪ exposed C P x = C ∪ bulkValues x := by
  rw [exposed,←union_assoc,union_sdiff_of_subset h.compat.inside]

lemma exposed_disj (x : Slots n m → primeBand a b) : Disjoint P (exposed C P x) :=
  disjoint_union_right.mpr ⟨disjoint_sdiff,(h.bulkValues_free x).mono_left h.compat.inside⟩

lemma all_prime (x : Slots n m → primeBand a b) : primeList (C ∪ bulkValues x) :=
  h.common.union bulk_prime

lemma exposed_sub (x : Slots n m → primeBand a b) : exposed C P x ⊆ C ∪ bulkValues x :=
  by rw [←h.exposed_eq x];exact subset_union_right

lemma crt (x : Slots n m → primeBand a b) :
    CRTok (pairQ u v) (pivotSet u v) P (exposed C P x) := by
  have hp := (h.all_prime x).mono (h.exposed_sub x)
  have hd : Disjoint (pivotSet u v) (C ∪ bulkValues x) := disjoint_union_right.mpr
    ⟨h.free,h.free_band.mono_right (bulkValues_sub x)⟩
  exact ⟨h.restored,h.compat.prime,hp,
    (h.wide.coprime h.restored h.restored_bound).symm,
    (h.wide.coprime h.compat.prime (fun _ hq =>
      h.compat.one.1.primes.2 _ (h.compat.inside hq))).symm,
    (h.wide.coprime hp (fun _ hq => h.small_bound _ (h.exposed_sub x hq))).symm,
    h.free.mono_right h.compat.inside,hd.mono_right (h.exposed_sub x),h.exposed_disj x⟩

lemma period_bound (x : Slots n m → primeBand a b) :
    totalMod (pairQ u v) (pivotSet u v) P (exposed C P x) ≤ H := by
  rw [totalMod,←massOf_union (h.exposed_disj x),h.exposed_eq x,massOf_union (h.bulkValues_free x)]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bulk_product_le h.band x))) h.cap

lemma period_positive (x : Slots n m → primeBand a b) :
    0 < totalMod (pairQ u v) (pivotSet u v) P (exposed C P x) :=
  period_pos h.freq_pos h.restored h.compat.prime (h.crt x).pE

lemma top_bound (x : Slots n m → primeBand a b) :
    massOf (C ∪ bulkValues x) ≤ H := by
  have hp := h.freq_pos
  have hb := massOf_pos h.restored
  refine le_trans ?_ (h.period_bound x)
  rw [totalMod,←massOf_union (h.exposed_disj x),h.exposed_eq x]
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma restored_cap : massOf (pivotSet u v) ≤ H := by
  have hb := h.band.1.trans h.band.2.1
  have hp := h.freq_pos
  have hk := massOf_pos h.common
  refine le_trans ?_ h.cap
  refine (le_self_pow₀ (massOf_pos h.restored) (by decide : 2 ≠ 0)).trans ?_
  exact (Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_right _ (by positivity))

end TopSetup

end
end Inverse47

-- TopInputs
/-!
The second large entry and the root frequency are automatically units at all the required primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b n m N t H : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m}

variable {w : Giant} {j : ℤ}
lemma high_input (hh : High w H) (hp : primeList P) (hP : massOf P ≤ H) :
    inputNZ P w.size := by
  rw [inputNZ_iff hp,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast,
    ←ZMod.isUnit_iff_coprime]
  exact giant_unit w (massOf_pos hp) (hP.trans_lt (height_prime hh).1)
    (hP.trans_lt (height_prime hh).2)

namespace TopSetup
variable (h : TopSetup D N t a b H C P u v)
include h

lemma top_input (hh : High w H) (x : Slots n m → primeBand a b) :
    inputNZ (C ∪ bulkValues x) w.size := high_input hh (h.all_prime x) (h.top_bound x)

lemma restored_input (hh : High w H) : inputNZ (pivotSet u v) w.size :=
  high_input hh h.restored h.restored_cap

lemma top_unit (hh : High w H) (hj : j ∈ S) (x : Slots n m → primeBand a b) :
    IsUnit ((j:ZMod w.size)*(massOf (C ∪ bulkValues x):ZMod w.size)⁻¹) := by
  have hp := height_prime hh
  obtain ⟨hj₁,hj₂⟩ := h.budget.size j hj
  have hx := h.top_bound x
  have h₁ := hx.trans_lt hp.1
  have h₂ := hx.trans_lt hp.2
  have h₃ := massOf_pos (h.all_prime x)
  rw [←couple_quotient w j h₃ h₁ h₂]
  exact couple_unit w hj₁ h₃ ((hj₂.trans h.cut).trans_lt hp.1)
    ((hj₂.trans h.cut).trans_lt hp.2) h₁ h₂

lemma top_scale (hh : High w H) (hj : j ∈ S) (x : Slots n m → primeBand a b)
    [∀ p : exposed C P x, Fact p.val.Prime] (p : exposed C P x) :
    energyScale P (exposed C P x) j w.size p ≠ 0 := by
  obtain ⟨hj₁,hj₂⟩ := h.budget.size j hj
  refine energyScale_ne (h.compat.prime.union (h.crt x).pE) ?_ ?_ p
  · exact inputNZ_frequency (h.crt x).pE hj₁
      (fun _ hq => hj₂.trans_lt (h.small_bound _ (h.exposed_sub x hq)))
  · exact (h.top_input hh x).mono (h.exposed_sub x)

lemma spectator_nz (x : Slots n m → primeBand a b) :
    bulkNZ P (bulkInt ∘ x) :=
  sample_nz h.compat.prime (h.avoid.mono_left h.compat.inside)

lemma spectator_odd (q : ℕ) (hq : q ∈ P) : 3 ≤ q :=
  lt_of_le_of_lt h.height (h.compat.one.1.primes.2 q (h.compat.inside hq))

lemma exposed_odd (x : Slots n m → primeBand a b) (q : ℕ) (hq : q ∈ exposed C P x) : 3 ≤ q :=
  lt_of_le_of_lt h.height (h.small_bound q (h.exposed_sub x hq))

lemma modulus_pos : 0 < bulkQ (pairQ u v) P := by
  rw [bulkQ_eq]
  exact Nat.mul_pos h.freq_pos (massOf_pos h.compat.prime)

end TopSetup

end
end Inverse47

-- TopWindow
/-!
Define the integer and bulk sample mean for a fixed second large entry. No residue hypotheses or installation of prime instances are needed by its callers.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b n m N t H : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m}

variable {L V : ℕ} {A : MasksFamily} {U G : Finset ℕ} {w : Giant} {δ J Y : ℝ} {j : ℤ}

def ProgBound (A : MasksFamily) (w : Giant) (δ : ℝ) (H : ℕ) (Y : ℝ) :=
  ∀ (j : ℤ) (l m : ℕ), j ≠ 0 → j.natAbs ≤ H → 0 < l → l ≤ H →
    0 < m → m ≤ H → ∀ a N, progError A w δ j l m a N ≤ Y

def topEnergy (A : MasksFamily) (P E G : Finset ℕ) (j : ℤ) (w : Giant) (i : ℕ) :=
  if hp : primeList E then
    letI : ∀ p : E, Fact p.val.Prime := fun p => ⟨hp _ p.property⟩
    energyPart A G (energyScale P E j w.size) (fun p => (i:ZMod p.val))
  else 0

def windowPair (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C P G : Finset ℕ)
    (j : ℤ) (w : Giant) (δ : ℝ) (L : ℕ)
    (W : (Slots n m → primeBand a b) → ℕ → ℂ) (x : Slots n m → primeBand a b) :=
  rangeMean L fun i => W x i * (giantEnergy A w δ j (massOf (C ∪ bulkValues x)) i *
    (pairTerm u v V A C i w.size (bulkInt ∘ x) * topEnergy A P (exposed C P x) G j w i))

def selectPair (u v : Assignment S n m) (V : ℕ) (A : MasksFamily) (C P G : Finset ℕ)
    (j : ℤ) (w : Giant) (δ : ℝ) (L : ℕ)
    (W : (Slots n m → primeBand a b) → ℕ → ℂ) (x : Slots n m → primeBand a b) :=
  if Function.Injective x then windowPair u v V A C P G j w δ L W x else 0

namespace TopSetup
variable (h : TopSetup D N t a b H C P u v)
    [NeZero (pairQ u v)] [NeZero (bulkQ (pairQ u v) P)] [NeZero (massOf P)]
    [∀ p : P, Fact p.val.Prime]

theorem at_window (hh : High w H) (hj : j ∈ S) (hm : Masks U A)
    (hg : ProgBound A w δ H Y) (hy : 0 ≤ Y)
    (W : (Slots n m → primeBand a b) → ℕ → ℂ)
    (x : Slots n m → primeBand a b) (hx : Function.Injective x) :
    ‖(massOf (pivotSet u v):ℂ) * windowPair u v V A C P G j w δ L W x -
      rangeMean L (W x) * ((retainedMass A w δ:ℂ) *
        reducedPair u v V A C G (exposed C P x) w.size h.ctr h.small x)‖ ≤
      uniformCost L H w Y (varCost (W x) L) := by
  have he := (h.crt x).pE
  have : ∀ p : exposed C P x, Fact p.val.Prime := fun p => ⟨he _ p.property⟩
  have : ∀ p : pivotSet u v, Fact p.val.Prime := fun p => ⟨h.restored _ p.property⟩
  have : NeZero (totalMod (pairQ u v) (pivotSet u v) P (exposed C P x)) :=
    ⟨(h.period_positive x).ne'⟩
  obtain ⟨hu,hv⟩ := h.sample_valid x hx
  obtain ⟨hj₁,hj₂⟩ := h.budget.size j hj
  have hp := hg j _ _ hj₁ (hj₂.trans h.cut) (massOf_pos (h.all_prime x)) (h.top_bound x)
    (h.period_positive x) (h.period_bound x)
  simp only [windowPair,topEnergy,dite_eq_left he]
  refine (integer_average (R:=pairBase S n u.freq v.freq) h.budget hm h.compat h.wide
    (dvd_mul_right _ _) (dvd_mul_left _ _) (dvd_refl _) h.ctr h.small x (h.exposed_eq x)
    hu hv (h.spectator_nz x) (h.top_input hh x) (h.top_unit hh hj x)
    (h.top_scale hh hj x) (h.crt x) h.spectator_odd (h.exposed_odd x) hp hy (W x) L).trans ?_
  exact windowCost_le h.freq_pos (h.period_bound x) (h.crt x) w (varCost_nn _ _) hy

end TopSetup

end
end Inverse47

-- WindowRegular
/-!
Quantitative regularity of the real weights. Only a bound on variation in the outer integer and a modulus of continuity in the logarithmic bulk coordinates are needed.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


lemma rangeMean_sub (L : ℕ) (W W' : ℕ → ℂ) :
    rangeMean L W - rangeMean L W' = rangeMean L (fun i => W i-W' i) := by
  rw [rangeMean,rangeMean,rangeMean,sum_sub_distrib,mul_sub]

lemma Law.integral_mul_left {α : Type*} [Fintype α] (μ : Law α) (c : ℂ) (f : α → ℂ) :
    c * μ.integral f = μ.integral (fun a => c * f a) := by
  rw [integral,integral,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma uniformCost_mono {H L : ℕ} {w : Giant} {Y J J' : ℝ} (hy : 0 ≤ Y) (h : J ≤ J') :
    uniformCost L H w Y J ≤ uniformCost L H w Y J' := by
  unfold uniformCost
  gcongr

lemma uniformCost_nn {H L : ℕ} {w : Giant} {Y J : ℝ} (hy : 0 ≤ Y) (h : 0 ≤ J) :
    0 ≤ uniformCost L H w Y J := by unfold uniformCost;positivity

variable {I : Type} {L a b : ℕ} {R T η J : ℝ}

structure WindowRegular (W : (I → primeBand a b) → ℕ → ℂ) (L : ℕ) (R T η J : ℝ) : Prop where
  size : 0 ≤ R
  step : 0 < T
  error : 0 ≤ η
  budget : 0 ≤ J
  bound : ∀ x, ∀ i < L, ‖W x i‖ ≤ R
  close : ∀ x y, (∀ i, |Real.log (x i).val - Real.log (y i).val| ≤ T⁻¹) →
    ∀ i < L, ‖W x i - W y i‖ ≤ η
  var : ∀ x, varCost (W x) L ≤ J

variable {W : (I → primeBand a b) → ℕ → ℂ}

def windowMean (W : (I → primeBand a b) → ℕ → ℂ) (L : ℕ) (x : I → primeBand a b) :=
  rangeMean L (W x)

lemma WindowRegular.mean_bound (h : WindowRegular W L R T η J) (x) :
    ‖windowMean W L x‖ ≤ R := norm_rangeMean h.size (h.bound x)

lemma WindowRegular.mean_close (h : WindowRegular W L R T η J) :
    OnCells (windowMean W L) T η := by
  intro x y hxy
  rw [windowMean,windowMean,rangeMean_sub]
  exact norm_rangeMean h.error (h.close _ _ hxy)

end
end Inverse47

-- TopGap
/-!
Combine the weighted estimate over integers with the actual independent bulk law. All errors still depend linearly on progression discrepancy.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b n m N t H : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m}

variable {L V : ℕ} {A : MasksFamily} {U G : Finset ℕ} {w : Giant} {δ J Y : ℝ} {j : ℤ}

variable {R T η : ℝ} {W : (Slots n m → primeBand a b) → ℕ → ℂ}

def fixedEnergy (A : MasksFamily) (C P G : Finset ℕ) (w : Giant) (δ : ℝ) :=
  (retainedMass A w δ:ℂ)*(meanPart A G (C \ P):ℂ)

def jointMoment (ha : BulkRange a b) (u v : Assignment S n m) (V : ℕ)
    (A : MasksFamily) (C P G : Finset ℕ) (j : ℤ) (w : Giant) (δ : ℝ) (L : ℕ)
    (W : (Slots n m → primeBand a b) → ℕ → ℂ) :=
  (bulkDraws _ ha).integral (selectPair u v V A C P G j w δ L W)

namespace TopSetup
variable (h : TopSetup D N t a b H C P u v)
include h

lemma fixedEnergy_sup (hm : Masks U A) :
    ‖fixedEnergy A C P G w δ‖ ≤ 4*3^C.card := by
  have hE : ∀ q ∈ C \ P, 3 ≤ q := fun q hq =>
    lt_of_le_of_lt h.height (h.compat.one.1.primes.2 q (mem_sdiff.mp hq).1)
  rw [fixedEnergy,norm_mul,Complex.norm_real (meanPart A G _),Real.norm_eq_abs]
  exact mul_le_mul (retained_le hm _ _) ((meanPart_bound hm G (h.common.mono sdiff_subset) hE).trans
    (pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset))) (abs_nonneg _) (by norm_num)

variable [NeZero (pairQ u v)] [NeZero (bulkQ (pairQ u v) P)] [NeZero (massOf P)]
    [∀ p : P, Fact p.val.Prime]

lemma select_gap (hh : High w H) (hj : j ∈ S) (hm : Masks U A)
    (hg : ProgBound A w δ H Y) (hy : 0 ≤ Y) (hW : WindowRegular W L R T η J)
    (x : Slots n m → primeBand a b) :
    ‖(massOf (pivotSet u v):ℂ) * selectPair u v V A C P G j w δ L W x -
      fixedEnergy A C P G w δ * distinctMean u v V A C w.size h.ctr h.small
        (fun _ => G) (windowMean W L) x‖ ≤ uniformCost L H w Y J := by
  by_cases hx : Function.Injective x
  · have he : fixedEnergy A C P G w δ * distinctMean u v V A C w.size h.ctr h.small
        (fun _ => G) (windowMean W L) x =
      rangeMean L (W x)*((retainedMass A w δ:ℂ) *
        reducedPair u v V A C G (exposed C P x) w.size h.ctr h.small x) := by
      have hd : Disjoint (C \ P) (bulkValues x) := (h.bulkValues_free x).mono_left sdiff_subset
      simp only [fixedEnergy,distinctMean,ite_eq_left hx,windowMean,reducedPair,meanPart,
        exposed,prod_union hd,Complex.ofReal_mul]
      ring
    rw [he,selectPair,ite_eq_left hx]
    exact (h.at_window hh hj hm hg hy W x hx).trans (uniformCost_mono hy (hW.var x))
  · simpa [selectPair,distinctMean,hx] using
      (uniformCost_nn (H:=H) (L:=L) (w:=w) hy hW.budget)

theorem joint_gap (hh : High w H) (hj : j ∈ S) (hm : Masks U A)
    (hg : ProgBound A w δ H Y) (hy : 0 ≤ Y) (hW : WindowRegular W L R T η J) :
    ‖(massOf (pivotSet u v):ℂ) * jointMoment h.band u v V A C P G j w δ L W -
      fixedEnergy A C P G w δ * (bulkDraws _ h.band).integral
        (distinctMean u v V A C w.size h.ctr h.small (fun _ => G) (windowMean W L))‖ ≤
      uniformCost L H w Y J := by
  rw [jointMoment,Law.integral_mul_left,Law.integral_mul_left]
  exact Law.integral_sub_le _ (h.select_gap hh hj hm hg hy hW)

end TopSetup

end
end Inverse47

-- JointBound
/-!
Nonasymptotic two-history estimate at fixed frequencies, fixed nonbulk data and fixed second large entry.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b n m N t H : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m}

variable {L V : ℕ} {A : MasksFamily} {U G : Finset ℕ} {w : Giant} {δ J Y : ℝ} {j : ℤ}

variable {R T η : ℝ} {W : (Slots n m → primeBand a b) → ℕ → ℂ}

variable {c K : ℝ}

def kernelLimit (u v : Assignment S n m) (V t : ℕ) (P : Finset ℕ) (D c : ℝ) (same : Bool) :=
  if same then freqCharge S D V n u.freq v.freq * 32^P.card
  else 32^P.card * relabelFactor u v c t

def comparisonCost (u v : Assignment S n m) (a b V t : ℕ) (C P : Finset ℕ)
    (D c K R T η : ℝ) (same : Bool) :=
  (4*3^C.card:ℝ) * (R * kernelLimit u v V t P D c same +
    jointCost u v a b (pairQ u v) P K T η R)

namespace TopSetup
variable (h : TopSetup D N t a b H C P u v)

theorem comparison (hh : High w H) (hj : j ∈ S) (hm : Masks U A)
    (hg : ProgBound A w δ H Y) (hy : 0 ≤ Y) (hW : WindowRegular W L R T η J)
    (hp : ∀ p ∈ P, Calm A c p) (hc₀ : 0 ≤ c) (hc₁ : 40*c ≤ 1) (h₀ : 0 < m)
    (hk : ClassControl K) (hK : 0 < K) (same : Bool) (he : same → u.relabel = v.relabel) :
    ‖(massOf (pivotSet u v):ℂ) * jointMoment h.band u v V A C P G j w δ L W‖ ≤
      uniformCost L H w Y J + comparisonCost u v a b V t C P D c K R T η same := by
  have : NeZero (pairQ u v) := ⟨h.freq_pos.ne'⟩
  have : NeZero (bulkQ (pairQ u v) P) := ⟨h.modulus_pos.ne'⟩
  have : NeZero (massOf P) := ⟨(massOf_pos h.compat.prime).ne'⟩
  have : ∀ p : P, Fact p.val.Prime := fun p => ⟨h.compat.prime p.val p.property⟩
  have hmain : ‖(bulkDraws _ h.band).integral
        (distinctMean u v V A C w.size h.ctr h.small (fun _ => G) (windowMean W L))‖ ≤
      R * kernelLimit u v V t P D c same + jointCost u v a b (pairQ u v) P K T η R := by
    rw [kernelLimit]
    split
    · exact joint_common h.budget h.compat (h.restored_input hh) h.band h.above
        hm hp h₀ h.ctr h.small hk hK hW.step _ hW.mean_close hW.mean_bound hW.size (he ‹_›)
    · exact joint_permuted h.budget h.compat (h.restored_input hh) h.band h.above
        hm hp h₀ h.ctr h.small hk hK hW.step _ hW.mean_close hW.mean_bound hW.size hc₀ hc₁
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h.joint_gap hh hj hm hg hy hW) ?_)
  rw [norm_mul,comparisonCost]
  exact mul_le_mul (h.fixedEnergy_sup hm) hmain (norm_nonneg _) (by positivity)

end TopSetup

end
end Inverse47

-- WindowMix
/-!
Use the expected discrepancy estimate directly under the large-modulus prior.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {Γ : Finset Giant} {ν : Law Γ} {X H L : ℕ} {U : Finset ℕ} {A : MasksFamily}
  {Y : Γ → ℝ} {J : ℝ}

def Law.onSet {α : Type*} {E : Finset α} (μ : Law E) (a : α) :=
  if he : a ∈ E then μ.wt ⟨a,he⟩ else 0

lemma Law.onSet_wt {α : Type*} {E : Finset α} (μ : Law E) (x : E) : μ.onSet x = μ.wt x :=
  dite_eq_left x.property

lemma Law.avg_onSet {α : Type*} {E : Finset α} (μ : Law E) (F : α → ℝ) :
    μ.avg (fun x => F x.val) = ∑ a ∈ E, μ.onSet a * F a := by
  rw [←sum_attach E]
  exact sum_congr rfl fun _ _ => by rw [μ.onSet_wt]

def mixMargin (X : ℕ) := Real.exp (-(13/1000000)*Real.log X)

structure WindowMix (ν : Law Γ) (A : MasksFamily) (X H L : ℕ) : Prop where
  high : ∀ w : Γ, High w.val H
  inside : ∀ w : Γ, w.val.size ≤ L
  prog : ∃ Y : Γ → ℝ, (∀ w, 0 ≤ Y w) ∧ ν.avg Y ≤ mixMargin X ∧
    ∀ w, ProgBound A w.val (lightCut X) H (Y w)

lemma window_mix {B K : ℕ} (h : Mixed U A X H Γ ν.onSet)
    (hd : Diffuse X B K H Γ ν.onSet) (hi : ∀ w : Γ, w.val.size ≤ L) :
    WindowMix ν A X H L := by
  obtain ⟨D,hD,hb,he⟩ := h.2
  exact ⟨fun w => hd.high _ w.property,hi,fun w => D w,fun w => hD w,
    (ν.avg_onSet D).trans_le hb,fun w => he _ w.property⟩

def expectedCost (X L H : ℕ) (J : ℝ) := 2 * (H:ℝ)^5 * J * (mixMargin X + 4/L)

lemma uniformCost_avg (h : WindowMix ν A X H L) (hJ : 0 ≤ J) (hy : ∀ w, 0 ≤ Y w)
    (he : ν.avg Y ≤ mixMargin X) :
    ν.avg (fun w => uniformCost L H w.val (Y w) J) ≤ expectedCost X L H J := by
  have hw (w : Γ) : uniformCost L H w.val (Y w) J ≤
      2 * (H:ℝ)^5 * J * (Y w + 4/L) := by
    rw [uniformCost,mul_assoc (2*(H:ℝ)^5*J),mul_add,←mul_assoc,div_eq_mul_inv,
      mul_comm (4:ℝ)]
    refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity)
    have hu : (L:ℝ)⁻¹ * w.val.size ≤ 1 := by
      have hl : 0 < L := (Nat.mul_pos w.val.pprime.pos w.val.dprime.pos).trans_le (h.inside w)
      rw [inv_mul_le_iff₀ (by positivity),mul_one]
      exact Nat.cast_le.mpr (h.inside w)
    exact mul_le_of_le_one_left (hy _) hu
  refine (ν.avg_mono hw).trans ?_
  have aux (r : ℝ) (f : Γ → ℝ) : ν.avg (fun x => r*f x) = r*ν.avg f := by
    rw [Law.avg,Law.avg,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [aux _ (fun x => Y x + 4/L),ν.avg_add,ν.avg_const,expectedCost]
  exact mul_le_mul_of_nonneg_left (add_le_add_left he _) (by positivity)

end
end Inverse47

-- FixedComparison
/-!
The two comparison bounds for one fixed pair of assignments, integrated over both large entries and all independent bulk primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
variable {a b n m N t H : ℕ} {S : Finset ℤ} {D : ℝ} {C P : Finset ℕ}
    {u v : Assignment S n m}

variable {L V : ℕ} {A : MasksFamily} {U G : Finset ℕ} {w : Giant} {δ J Y : ℝ} {j : ℤ}

variable {Γ : Finset Giant} {ν : Law Γ} {X : ℕ} {R T η K c : ℝ}
    {W : Γ → (Slots n m → primeBand a b) → ℕ → ℂ}

lemma Law.inhabited {α : Type*} [Fintype α] (μ : Law α) : Nonempty α := by
  by_contra! he
  have h := μ.total
  rw [show (univ : Finset α) = ∅ from eq_empty_iff_forall_notMem.mpr
    (fun a => (he.false a).elim),sum_empty] at h
  exact zero_ne_one h

def outerMoment (ν : Law Γ) (ha : BulkRange a b) (u v : Assignment S n m)
    (V : ℕ) (A : MasksFamily) (C P G : Finset ℕ) (j : ℤ) (X L : ℕ)
    (W : Γ → (Slots n m → primeBand a b) → ℕ → ℂ) :=
  ν.integral (fun w => jointMoment ha u v V A C P G j w.val (lightCut X) L (W w))

theorem fixed_comparison (h : TopSetup D N t a b H C P u v)
    (hg : WindowMix ν A X H L) (hj : j ∈ S) (hm : Masks U A)
    (hW : ∀ w, WindowRegular (W w) L R T η J)
    (hp : ∀ p ∈ P, Calm A c p) (hc₀ : 0 ≤ c) (hc₁ : 40*c ≤ 1) (h₀ : 0 < m)
    (hk : ClassControl K) (hK : 0 < K) (same : Bool) (he : same → u.relabel = v.relabel) :
    ‖(massOf (pivotSet u v):ℂ) * outerMoment ν h.band u v V A C P G j X L W‖ ≤
      expectedCost X L H J + comparisonCost u v a b V t C P D c K R T η same := by
  obtain ⟨Y,hy,hb,hp'⟩ := hg.prog
  have hm' (w : Γ) := h.comparison (V:=V) (G:=G) (hg.high w) hj hm (hp' w) (hy w) (hW w)
    hp hc₀ hc₁ h₀ hk hK same he
  rw [outerMoment,ν.integral_mul_left]
  refine (ν.norm_integral _).trans ((ν.avg_mono hm').trans ?_)
  rw [ν.avg_add,ν.avg_const]
  exact add_le_add_left (uniformCost_avg hg (hW (Classical.choice ν.inhabited)).budget hy hb) _

end
end Inverse47

-- LawCauchy
/-!
Weighted complex Cauchy–Schwarz and the corresponding contraction for finite distributions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {α : Type*}

lemma weighted_cauchy (s : Finset α) (p : α → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (f g : α → ℂ) :
    ‖∑ i ∈ s, (p i:ℂ) * (f i * g i)‖^2 ≤
      (∑ i ∈ s, p i * ‖f i‖^2) * ∑ i ∈ s, p i * ‖g i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i hi =>
    mul_nonneg (hp i hi) (sq_nonneg _)) (fun i hi =>
    mul_nonneg (hp i hi) (sq_nonneg _)) ?_
  intro i hi
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i hi)]
  exact le_of_eq (by ring)

lemma weighted_jensen (s : Finset α) (p : α → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (f : α → ℂ) :
    ‖∑ i ∈ s, (p i:ℂ) * f i‖^2 ≤ (∑ i ∈ s, p i) * ∑ i ∈ s, p i * ‖f i‖^2 := by
  simpa using weighted_cauchy s p hp (fun _ => 1) f

lemma sum_cauchy (s : Finset α) (f g : α → ℂ) :
    ‖∑ i ∈ s, f i * g i‖^2 ≤ (∑ i ∈ s, ‖f i‖^2) * ∑ i ∈ s, ‖g i‖^2 := by
  simpa using weighted_cauchy s (fun _ => 1) (fun _ _ => zero_le_one) f g

variable [Fintype α]

lemma Law.cauchy (μ : Law α) (f g : α → ℂ) :
    ‖μ.integral (fun i => f i * g i)‖^2 ≤
      μ.avg (fun i => ‖f i‖^2) * μ.avg (fun i => ‖g i‖^2) :=
  weighted_cauchy univ μ.wt (fun _ _ => μ.nn _) f g

lemma Law.jensen (μ : Law α) (f : α → ℂ) :
    ‖μ.integral f‖^2 ≤ μ.avg (fun i => ‖f i‖^2) := by
  exact (weighted_jensen univ μ.wt (fun _ _ => μ.nn _) f).trans_eq (by rw [μ.total,one_mul];rfl)

end
end Inverse47

-- GroupedSquares
/-!
Weighted fiber squares for arbitrary labels, with support-local bounds. Reindexing or averaging within each label does not change these squares.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {α β γ : Type*} [Fintype α] [DecidableEq β]

def groupSum (k : α → β) (f : α → ℂ) (b : β) :=
  ∑ i : α with k i = b, f i

def groupSquare (k : α → β) (f : α → ℂ) :=
  ∑ b ∈ univ.image k, ‖groupSum k f b‖^2

lemma groupSum_change (k : α → β) (f : α → ℂ) (b : β)
    (e : Equiv.Perm α) (he : ∀ i, k (e i) = k i) :
    groupSum k (fun i => f (e i)) b = groupSum k f b := by
  rw [groupSum,groupSum,sum_filter,sum_filter]
  exact Fintype.sum_equiv e _ _ fun i => by rw [he]

lemma groupSquare_avg [Fintype γ] [Nonempty γ] (k : α → β) (p : α → ℝ)
    (f : α → ℂ) (e : γ → Equiv.Perm α) (he : ∀ j i, k (e j i) = k i)
    (hp : ∀ j i, p (e j i) = p i) :
    groupSquare k (fun i => (p i:ℂ)*uavg (fun j => f (e j i))) =
      groupSquare k (fun i => (p i:ℂ)*f i) := by
  refine sum_congr rfl fun b _ => ?_
  congr 2
  let g := fun i => (p i:ℂ)*f i
  have ht (j) := groupSum_change k g b (e j) (he j)
  calc
    _ = uavg (fun j => groupSum k (fun i => g (e j i)) b) := by
      simp only [groupSum,uavg,g,hp,←mul_sum,mul_left_comm (p _:ℂ) (Fintype.card γ:ℂ)⁻¹]
      rw [sum_comm]
      simp only [mul_sum]
    _ = groupSum k g b := by simp only [ht,uavg_const]

def FiberCap (k : α → β) (p : α → ℝ) (s : Finset α) (B : ℝ) :=
  ∀ b, ∑ i ∈ s with k i = b, p i ≤ B

lemma groupSquare_bound (k : α → β) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (f : α → ℂ) {s : Finset α} (hs : ∀ i ∉ s, f i = 0)
    {B : ℝ} (hb : 0 ≤ B) (h : FiberCap k p s B) :
    groupSquare k (fun i => (p i:ℂ)*f i) ≤ B * ∑ i, p i*‖f i‖^2 := by
  have ha (b) : groupSum k (fun i => (p i:ℂ)*f i) b =
      ∑ i ∈ s with k i = b, (p i:ℂ)*f i := by
    refine (sum_subset (filter_subset_filter _ (subset_univ s)) ?_).symm
    intro i hi hi'
    rw [hs i (fun hi'' => hi' (mem_filter.mpr ⟨hi'',(mem_filter.mp hi).2⟩)),mul_zero]
  have he : ∀ i ∈ s, k i ∈ univ.image k := fun i _ => mem_image_of_mem k (mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (subset_univ s) (fun i _ _ => mul_nonneg (hp i) (sq_nonneg _))) hb)
  rw [←sum_fiberwise_of_maps_to he,mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [ha b]
  exact (weighted_jensen _ _ (fun i _ => hp i) _).trans (mul_le_mul_of_nonneg_right
    (h b) (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)))

end
end Inverse47

-- GroupPair
/-!
Expand the squared sum over residue classes into pairs. An orbit average can be inserted into the equal-label terms before bounding their size.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate

variable {α β : Type*} [Fintype α] [DecidableEq β]

lemma sum_grp (k : α → β) (F : β → ℂ) (f : α → ℂ) :
    ∑ b ∈ univ.image k, F b * groupSum k f b = ∑ i, F (k i) * f i := by
  have h : ∀ i ∈ (univ : Finset α), k i ∈ univ.image k := fun i hi => mem_image_of_mem k hi
  rw [←sum_fiberwise_of_maps_to h (fun i => F (k i) * f i)]
  refine sum_congr rfl fun b _ => ?_
  rw [groupSum,mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma groupSquare_expand (k : α → β) (f : α → ℂ) :
    (groupSquare k f:ℂ) = ∑ i, ∑ j, if k i=k j then f i * conj (f j) else 0 := by
  have he (b) : ((‖groupSum k f b‖^2:ℝ):ℂ) = conj (groupSum k f b)*groupSum k f b := by
    rw [mul_comm,Complex.mul_conj',Complex.ofReal_pow]
  rw [groupSquare,Complex.ofReal_sum]
  simp only [he]
  rw [sum_grp k (fun b => conj (groupSum k f b)) f]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,groupSum,map_sum,mul_sum,sum_filter]
  exact sum_congr rfl fun j _ => by simp only [eq_comm]

lemma groupSquare_nonneg (k : α → β) (f : α → ℂ) : 0 ≤ groupSquare k f :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma cauchy_group [Fintype β] (k : α → β) (F : β → ℂ) (f : α → ℂ) :
    ‖∑ i, F (k i)*f i‖^2 ≤ (∑ b, ‖F b‖^2)*groupSquare k f := by
  rw [←sum_grp k F f]
  exact (sum_cauchy _ _ _).trans (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
      (groupSquare_nonneg _ _))

lemma symmetry_bound {γ : Type*} [Fintype γ] [Nonempty γ] (k : α → β)
    (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (f : α → ℂ)
    (e : γ → Equiv.Perm α) (he : ∀ j i, k (e j i) = k i)
    (hp' : ∀ j i, p (e j i) = p i) {s : Finset α} (hs : ∀ i ∉ s, ∀ j, f (e j i) = 0)
    {B : ℝ} (hb : 0 ≤ B) (h : FiberCap k p s B) :
    groupSquare k (fun i => (p i:ℂ)*f i) ≤
      B * ∑ i, p i*‖uavg (fun j => f (e j i))‖^2 := by
  rw [←groupSquare_avg k p f e he hp']
  exact groupSquare_bound k p hp _ (fun i hi => by simp only [hs i hi,uavg_const]) hb h

end
end Inverse47

-- FactorCount
/-!
An elementary product-fiber bound independent of the types and ranges of the primes. Repetition is allowed.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {α β I : Type*} [Fintype I] [DecidableEq I] [DecidableEq β]
    {s : Finset α} {k : α → β} {p : α → I → ℕ}

omit [DecidableEq I] in
lemma entry_of_product {q : ℕ} (hq : q.Prime) (f : I → ℕ)
    (hf : ∀ i, (f i).Prime) (hd : q ∣ ∏ i, f i) : ∃ i, q = f i := by
  by_contra! he
  exact hq.coprime_iff_not_dvd.mp
    (Nat.Coprime.prod_right fun i _ => (Nat.coprime_primes hq (hf i)).mpr (he i)) hd

lemma factor_count (h : ∀ x ∈ s, ∀ i, (p x i).Prime)
    (he : ∀ x ∈ s, ∀ y ∈ s, (∏ i, p x i) = ∏ i, p y i)
    (hi : Set.InjOn p (↑s)) :
    s.card ≤ Fintype.card I ^ Fintype.card I := by
  by_cases hs : s.Nonempty
  · obtain ⟨r,hr⟩ := hs
    have ex (x : s) (i : I) : ∃ j, p x.val i = p r j := by
      refine entry_of_product (h _ x.property i) (p r) (h r hr) ?_
      rw [←he _ x.property r hr]
      exact dvd_prod_of_mem _ (mem_univ _)
    choose g hg using ex
    have inj : Function.Injective g := by
      intro x y hxy
      exact Subtype.ext (hi x.property y.property (funext fun i => by
        rw [hg x i,hg y i,hxy]))
    simpa using Fintype.card_le_of_injective g inj
  · simp [not_nonempty_iff_eq_empty.mp hs]

lemma label_cap (h : ∀ x ∈ s, ∀ i, (p x i).Prime)
    (he : ∀ x ∈ s, ∀ y ∈ s, k x = k y → (∏ i, p x i) = ∏ i, p y i)
    (hi : ∀ x ∈ s, ∀ y ∈ s, k x = k y → p x = p y → x = y)
    (w : α → ℝ) {B : ℝ} (hb : 0 ≤ B) (hw : ∀ x ∈ s, w x ≤ B) :
    FiberCap k w s ((Fintype.card I:ℝ)^Fintype.card I * B) := by
  intro b
  have hc : (s.filter fun x => k x = b).card ≤ Fintype.card I ^ Fintype.card I := by
    refine factor_count (p:=p) (fun x hx => h x (mem_filter.mp hx).1) ?_ ?_
    · intro x hx y hy
      exact he x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · intro x hx y hy
      exact hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  refine (sum_le_sum fun x hx => hw x (mem_filter.mp hx).1).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb

end
end Inverse47

-- LawEnlarge
/-!
Enlarge a sparse distribution on the positive integers to a smooth window, only after obtaining a nonnegative majorant.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {α β : Type*} [Fintype α] [Fintype β]

lemma sum_embed {L : ℕ} (x : β → ℕ) (hx : Function.Injective x) (hl : ∀ b, x b < L)
    {F : ℕ → ℝ} (hf : ∀ i, 0 ≤ F i) :
    ∑ b, F (x b) ≤ ∑ i ∈ range L, F i := by
  rw [←sum_image (s:=univ) hx.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf i)
  intro i hi
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (hl b)

lemma Law.enlarge (ν : Law β) (x : β → ℕ) (hx : Function.Injective x) {L : ℕ}
    (hl : ∀ b, x b < L) {B : ℝ} (hb : 0 ≤ B) {ψ : ℕ → ℝ} (hψ : ∀ i, 0 ≤ ψ i)
    (hc : ∀ b, ν.wt b * x b ≤ B*ψ (x b)) (f : β → ℂ)
    {F : ℕ → ℝ} (hf : ∀ i, 0 ≤ F i)
    (he : ∀ b, ‖f b‖^2 ≤ x b * F (x b)) :
    ‖ν.integral f‖^2 ≤ B * ∑ i ∈ range L, ψ i * F i := by
  refine (ν.jensen _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_embed x hx hl (F:=fun i => ψ i * F i) (fun i => mul_nonneg (hψ i) (hf i))) hb))
  rw [avg,mul_sum]
  refine sum_le_sum fun b _ => ?_
  refine (mul_le_mul_of_nonneg_left (he b) (ν.nn _)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc b) (hf _)

lemma Law.avg_mul_const (μ : Law α) (c : ℝ) (f : α → ℝ) :
    μ.avg (fun a => c*f a) = c*μ.avg f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Law.enlarge_inner (μ : Law α) (ν : Law β) (x : β → ℕ) (hx : Function.Injective x)
    {L : ℕ} (hl : ∀ b, x b < L) {B : ℝ} (hb : 0 ≤ B) {ψ : ℕ → ℝ} (hψ : ∀ i, 0 ≤ ψ i)
    (hc : ∀ b, ν.wt b * x b ≤ B*ψ (x b)) (f : α → β → ℂ)
    {F : α → ℕ → ℝ} (hf : ∀ a i, 0 ≤ F a i)
    (he : ∀ a b, ‖f a b‖^2 ≤ x b * F a (x b)) :
    ‖μ.integral (fun a => ν.integral (f a))‖^2 ≤
      B * μ.avg (fun a => ∑ i ∈ range L, ψ i * F a i) := by
  rw [←avg_mul_const]
  exact (μ.jensen _).trans (μ.avg_mono fun a =>
    ν.enlarge x hx hl hb hψ hc (f a) (hf a) (he a))

end
end Inverse47

-- RationalSplit
/-!
The transfer identity at fixed outer parameters. Equal integer fractions are the whole diagonal on reduced support.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate

variable {P H K : ℕ} {v w : ℤ}

def fracClass (P : ℕ) (v : ℤ) (H : ℕ) := (v:ZMod P)*(H:ZMod P)⁻¹

lemma frac_cross (hv : H.Coprime P) (hw : K.Coprime P) :
    fracClass P v H = fracClass P w K ↔ (P:ℤ) ∣ v * K - w * H := by
  have hH := (ZMod.isUnit_iff_coprime H P).mpr hv
  have hK := (ZMod.isUnit_iff_coprime K P).mpr hw
  have e : fracClass P v H * (H:ZMod P) = v := by
    rw [fracClass,mul_assoc,ZMod.inv_mul_of_unit _ hH,mul_one]
  have e' : fracClass P w K * (K:ZMod P) = w := by
    rw [fracClass,mul_assoc,ZMod.inv_mul_of_unit _ hK,mul_one]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    Int.cast_natCast,sub_eq_zero,←e,←e',mul_assoc,mul_assoc,mul_comm (K:ZMod P)]
  exact (hH.mul hK).mul_left_inj.symm

lemma frac_unique (hv : IsCoprime (H:ℤ) v) (hw : IsCoprime (K:ℤ) w) (hp : 0 < H)
    (he : v * K - w * H = 0) : (v,H) = (w,K) := by
  have hh := sub_eq_zero.mp he
  have h : H ∣ K := Int.natCast_dvd_natCast.mp (hv.dvd_of_dvd_mul_left
    (show (H:ℤ) ∣ v*K from hh.symm ▸ dvd_mul_left _ _))
  have h' : K ∣ H := Int.natCast_dvd_natCast.mp (hw.dvd_of_dvd_mul_left
    (show (K:ℤ) ∣ w*H from hh ▸ dvd_mul_left _ _))
  obtain rfl := Nat.dvd_antisymm h h'
  exact Prod.ext (mul_right_cancel₀ (Int.ofNat_ne_zero.mpr hp.ne') hh) rfl

variable {α : Type*} [Fintype α]

def unequal (P : ℕ) (F : α → ℂ) (j : α → ℤ) (d : α → ℕ) :=
  ∑ i, ∑ k, if (P:ℤ) ∣ j i*d k - j k*d i ∧ j i*d k - j k*d i ≠ 0
    then F i * conj (F k) else 0

theorem split_rational (P : ℕ) (F : α → ℂ) (j : α → ℤ) (d : α → ℕ)
    (h : ∀ i, F i ≠ 0 → (d i).Coprime P ∧ IsCoprime (d i:ℤ) (j i) ∧ 0 < d i) :
    (groupSquare (fun i => fracClass P (j i) (d i)) F:ℂ) =
      (groupSquare (fun i => (j i,d i)) F:ℂ) + unequal P F j d := by
  rw [groupSquare_expand,groupSquare_expand,unequal,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hi : F i = 0
  · simp [hi]
  by_cases hk : F k = 0
  · simp [hk]
  obtain ⟨hp,hv,hpos⟩ := h i hi
  obtain ⟨hq,hw,_⟩ := h k hk
  simp only [frac_cross hp hq]
  by_cases he : j i * (d k:ℤ) - j k * (d i:ℤ) = 0
  · have hh := frac_unique hv hw hpos he
    rw [ite_eq_left hh]
    simp [he]
  have hh : (j i,d i) ≠ (j k,d k) := fun e => he (by
    rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2,sub_self])
  simp only [ite_eq_right hh,zero_add,he,ne_eq,not_false_eq_true,and_true]

end
end Inverse47

-- SplitAverage
/-!
Keep the signed off-diagonal sum intact throughout expansion and averaging.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {α β : Type*} [Fintype α] [Fintype β]

def realWindow (μ : Law α) (L : ℕ) (ψ : ℕ → ℝ) (u : α → ℕ)
    (f : α → ℕ → ℝ) :=
  μ.avg fun a => ∑ i ∈ range L, ψ i * (u a * f a i)

def signedWindow (μ : Law α) (L : ℕ) (ψ : ℕ → ℝ) (u : α → ℕ)
    (f : α → ℕ → ℂ) :=
  μ.integral fun a => ∑ i ∈ range L, (ψ i:ℂ) * (u a * f a i)

lemma realWindow_mono (μ : Law α) (L : ℕ) {ψ : ℕ → ℝ} (hψ : ∀ i, 0 ≤ ψ i) (u : α → ℕ)
    {f g : α → ℕ → ℝ} (h : ∀ a i, i < L → f a i ≤ g a i) :
    realWindow μ L ψ u f ≤ realWindow μ L ψ u g :=
  μ.avg_mono fun a => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h a i (mem_range.mp hi)) (by positivity)) (hψ i)

lemma realWindow_nn (μ : Law α) (L : ℕ) {ψ : ℕ → ℝ} (hψ : ∀ i, 0 ≤ ψ i) (u : α → ℕ)
    {f : α → ℕ → ℝ} (h : ∀ a i, 0 ≤ f a i) : 0 ≤ realWindow μ L ψ u f :=
  sum_nonneg fun a _ => mul_nonneg (μ.nn _) (sum_nonneg fun i _ =>
    mul_nonneg (hψ i) (mul_nonneg (Nat.cast_nonneg _) (h a i)))

lemma realWindow_split (μ : Law α) (L : ℕ) {ψ : ℕ → ℝ} (hψ : ∀ i, 0 ≤ ψ i) (u : α → ℕ)
    {f g : α → ℕ → ℝ} {z : α → ℕ → ℂ} (hg : ∀ a i, 0 ≤ g a i)
    (h : ∀ a i, i < L → (f a i:ℂ) = (g a i:ℂ) + z a i) :
    realWindow μ L ψ u f ≤ realWindow μ L ψ u g + ‖signedWindow μ L ψ u z‖ := by
  have he : (realWindow μ L ψ u f:ℂ) =
      (realWindow μ L ψ u g:ℂ) + signedWindow μ L ψ u z := by
    simp only [realWindow,signedWindow,Law.avg,Law.integral,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [←sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [←mul_add,←sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [h _ _ (mem_range.mp hi),mul_add,mul_add])
  have hh := (norm_add_le (realWindow μ L ψ u g:ℂ) (signedWindow μ L ψ u z))
  rw [←he,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (realWindow_nn μ L hψ u hg)] at hh
  exact (le_abs_self _).trans hh

def classSquare (u : α → ℕ) (j : β → ℤ) (d : β → ℕ)
    (F : α → ℕ → β → ℂ) (a : α) (i : ℕ) :=
  groupSquare (fun b => fracClass (i*u a) (j b) (d b)) (F a i)

def equalSquare (j : β → ℤ) (d : β → ℕ)
    (F : α → ℕ → β → ℂ) (a : α) (i : ℕ) :=
  groupSquare (fun b => (j b,d b)) (F a i)

def crossMove (u : α → ℕ) (j : β → ℤ) (d : β → ℕ)
    (F : α → ℕ → β → ℂ) (a : α) (i : ℕ) :=
  unequal (i*u a) (F a i) j d

theorem split_average (μ : Law α) (L : ℕ) {ψ : ℕ → ℝ} (hψ : ∀ i, 0 ≤ ψ i) (u : α → ℕ)
    (j : β → ℤ) (d : β → ℕ) (F : α → ℕ → β → ℂ)
    (h : ∀ a i, i < L → ∀ b, F a i b ≠ 0 →
      (d b).Coprime (i*u a) ∧ IsCoprime (d b:ℤ) (j b) ∧ 0 < d b) :
    realWindow μ L ψ u (classSquare u j d F) ≤
      realWindow μ L ψ u (equalSquare j d F) + ‖signedWindow μ L ψ u (crossMove u j d F)‖ :=
  realWindow_split μ L hψ u (fun _ _ => groupSquare_nonneg _ _)
    (fun a i hi => split_rational _ _ _ _ (h a i hi))

end
end Inverse47

-- RationalStep
/-!
A complete abstract residue-class transfer. The outer measure sees the held variables, while the inner one samples the disappearing large entry.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {L : ℕ} {A B : ℝ} {ψ : ℕ → ℝ}

lemma residue_cauchy {P : ℕ} [NeZero P] (j : β → ℤ) (d : β → ℕ)
    (f : β → ℂ) (G : ZMod P → ℂ)
    (h : ∑ r, ‖G r‖^2 ≤ A*P) :
    ‖∑ b, G (fracClass P (j b) (d b))*f b‖^2 ≤
      (A*P)*groupSquare (fun b => fracClass P (j b) (d b)) f :=
  (cauchy_group _ _ _).trans
    (mul_le_mul_of_nonneg_right h (groupSquare_nonneg _ _))

theorem rational_step (μ : Law α) (ν : Law γ) (x : γ → ℕ) (hx : Function.Injective x)
    (hl : ∀ c, x c < L) (ha : 0 ≤ A) (hb : 0 ≤ B) (hψ : ∀ i, 0 ≤ ψ i)
    (hc : ∀ c, ν.wt c * x c ≤ B*ψ (x c)) (u : α → ℕ)
    (j : β → ℤ) (d : β → ℕ) (F : α → ℕ → β → ℂ)
    (h : ∀ a i, i < L → ∀ b, F a i b ≠ 0 →
      (d b).Coprime (i*u a) ∧ IsCoprime (d b:ℤ) (j b) ∧ 0 < d b)
    (g : α → γ → ℂ)
    (hg : ∀ a c, ‖g a c‖^2 ≤ (A * ((x c*u a:ℕ):ℝ)) * classSquare u j d F a (x c)) :
    ‖μ.integral (fun a => ν.integral (g a))‖^2 ≤
      A * B * (realWindow μ L ψ u (equalSquare j d F) +
        ‖signedWindow μ L ψ u (crossMove u j d F)‖) := by
  have hh (a i) : 0 ≤ classSquare u j d F a i := groupSquare_nonneg _ _
  let R := fun a i => A * (u a * classSquare u j d F a i)
  have hr (a i) : 0 ≤ R a i :=
    mul_nonneg ha (mul_nonneg (Nat.cast_nonneg _) (hh a i))
  have hs (a c) : ‖g a c‖^2 ≤ x c * R a (x c) := by
    refine (hg a c).trans_eq ?_
    rw [Nat.cast_mul]
    unfold R;ring
  refine (μ.enlarge_inner ν x hx hl hb hψ hc g hr hs).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (split_average μ L hψ u j d F h) (mul_nonneg ha hb))
  have eq (a) : ∑ i ∈ range L, ψ i * R a i =
      A * ∑ i ∈ range L, ψ i * (u a * classSquare u j d F a i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [eq,Law.avg_mul_const,realWindow]
  exact le_of_eq (by ring)

end
end Inverse47

-- ReverseAverage
/-!
Change the order of summation across the exact split equation, with uniqueness in both directions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {L u : ℕ} {N : ℤ} {S : Finset ℤ}

def switchCell (u : ℕ) (N : ℤ) (i : ℕ) (s : ℤ) :=
  0 < i ∧ N = s*((u:ℤ)*i)

lemma switch_unique_left {s : ℤ} {i j : ℕ} (hu : 0 < u) (hs : s ≠ 0)
    (h : switchCell u N i s) (h' : switchCell u N j s) : i = j :=
  Int.ofNat_inj.mp (mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hu.ne')
    (mul_left_cancel₀ hs (h.2.symm.trans h'.2)))

lemma switch_unique_right {s t : ℤ} {i : ℕ} (hu : 0 < u)
    (h : switchCell u N i s) (h' : switchCell u N i t) : s = t :=
  mul_right_cancel₀ (mul_ne_zero (Int.ofNat_ne_zero.mpr hu.ne')
    (Int.ofNat_ne_zero.mpr h.1.ne')) (h.2.symm.trans h'.2)

lemma switch_sum (hu : 0 < u) (hs : ∀ s ∈ S, s ≠ 0) (F : ℕ → ℂ) (G : ℤ → ℂ)
    (hf : ∀ i < L, F i ≠ 0 → ∃ s ∈ S, switchCell u N i s)
    (hg : ∀ s ∈ S, G s ≠ 0 → ∃ i < L, switchCell u N i s)
    (he : ∀ i < L, ∀ s ∈ S, switchCell u N i s → F i = G s) :
    ∑ i ∈ range L, F i = ∑ s ∈ S, G s := by
  let K := fun i s => if switchCell u N i s then F i else 0
  calc
    _ = ∑ i ∈ range L, ∑ s ∈ S, K i s := by
      refine sum_congr rfl fun i hi => ?_
      by_cases hz : F i = 0
      · simp [K,hz]
      obtain ⟨s,hS,hc⟩ := hf i (mem_range.mp hi) hz
      rw [sum_eq_single_of_mem s hS]
      · exact (ite_eq_left hc).symm
      · exact fun t _ ht => ite_eq_right (fun hx => ht (switch_unique_right hu hx hc))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s hS => ?_
      by_cases hz : G s = 0
      · rw [hz]
        refine sum_eq_zero fun i hi => ?_
        by_cases hc : switchCell u N i s
        · exact (ite_eq_left hc).trans ((he i (mem_range.mp hi) s hS hc).trans hz)
        · exact ite_eq_right hc
      obtain ⟨i,hi,hc⟩ := hg s hS hz
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · exact (ite_eq_left hc).trans (he i hi s hS hc)
      · exact fun j _ hj => ite_eq_right (fun hx => hj (switch_unique_left hu (hs s hS) hx hc))

lemma switch_exists {i : ℕ} (hi : 0 < i) (hn : N ≠ 0) (hd : ((i*u:ℕ):ℤ) ∣ N) :
    ∃ s : ℤ, s ≠ 0 ∧ switchCell u N i s := by
  obtain ⟨s,rfl⟩ := hd
  refine ⟨s,right_ne_zero_of_mul hn,hi,?_⟩
  rw [Nat.cast_mul];ring

lemma switch_dvd {s : ℤ} {i : ℕ} (hu : 0 < u) (hs : s ≠ 0) (h : switchCell u N i s) :
    ((i*u:ℕ):ℤ) ∣ N ∧ N ≠ 0 := by
  have := h.1
  rw [h.2,Nat.cast_mul,mul_comm (i:ℤ)]
  exact ⟨dvd_mul_left _ _,mul_ne_zero hs (by positivity)⟩

end
end Inverse47

-- LawProduct
/-!
Product and dependent product laws. The component types may differ across slots.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


namespace Law
variable {α β I : Type*} [Fintype α] [Fintype β] [Fintype I] [DecidableEq I]
    {U : I → Type*} [∀ i, Fintype (U i)]

def prod (μ : Law α) (ν : Law β) : Law (α × β) where
  wt x := μ.wt x.1 * ν.wt x.2
  nn _ := mul_nonneg (μ.nn _) (ν.nn _)
  total := by rw [Fintype.sum_prod_type];simp only [←mul_sum,ν.total,mul_one,μ.total]

lemma prod_integral (μ : Law α) (ν : Law β) (f : α × β → ℂ) :
    (μ.prod ν).integral f = μ.integral (fun a => ν.integral (fun b => f (a,b))) := by
  rw [integral,Fintype.sum_prod_type]
  simp only [prod,integral,Complex.ofReal_mul,mul_assoc,mul_sum]

lemma prod_avg (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    (μ.prod ν).avg f = μ.avg (fun a => ν.avg (fun b => f (a,b))) := by
  rw [avg,Fintype.sum_prod_type]
  simp only [prod,avg,mul_assoc,mul_sum]

lemma integral_comm (μ : Law α) (ν : Law β) (f : α → β → ℂ) :
    μ.integral (fun a => ν.integral (f a)) =
      ν.integral (fun b => μ.integral (fun a => f a b)) := by
  simp only [integral,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma avg_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    μ.avg (fun a => ν.avg (f a)) = ν.avg (fun b => μ.avg (fun a => f a b)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def dpi (μ : ∀ i, Law (U i)) : Law (∀ i, U i) where
  wt x := ∏ i, (μ i).wt (x i)
  nn x := prod_nonneg fun i _ => (μ i).nn (x i)
  total := by rw [←Fintype.prod_sum]; simp only [total,prod_const_one]

def reswap (i : I) : Equiv.Perm ((∀ k, U k) × U i) :=
  let f := fun p : (∀ k, U k) × U i => (Function.update p.1 i p.2,p.1 i)
  have h : Function.Involutive f := by
    rintro ⟨x,a⟩
    simp [f,Function.update_idem]
  ⟨f,f,h,h⟩

lemma reswap_weight (μ : ∀ i, Law (U i)) (i : I) (p : (∀ k, U k) × U i) :
    ((dpi μ).prod (μ i)).wt (reswap i p) = ((dpi μ).prod (μ i)).wt p := by
  rcases p with ⟨x,a⟩
  change (∏ j, (μ j).wt (Function.update x i a j)) * (μ i).wt (x i) =
    (∏ j, (μ j).wt (x j)) * (μ i).wt a
  have he : ∏ j ∈ univ.erase i, (μ j).wt (Function.update x i a j) =
      ∏ j ∈ univ.erase i, (μ j).wt (x j) := prod_congr rfl fun j hj =>
    by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [←mul_prod_erase _ (fun j => (μ j).wt (Function.update x i a j)) (mem_univ i),
    ←mul_prod_erase _ (fun j => (μ j).wt (x j)) (mem_univ i),he,Function.update_self]
  ring

lemma resample (μ : ∀ i, Law (U i)) (i : I) (f : (∀ k, U k) → ℝ) :
    (dpi μ).avg f = (dpi μ).avg (fun x => (μ i).avg (fun a => f (Function.update x i a))) := by
  have h : ((dpi μ).prod (μ i)).avg (fun p => f p.1) =
      ((dpi μ).prod (μ i)).avg (fun p => f (Function.update p.1 i p.2)) := by
    refine (Fintype.sum_equiv (reswap (U:=U) i) _ _ (fun p => ?_)).symm
    rw [reswap_weight]
    rfl
  simpa only [prod_avg,avg_const] using h

end Law

end
end Inverse47

-- RepeatCost
/-!
Normalizing by each distinct prime only once. Each further occurrence pays at most one density loss on averaging.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


def repeatFactor (P : Finset ℕ) (a : ℕ) : ℝ := if a ∈ P then a else 1

lemma repeatFactor_nn (P : Finset ℕ) (a : ℕ) : 0 ≤ repeatFactor P a := by
  unfold repeatFactor;split <;> positivity

lemma repeatFactor_avg {α : Type*} [Fintype α] (μ : Law α) (z : α → ℕ)
    (hi : Function.Injective z) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ a, μ.wt a * z a ≤ B) (P : Finset ℕ) :
    μ.avg (fun a => repeatFactor P (z a)) ≤ 1 + P.card * B := by
  have he (a : α) : μ.wt a * repeatFactor P (z a) ≤ μ.wt a +
      (if z a ∈ P then B else 0) := by
    unfold repeatFactor
    split
    · exact (h a).trans (le_add_of_nonneg_left (μ.nn _))
    · simp
  have hc : (univ.filter fun a => z a ∈ P).card ≤ P.card :=
    card_le_card_of_injOn z (fun _ ha => (mem_filter.mp ha).2) hi.injOn
  refine (sum_le_sum (s:=univ) fun a _ => he a).trans ?_
  rw [sum_add_distrib,μ.total,←sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb) _

variable {I : Type*} [DecidableEq I]

def repeatCost (S : Finset I) (z : I → ℕ) :=
  (∏ i ∈ S, (z i:ℝ))/(massOf (S.image z):ℝ)

omit [DecidableEq I] in
lemma repeatCost_nn (S : Finset I) (z : I → ℕ) : 0 ≤ repeatCost S z :=
  div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)

lemma repeatCost_insert {i : I} {S : Finset I} (hi : i ∉ S) (z : I → ℕ) (hz : 0 < z i) :
    repeatCost (insert i S) z = repeatFactor (S.image z) (z i) * repeatCost S z := by
  rw [repeatCost,repeatCost,prod_insert hi,image_insert,repeatFactor]
  split
  next he => rw [insert_eq_of_mem he,mul_div_assoc]
  next he =>
    rw [massOf,prod_insert he,Nat.cast_mul,one_mul,massOf,mul_div_mul_left]
    positivity

variable [Fintype I] {U : I → Type*} [∀ i, Fintype (U i)]

omit [Fintype I] [∀ i, Fintype (U i)] in
lemma unchanged_cost (v : ∀ i, U i → ℕ) (x : ∀ i, U i) {S : Finset I} {i : I}
    (hi : i ∉ S) (a : U i) (hv : 0 < v i a) :
    repeatCost (insert i S) (fun j => v j (Function.update x i a j)) =
      repeatFactor (S.image (fun j => v j (x j))) (v i a) *
      repeatCost S (fun j => v j (x j)) := by
  have h (j) (hj : j ∈ S) : v j (Function.update x i a j) = v j (x j) := by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  rw [repeatCost_insert hi _ (by rw [Function.update_self]; exact hv),Function.update_self,
    repeatCost,repeatCost,image_congr h]
  rw [prod_congr rfl (fun j hj => congrArg Nat.cast (h j hj))]

theorem expected_repeat (μ : ∀ i, Law (U i)) (v : ∀ i, U i → ℕ)
    (hi : ∀ i, Function.Injective (v i)) (hv : ∀ i a, 0 < v i a)
    {B : ℝ} (hb : 0 ≤ B) (hw : ∀ i a, (μ i).wt a * v i a ≤ B) (S : Finset I) :
    (Law.dpi μ).avg (fun x => repeatCost S (fun i => v i (x i))) ≤
      (1 + Fintype.card I * B)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [repeatCost,massOf,Law.avg_const]
  | @insert i S hS ih =>
    rw [Law.resample μ i,card_insert_of_notMem hS,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [←Law.avg_mul_const]
    refine Law.avg_mono _ (fun x => ?_)
    simp only [unchanged_cost v x hS _ (hv i _)]
    let P := S.image fun j => v j (x j)
    have hc : P.card ≤ Fintype.card I := card_image_le.trans (card_le_univ _)
    have h := (repeatFactor_avg (μ i) (v i) (hi i) hb (hw i) P).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hb) _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (repeatCost_nn S (fun j => v j (x j))))
    exact le_of_eq (by simp only [Law.avg,sum_mul,mul_assoc,P])

end
end Inverse47

-- FracAction
/-!
Unit rational parameters descend to all divisors of an atom and allow multiplication by a common outside factor.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {q P H K l : ℕ} {v w : ℤ}

lemma frac_lift (hv : H.Coprime P) (hw : K.Coprime P) (hl : l.Coprime q)
    (hp : q ∣ P) (he : fracClass P v H = fracClass P w K) :
    fracClass q v (l*H) = fracClass q w (l*K) := by
  have h₁ := hv.of_dvd_right hp
  have h₂ := hw.of_dvd_right hp
  rw [frac_cross (hl.mul_left h₁) (hl.mul_left h₂)]
  have hd : (q:ℤ) ∣ v * K - w * H := (Int.natCast_dvd_natCast.mpr hp).trans
    ((frac_cross hv hw).mp he)
  convert dvd_mul_of_dvd_right hd (l:ℤ) using 1
  push_cast;ring

lemma frac_represent [NeZero P] (v : ℤ) :
    fracClass P (fracClass P v H).val 1 = fracClass P v H := by
  simp only [fracClass,Nat.cast_one,ZMod.inv_one,mul_one,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma frac_left {M : ℕ} {s : ℤ} (hm : M.Coprime H) (hr : K.Coprime H)
    (he : v * K - w * H = s*M) : fracClass H v M = fracClass H s K := by
  rw [frac_cross hm hr]
  have h : v * K - s*M = w*H := by linear_combination he
  rw [h];exact dvd_mul_left _ _

lemma frac_right {M : ℕ} {s : ℤ} (hm : M.Coprime K) (hl : H.Coprime K)
    (he : v * K - w * H = s*M) : fracClass K (-w) M = fracClass K s H := by
  rw [frac_cross hm hl]
  have h : (-w) * H - s*M = -(v*K) := by linear_combination he
  rw [h];exact dvd_neg.mpr (dvd_mul_left _ _)

end
end Inverse47

-- SmallTransform
/-!
Regular factors on a collection of small primes. The active subset controls the factors and every prime remains in the common denominator.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate

variable {C G G' D : Finset ℕ} {A : MasksFamily} {p d e : ℕ} {j k : ℤ}

def smallAtom (A : MasksFamily) (G : Finset ℕ) (p : ℕ) (z : ZMod p) : ℂ :=
  if hp : p.Prime then
    letI := Fact.mk hp
    if p ∈ G then spectrum (A p) z else 1
  else 0

def smallFT (A : MasksFamily) (C G : Finset ℕ) (d : ℕ) (j : ℤ) :=
  ∏ p ∈ C, smallAtom A G p (fracClass p j (massOf (C.erase p) * d))

lemma smallAtom_eq [Fact p.Prime] (z : ZMod p) :
    smallAtom A G p z = if p ∈ G then spectrum (A p) z else 1 := by
  rw [smallAtom,dite_eq_left (Fact.out : p.Prime)]

lemma atom_neg (A : MasksFamily) (G : Finset ℕ) (p : ℕ) (z : ZMod p) :
    smallAtom A G p (-z) = conj (smallAtom A G p z) := by
  by_cases hp : p.Prime
  · have := Fact.mk hp
    rw [smallAtom_eq,smallAtom_eq,spectrum_neg]
    split <;> simp
  · simp [smallAtom,hp]

lemma small_neg (A : MasksFamily) (C G : Finset ℕ) (d : ℕ) (j : ℤ) :
    smallFT A C G d (-j) = conj (smallFT A C G d j) := by
  simp only [smallFT,fracClass,Int.cast_neg,neg_mul,atom_neg,map_prod]

lemma active_congr (h : ∀ p ∈ C, p ∈ G ↔ p ∈ G') :
    smallFT A C G d j = smallFT A C G' d j := by
  refine prod_congr rfl fun p hp => ?_
  simp only [smallAtom,h p hp]

lemma small_union (hd : Disjoint C D) :
    smallFT A (C ∪ D) G d j =
    smallFT A C G (massOf D*d) j * smallFT A D G (massOf C*d) j := by
  rw [smallFT,prod_union hd,smallFT,smallFT]
  refine congrArg₂ (fun x y : ℂ => x*y) ?_ ?_
  · refine prod_congr rfl fun p hp => ?_
    have hn := disjoint_left.mp hd hp
    rw [erase_union_distrib,erase_eq_of_notMem hn,massOf_union
      (hd.mono_left (erase_subset p C)),mul_assoc]
  · refine prod_congr rfl fun p hp => ?_
    have hn := disjoint_left.mp hd.symm hp
    rw [erase_union_distrib,erase_eq_of_notMem hn,massOf_union
      (hd.mono_right (erase_subset p D)),mul_comm (massOf C),mul_assoc]

lemma small_trivial (hp : primeList C) (he : Disjoint C G) : smallFT A C G d j = 1 := by
  refine prod_eq_one fun p h => ?_
  have := Fact.mk (hp p h)
  rw [smallAtom_eq,ite_eq_right (disjoint_left.mp he h)]

lemma small_frac (hp : primeList C) (hd : d.Coprime (massOf C)) (he : e.Coprime (massOf C))
    (h : fracClass (massOf C) j d = fracClass (massOf C) k e) :
    smallFT A C G d j = smallFT A C G e k := by
  refine prod_congr rfl fun p hq => ?_
  have := Fact.mk (hp p hq)
  have hc : (massOf (C.erase p)).Coprime p :=
    (ZMod.isUnit_iff_coprime _ _).mp (isUnit_iff_ne_zero.mpr (cof_nz hp))
  rw [frac_lift hd he hc (massOf_dvd hq) h]

end
end Inverse47

-- BlockTransform
/-!
The joint regular transform of a giant and a disjoint finite set of small primes.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {A : MasksFamily} {δ : ℝ} {w w' : Giant} {d e l : ℕ} {j k : ℤ}
    {C G D G' : Finset ℕ}

def giantFT (A : MasksFamily) (δ : ℝ) (w : Giant) (d : ℕ) (j : ℤ) :=
  (Real.sqrt w.size:ℂ) * kept A w δ (fracClass w.size j d)

def blockSize (w : Giant) (C : Finset ℕ) := w.size * massOf C

def blockFT (A : MasksFamily) (δ : ℝ) (w : Giant) (C G : Finset ℕ) (d : ℕ) (j : ℤ) :=
  giantFT A δ w (massOf C*d) j * smallFT A C G (w.size*d) j

lemma giant_neg (A : MasksFamily) (δ : ℝ) (w : Giant) (d : ℕ) (j : ℤ) :
    giantFT A δ w d (-j) = conj (giantFT A δ w d j) := by
  rw [giantFT,fracClass,Int.cast_neg,neg_mul,kept_neg,giantFT,fracClass,map_mul,Complex.conj_ofReal]

lemma block_neg (A : MasksFamily) (δ : ℝ) (w : Giant) (C G : Finset ℕ) (d : ℕ) (j : ℤ) :
    blockFT A δ w C G d (-j) = conj (blockFT A δ w C G d j) := by
  rw [blockFT,giant_neg,small_neg,blockFT,map_mul]

lemma block_frac (hp : primeList C) (hw : w.size.Coprime (massOf C))
    (hd : d.Coprime (blockSize w C)) (he : e.Coprime (blockSize w C))
    (h : fracClass (blockSize w C) j d = fracClass (blockSize w C) k e) :
    blockFT A δ w C G d j = blockFT A δ w C G e k := by
  rw [blockFT,blockFT,giantFT,giantFT,
    frac_lift hd he hw.symm (show w.size ∣ blockSize w C from dvd_mul_right _ _) h]
  have hc : massOf C ∣ blockSize w C := dvd_mul_left _ _
  exact congrArg (_ * ·) (small_frac hp (hw.mul_left (hd.of_dvd_right hc))
    (hw.mul_left (he.of_dvd_right hc)) (frac_lift hd he hw hc h))

lemma block_lift (hp : primeList C) (hw : w.size.Coprime (massOf C))
    (hd : d.Coprime (blockSize w C)) (he : e.Coprime (blockSize w C))
    (hl : l.Coprime (blockSize w C))
    (h : fracClass (blockSize w C) j d = fracClass (blockSize w C) k e) :
    blockFT A δ w C G (l*d) j = blockFT A δ w C G (l*e) k :=
  block_frac hp hw (hl.mul_left hd) (hl.mul_left he) (frac_lift hd he hl (dvd_refl _) h)

lemma block_insert (hd : Disjoint C D) :
    blockFT A δ w (C ∪ D) G d j =
      blockFT A δ w C G (massOf D*d) j * smallFT A D G (blockSize w C*d) j := by
  rw [blockFT,blockFT,massOf_union hd,small_union hd,blockSize,
    mul_assoc (massOf C),mul_left_comm (massOf D) w.size,
    mul_left_comm (massOf C) w.size,mul_assoc w.size (massOf C),mul_assoc (giantFT _ _ _ _ _)]

end
end Inverse47

-- FullTransform
/-!
Exact grouping and reversal for the transforms in one transfer step. After the split, all held spectator primes stay in the denominator but have no ordinary factor.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {A : MasksFamily} {δ : ℝ} {w w' : Giant} {d e l : ℕ} {j k : ℤ}
    {C G D G' : Finset ℕ}

variable {E : Finset ℕ}

def fullFT (A : MasksFamily) (δ : ℝ) (w w' : Giant) (C G : Finset ℕ) (j : ℤ) :=
  giantFT A δ w (w'.size * massOf C) j *
    (giantFT A δ w' (w.size * massOf C) j * smallFT A C G (w.size*w'.size) j)

lemma full_split (hd : Disjoint D (C ∪ E)) (he : Disjoint C E) :
    fullFT A δ w w' (D ∪ (C ∪ E)) G j =
      blockFT A δ w C G (massOf D * blockSize w' E) j *
        (blockFT A δ w' E G (massOf D * blockSize w C) j *
          smallFT A D G (blockSize w C * blockSize w' E) j) := by
  rw [fullFT,massOf_union hd,massOf_union he,small_union hd,small_union he,massOf_union he]
  simp only [blockFT,blockSize,mul_assoc,mul_left_comm,mul_comm]

lemma full_key (hd : Disjoint D (C ∪ E)) (he : Disjoint C E) (hp : primeList C)
    (hw : w.size.Coprime (massOf C)) (hk : (blockSize w' E).Coprime (blockSize w C))
    (hr : (massOf D).Coprime (blockSize w C)) [NeZero (blockSize w C)] :
    fullFT A δ w w' (D ∪ (C ∪ E)) G j =
      blockFT A δ w C G (massOf D) (fracClass (blockSize w C) j (blockSize w' E)).val *
        (blockFT A δ w' E G (massOf D * blockSize w C) j *
          smallFT A D G (blockSize w C * blockSize w' E) j) := by
  have h := block_lift (A:=A) (δ:=δ) (G:=G) hp hw hk (Nat.coprime_one_left _) hr
    (frac_represent (H:=blockSize w' E) j).symm
  rw [Nat.mul_one] at h
  rw [full_split hd he,h]

lemma full_inactive (hd : Disjoint D (C ∪ E)) (he : Disjoint C E)
    (hp : primeList D) (hg : Disjoint D G) :
    fullFT A δ w w' (D ∪ (C ∪ E)) G j =
      blockFT A δ w C G (massOf D * blockSize w' E) j *
        blockFT A δ w' E G (massOf D * blockSize w C) j := by
  rw [full_split hd he,small_trivial hp hg,mul_one]

lemma block_active_congr (h : ∀ p ∈ C, p ∈ G ↔ p ∈ G') :
    blockFT A δ w C G d j = blockFT A δ w C G' d j := by
  rw [blockFT,blockFT,active_congr h]

lemma block_reverse {M : ℕ} {s : ℤ}
    (hc : primeList C) (he : primeList E)
    (hw : w.size.Coprime (massOf C)) (hw' : w'.size.Coprime (massOf E))
    (hm : M.Coprime (blockSize w C)) (hm' : M.Coprime (blockSize w' E))
    (hl : (massOf D).Coprime (blockSize w C))
    (hl' : (massOf D).Coprime (blockSize w' E))
    (hk : (blockSize w C).Coprime (blockSize w' E))
    (hd : Disjoint D (C ∪ E)) (hce : Disjoint C E)
    (hp : primeList D) (hg : Disjoint D G)
    (hs : j * blockSize w' E - k * blockSize w C = s*M) :
    blockFT A δ w C G (massOf D * M) j * conj (blockFT A δ w' E G (massOf D * M) k) =
      fullFT A δ w w' (D ∪ (C ∪ E)) G s := by
  rw [←block_neg,block_lift hc hw hm hk.symm hl (frac_left hm hk.symm hs),
    block_lift he hw' hm' hk hl' (frac_right hm' hk hs),full_inactive hd hce hp hg]

end
end Inverse47

-- HeldTransform
/-!
The two transforms of the held group are precisely the observer factor in the tree recursion.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {A : MasksFamily} {δ : ℝ} {w w' : Giant} {d e l : ℕ} {j k : ℤ}
    {C G D G' : Finset ℕ}

open OAI.Ostmann

lemma full_atom_arg {q : ℕ} [Fact q.Prime] (A : MasksFamily) (G : Finset ℕ)
    (hq : q ∈ G) (C : Finset ℕ) (j : ℤ) (d : ℕ) :
    smallAtom A G q (fracClass q j (massOf (C.erase q) * d)) =
      spectrum (A q) (j/(cof q C * (d:ZMod q))) := by
  rw [smallAtom_eq,ite_eq_left hq,fracClass,Nat.cast_mul,cof,div_eq_mul_inv]

lemma held_transform {N : ℕ} {b : Pieces} (hb : SafeParts N b) (s : NodeFrequencies)
    (p x y l r : ℕ) (hd : b.D ⊆ G) :
    smallFT A b.D G (p * massOf b.U * (x * massOf b.L * l)) s.left *
      conj (smallFT A b.D G (p * massOf b.U * (y * massOf b.R * r)) s.right) =
      heldProd A s b p x y l r := by
  rw [smallFT,smallFT,map_prod,←prod_mul_distrib,heldProd]
  refine prod_congr rfl fun q hq => ?_
  have := Fact.mk (hb.primesD _ hq)
  obtain ⟨h₁,h₂,h₃⟩ := hb.d_excl hq
  rw [full_atom_arg _ _ (hd hq),full_atom_arg _ _ (hd hq),heldAt_eq,localHeld,axisVal,axisVal,
    hb.left_cof,hb.right_cof,cof_eq h₃,cof_eq h₁,cof_eq h₂]
  simp only [Int.cast_natCast,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm]

end
end Inverse47

-- TransformEnergy
/-!
The exact pointwise energies of the two surviving factors. The product formula holds on the unit support of the integer input.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {A : MasksFamily} {δ : ℝ} {w w' : Giant} {d e l : ℕ} {j k : ℤ}
    {C G D G' : Finset ℕ}

variable {P E U : Finset ℕ} {i : ℕ}

lemma giantFT_energy (h : Masks U A)
    (hu : IsUnit (d:ZMod w.size)) (hd : IsUnit ((j:ZMod w.size)*(d:ZMod w.size)⁻¹)) (hi : IsUnit (i:ZMod w.size)) :
    ((‖giantFT A δ w (d*i) j‖^2:ℝ):ℂ) = giantEnergy A w δ j d i := by
  rw [giant_energy_unit h w δ j d i hd,ite_eq_left hi,giantFT,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity),
    fracClass,step_mul _ hu hi,Complex.ofReal_mul,Complex.ofReal_natCast]

lemma smallFT_energy (hd : Disjoint P E) (hp : primeList P)
    (he : primeList E) (hg : Disjoint P G) (hi : inputNZ E i) :
    ‖smallFT A (P ∪ E) G (w.size*i) j‖^2 = topEnergy A P E G j w i := by
  have : ∀ p : E, Fact p.val.Prime := fun p => ⟨he _ p.property⟩
  rw [small_union hd,small_trivial hp hg,one_mul,topEnergy,dite_eq_left he]
  rw [smallFT,norm_prod,←prod_pow,←prod_attach E,energyPart]
  refine prod_congr rfl fun p _ => ?_
  rw [smallAtom_eq,activeEnergy,energyScale,cof_union hd,cof_eq (disjoint_left.mp hd.symm p.property)]
  split
  · rw [div_div,Int.cast_natCast]
    simp only [fracClass,cof,Nat.cast_mul,div_eq_mul_inv,
      mul_assoc,mul_comm]
  · have hh := hi _ p.property
    rw [Int.cast_natCast] at hh
    rw [norm_one,one_pow,flag,ite_eq_left hh]

end
end Inverse47

-- RestEnergy
/-!
The diagonal terms after eliminating a block involve one absolute square. Newly restored small primes stay inactive in that square.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {A : MasksFamily} {δ : ℝ} {w w' : Giant} {d e l : ℕ} {j k : ℤ}
    {C G D G' : Finset ℕ}

variable {U E P Q S : Finset ℕ} {i : ℕ}

def restFT (A : MasksFamily) (δ : ℝ) (w : Giant) (E D G : Finset ℕ) (j : ℤ) (d : ℕ) :=
  blockFT A δ w E G (massOf D * d) j * smallFT A D G (d * blockSize w E) j

lemma restFT_eq (hd : Disjoint D (U ∪ E)) (he : Disjoint U E)
    (hp : primeList U) (hg : Disjoint U G) :
    restFT A δ w E D G j (i*massOf U) =
      giantFT A δ w (massOf (D ∪ (U ∪ E))*i) j *
        smallFT A (D ∪ (U ∪ E)) G (w.size*i) j := by
  rw [massOf_union hd,massOf_union he,small_union hd,small_union he,massOf_union he,
    small_trivial hp hg,one_mul]
  simp only [restFT,blockFT,blockSize,mul_assoc,mul_comm,mul_left_comm]

lemma restFT_energy (h : Masks S A) (hd : Disjoint D (U ∪ E)) (he : Disjoint U E)
    (hp : primeList U) (hg : Disjoint U G)
    (hc : D ∪ (U ∪ E) = C) (hc' : P ∪ Q = C) (hd' : Disjoint P Q)
    (hp' : primeList P) (he' : primeList Q) (hg' : Disjoint P G) (hi : inputNZ Q i)
    (hu : IsUnit (massOf C:ZMod w.size))
    (hj : IsUnit ((j:ZMod w.size)*(massOf C:ZMod w.size)⁻¹))
    (hw : IsUnit (i:ZMod w.size)) :
    ((‖restFT A δ w E D G j (i * massOf U)‖^2:ℝ):ℂ) =
      giantEnergy A w δ j (massOf C) i * topEnergy A P Q G j w i := by
  rw [restFT_eq hd he hp hg,hc,norm_mul,mul_pow,Complex.ofReal_mul,
    giantFT_energy h hu hj hw,←hc',smallFT_energy hd' hp' he' hg' hi]

end
end Inverse47

-- ParsevalMean
/-!
Mean-square bounds after scaling a complete residue class by an inverse unit.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {A : MasksFamily} {δ : ℝ} {w w' : Giant} {d e l : ℕ} {j k : ℤ}
    {C G D G' : Finset ℕ}

variable {S : Finset ℕ} {q : ℕ}

lemma uavg_rotate [NeZero q] (hd : IsUnit (d:ZMod q)) (f : ZMod q → ℝ) :
    uavg (fun t => f (t*(d:ZMod q)⁻¹)) = uavg f := by
  obtain ⟨u,hu⟩ := hd
  rw [← hu,ZMod.inv_coe_unit]
  exact uavg_perm u⁻¹.mulRight f

lemma giantParseval (h : Masks S A) (hw : d.Coprime w.size) :
    uavg (fun t : ZMod w.size =>
      ‖(Real.sqrt w.size:ℂ) * kept A w δ (t*(d:ZMod w.size)⁻¹)‖^2) ≤ 4 := by
  simp_rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (Nat.cast_nonneg w.size)]
  rw [uavg_const_mul,uavg_rotate ((ZMod.isUnit_iff_coprime _ _).mpr hw)
    (fun t => ‖kept A w δ t‖^2),uavg,ZMod.card,
    mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne w.size)]
  exact kept_energy h w δ

lemma atomParseval [Fact q.Prime] (h : Masks S A) (hq : 3 ≤ q)
    (hd : IsUnit (d:ZMod q)) :
    uavg (fun t : ZMod q => ‖smallAtom A G q (t*(d:ZMod q)⁻¹)‖^2) ≤ 2 := by
  rw [uavg_rotate hd (fun t => ‖smallAtom A G q t‖^2)]
  simp_rw [smallAtom_eq]
  by_cases hg : q ∈ G
  · simp_rw [ite_eq_left hg]
    rw [uavg,ZMod.card,inv_mul_le_iff₀ (show (0:ℝ)<q by positivity),mul_comm]
    exact spectrum_bound hq (h _ Fact.out).2
  · simp_rw [ite_eq_right hg,norm_one,one_pow]
    rw [uavg_const]
    norm_num

lemma smallParseval (h : Masks S A) (hp : primeList C) (hq : ∀ q ∈ C, 3 ≤ q)
    [∀ p : C, Fact p.val.Prime] (hd : d.Coprime (massOf C)) :
    uavg (fun t : PrimeResidues C => ∏ p : C,
      ‖smallAtom A G p.val (t p * ((massOf (C.erase p.val)*d:ℕ):ZMod p.val)⁻¹)‖^2) ≤
      2 ^ C.card := by
  rw [uavg_pi (T := fun p : C => ZMod p.val)
    (fun p t => ‖smallAtom A G p.val (t * ((massOf (C.erase p.val)*d:ℕ):ZMod p.val)⁻¹)‖^2)]
  conv_rhs => rw [← Fintype.card_coe,← card_univ,← prod_const]
  refine prod_le_prod₀ (fun p _ => uavg_nonneg fun _ => sq_nonneg _) fun p _ =>
    atomParseval h (hq _ p.property) ?_
  rw [Nat.cast_mul]
  exact (isUnit_iff_ne_zero.mpr (cof_nz hp)).mul
    ((ZMod.isUnit_iff_coprime _ _).mpr (hd.of_dvd_right (massOf_dvd p.property)))

end
end Inverse47

-- BlockCauchy
/-!
Cauchy cost of eliminating one Fourier block. Dormant coordinates need no restrictions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {A : MasksFamily} {δ : ℝ} {w w' : Giant} {d e l : ℕ} {j k : ℤ}
    {C G D G' : Finset ℕ}

lemma blockFT_cauchy {S : Finset ℕ} (h : Masks S A) (hp : primeList C)
    (hq : ∀ q ∈ C, 3 ≤ q) (hw : w.size.Coprime (massOf C))
    (hd : d.Coprime (blockSize w C)) [NeZero (blockSize w C)] :
    (∑ r : ZMod (blockSize w C), ‖blockFT A δ w C G d r.val‖^2) ≤
      4*2^C.card*(blockSize w C:ℝ) := by
  have : ∀ p : C, Fact p.val.Prime := fun p => ⟨hp _ p.property⟩
  let e : ZMod (blockSize w C) ≃+* ZMod w.size × PrimeResidues C := (ZMod.chineseRemainder hw).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (primesCRT hp))
  let f := fun t : ZMod w.size =>
    ‖(Real.sqrt w.size:ℂ) * kept A w δ (t*((massOf C*d:ℕ):ZMod w.size)⁻¹)‖^2
  let g := fun t : PrimeResidues C => ∏ p : C,
    ‖smallAtom A G p.val (t p * ((massOf (C.erase p.val)*(w.size*d):ℕ):ZMod p.val)⁻¹)‖^2
  rw [mul_comm _ (blockSize w C:ℝ),← inv_mul_le_iff₀
    (show (0:ℝ) < blockSize w C by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))]
  let b := fun r : ZMod (blockSize w C) => ‖blockFT A δ w C G d r.val‖^2
  suffices hb : uavg b ≤ 4*2^C.card by simpa only [b,uavg,ZMod.card] using hb
  rw [uavg_transfer (f:=b) e.toEquiv (g := fun z => f z.1 * g z.2) ?_,uavg_mul_sep]
  · obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hd
    exact mul_le_mul (giantParseval h (hw.symm.mul_left h₁))
      (smallParseval h hp hq (hw.mul_left h₂))
      (uavg_nonneg fun t => prod_nonneg fun p _ => sq_nonneg _) (by norm_num)
  · intro r
    have hv : e r = ((r.val:ZMod w.size),fun p : C => (r.val:ZMod p.val)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val r]
      rw [map_natCast]
      rfl
    unfold b
    change _ = f (e r).1 * g (e r).2
    rw [hv,blockFT,norm_mul,mul_pow,giantFT,smallFT,norm_prod,←prod_pow,←prod_attach C]
    simp only [f,g,fracClass,Int.cast_natCast]
    rfl

end
end Inverse47

-- FiniteGram
/-!
A weighted finite Gram matrix. Its underlying nonnegative measure need not have total mass one.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open scoped ComplexConjugate
variable {Ω I α β : Type*} [Fintype Ω] [Fintype I] [Fintype α] [Fintype β] 
    {μ : Ω → ℝ} {B : ℝ}

def gram (μ : Ω → ℝ) (f g : Ω → ℂ) := ∑ w, (μ w:ℂ)*(f w * conj (g w))
def energy (μ : Ω → ℝ) (f : Ω → ℂ) := ∑ w, μ w * ‖f w‖^2

lemma energy_nonneg (hp : ∀ w, 0 ≤ μ w) (f : Ω → ℂ) : 0 ≤ energy μ f :=
  sum_nonneg fun w _ => mul_nonneg (hp w) (sq_nonneg _)

lemma gram_self (μ : Ω → ℝ) (f : Ω → ℂ) :
    gram μ f f = (energy μ f:ℂ) := by
  simp only [gram,energy,Complex.ofReal_sum,Complex.ofReal_mul,Complex.mul_conj',
    Complex.ofReal_pow]

lemma norm_gram_self (hp : ∀ w, 0 ≤ μ w) (f : Ω → ℂ) :
    ‖gram μ f f‖ = energy μ f := by
  rw [gram_self,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (energy_nonneg hp f)]

lemma gram_le (hp : ∀ w, 0 ≤ μ w) (f g : Ω → ℂ)
    (hf : energy μ f ≤ B) (hg : energy μ g ≤ B) : ‖gram μ f g‖ ≤ B := by
  have h := weighted_cauchy univ μ (fun w _ => hp w) f (fun w => conj (g w))
  simp only [RCLike.norm_conj] at h
  have he : 0 ≤ energy μ f := energy_nonneg hp _
  have hb : 0 ≤ B := he.trans hf
  have ht : ‖gram μ f g‖^2 ≤ B^2 :=
    h.trans ((mul_le_mul hf hg (energy_nonneg hp _) hb).trans_eq (sq B).symm)
  exact le_of_sq_le_sq ht hb

lemma gram_sum_left (μ : Ω → ℝ) (p : α → ℝ) (f : α → Ω → ℂ) (g : Ω → ℂ) :
    gram μ (fun w => ∑ i, (p i:ℂ)*f i w) g =
      ∑ i, (p i:ℂ)*gram μ (f i) g := by
  simp only [gram,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun w _ => by ring

lemma gram_sum_right (μ : Ω → ℝ) (p : α → ℝ) (f : Ω → ℂ) (g : α → Ω → ℂ) :
    gram μ f (fun w => ∑ i, (p i:ℂ)*g i w) =
      ∑ i, (p i:ℂ)*gram μ f (g i) := by
  simp only [gram,map_sum,map_mul,Complex.conj_ofReal,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun w _ => by ring

lemma gram_sum_bound (μ : Ω → ℝ) {p : α → ℝ} (hp : ∀ i, 0 ≤ p i)
    (f g : α → Ω → ℂ) {K : α → α → ℝ} (h : ∀ i j, ‖gram μ (f i) (g j)‖ ≤ K i j) :
    ‖gram μ (fun w => ∑ i, (p i:ℂ)*f i w) (fun w => ∑ i, (p i:ℂ)*g i w)‖ ≤
      ∑ i, p i * ∑ j, p j * K i j := by
  rw [gram_sum_left μ p f]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _),gram_sum_right μ p _ g]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)) (hp _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _)]
  exact mul_le_mul_of_nonneg_left (h i j) (hp _)

end
end Inverse47

