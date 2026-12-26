import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U02
import Conjectures.Goldbach.MontgomeryVaughan1973BrunTitchmarshExplicit
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger003 for the common LinnikFiveUnconditional environment.

/- HyJoin -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {L t j k K y z : ℕ}
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] {c : P → ℝ}
variable {u : P → ℕ} {b : P → Fin L} {A : Finset P}
variable {B : Finset P}

lemma separated (ha : A ∈ short u b k y K j) (hb : B ∈ tail b K j) :
    Disjoint A B := disjoint_left.mpr fun p hp hq =>
  not_lt.mpr ((mem_filter.mp hb).2 p hq) ((mem_filter.mp ha).2 p hp)

lemma recover (ha : A ∈ short u b k y K j) (hb : B ∈ tail b K j) :
    front b j (A ∪ B) = A ∧ back b j (A ∪ B) = B := by
  have a := (mem_filter.mp ha).2
  have b' := (mem_filter.mp hb).2
  constructor
  all_goals
    ext p
    simp [front,back]
    specialize a p
    specialize b' p
    grind

lemma add (hkj : k ≤ j) (ha : A ∈ short u b k y K j) (hb : B ∈ tail b K j) :
    A ∪ B ∈ cutset u b k y K := by
  obtain ⟨hv,hp⟩ := mem_filter.mp ha
  obtain ⟨hm,hq⟩ := mem_filter.mp hb
  obtain ⟨h₀,hu⟩ := mem_filter.mp hv
  have e : front b k (A ∪ B) = front b k A := by
    ext p
    specialize hq p
    simp only [front,mem_filter,mem_union]
    grind
  refine mem_filter.mpr ⟨in_sheet.mpr ?_,by rw [e]; exact hu⟩
  intro i
  by_cases hi : i.val < j
  · apply le_trans _ (in_sheet.mp h₀ i)
    apply card_le_card
    intro p h
    have hp' := (mem_filter.mp h).2
    have ht : (b p.val).val < j := by rw [p.property];exact hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hp').resolve_right
      fun he => not_lt.mpr (hq _ he) ht⟩
  apply le_trans _ (in_sheet.mp hm i)
  apply card_le_card
  intro p h
  have ht : ¬(b p.val).val < j := by rw [p.property];exact hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp (mem_filter.mp h).2).resolve_left
    fun he => ht (hp _ he)⟩


end
end Linnik2.Sieve.Shell.Hybrid

end

/- HyFactor -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {L t j k K y z : ℕ}
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] {c : P → ℝ}
variable {u : P → ℕ} {b : P → Fin L} {A : Finset P}
variable {B : Finset P}

lemma factored (hkj : k ≤ j) (u : P → ℕ) (b : P → Fin L) (y K : ℕ) (g : P → ℝ) :
    (∑ A ∈ cutset u b k y K, ∏ p ∈ A, g p) =
      (∑ A ∈ short u b k y K j, ∏ p ∈ A, g p) *
      (∑ B ∈ tail b K j, ∏ p ∈ B, g p) := by
  rw [sum_mul_sum,←sum_product']
  symm
  refine sum_bij (fun v _ => v.1 ∪ v.2) ?_ ?_ ?_ ?_
  · intro v hv
    exact add hkj (mem_product.mp hv).1 (mem_product.mp hv).2
  · intro x hx z hz e
    have a := recover (mem_product.mp hx).1 (mem_product.mp hx).2
    have b' := recover (mem_product.mp hz).1 (mem_product.mp hz).2
    rw [e] at a
    exact Prod.ext (a.1.symm.trans b'.1) (a.2.symm.trans b'.2)
  · intro S hS
    exact ⟨(_, _),mem_product.mpr (split hkj hS),join b j S⟩
  · intro x hx
    exact (prod_union (separated (mem_product.mp hx).1 (mem_product.mp hx).2)).symm

lemma weight_split [∀ p, DecidableEq (Ω p)]
    (hkj : k ≤ j) (u : P → ℕ) (b : P → Fin L) (y K : ℕ) (c : P → ℝ) (s x : Space Ω) :
    squareWeight c (cutset u b k y K) s x =
      squareWeight c (short u b k y K j) s x * squareWeight c (tail b K j) s x := by
  unfold squareWeight poly basis mass diag
  rw [factored hkj, factored hkj, mul_pow,mul_div_mul_comm]


end
end Linnik2.Sieve.Shell.Hybrid

end

/- HySave -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {L t j k K y z : ℕ}
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] {c : P → ℝ}
variable {u : P → ℕ} {b : P → Fin L} {A : Finset P}
variable {B : Finset P}

lemma saved (h : Law Ω c) (g : light Ω b 20) (hK : 0 < K) :
    (∏ p, c p) ≤ mass Ω c (sheet b (limits K)) + (20 / K) * ∏ p, c p := by
  apply (keep h b _ (limits_pos hK)).trans
  apply add_le_add le_rfl
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun p _ => zero_le_one.trans (h.lo p))
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  apply le_trans _ (mul_le_of_le_one_right (by positivity : 0 ≤ (20:ℝ)/K) (Bins.budget hK L))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_div_assoc,div_mul_cancel₀ _ hK'.ne']
  exact div_le_div_of_nonneg_right (g i) (Nat.cast_nonneg _)

lemma retain (h : Law Ω c) (g : light Ω b 20) (hK : 0 < K) (hu : ∀ p, 1 ≤ u p)
    (k y : ℕ) :
    mass Ω c (divisors u y) ≤ mass Ω c (cutset u b k y K) + (20 / K) * ∏ p, c p := by
  let S := sheet b (limits K)
  have hd (A : Finset P) : 0 ≤ diag Ω c A :=
    prod_nonneg fun p _ => mul_nonneg (zero_le_one.trans (h.lo p)) rate_nn
  have inc : divisors u y ∩ S ⊆ cutset u b k y K := by
    intro A ha
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
    have hp : ∏ p ∈ front b k A, u p ≤ ∏ p ∈ A, u p :=
      prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun _ _ => Nat.zero_le _)
        (fun p _ _ => hu p)
    exact mem_filter.mpr ⟨h₂,hp.trans (mem_filter.mp h₁).2⟩
  have ha := saved h g hK
  have e : mass Ω c ((univ : Finset (Finset P)) \ S) ≤ 20 / K * ∏ p, c p := by
    rw [mass,sum_sdiff_eq_sub (subset_univ _),
      show (univ : Finset (Finset P)) = (univ : Finset P).powerset by ext; simp,full_mass h]
    rw [sub_le_iff_le_add,add_comm]
    exact ha
  unfold mass
  rw [← sum_inter_add_sum_sdiff (divisors u y) S]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => hd _))
    ((sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (subset_univ _) (Subset.refl S))
      (fun _ _ _ => hd _)).trans e)


end
end Linnik2.Sieve.Shell.Hybrid

end

/- HyPrefix -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {P : Type*} [Fintype P] [DecidableEq P] {L t j k K y z : ℕ}
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] {c : P → ℝ}
variable {u : P → ℕ} {b : P → Fin L} {A : Finset P}
variable {B : Finset P}

omit [DecidableEq P] in
theorem light_prefix (g : light Ω b 20) (j : ℕ) :
    ∑ p ∈ front b j univ, rate (Ω p) ≤ 20*(j:ℝ) := by
  let J := univ.filter (fun i : Fin L => i.val < j)
  have hn : J.card ≤ j := by
    rw [← card_range j]
    exact card_le_card_of_injOn Fin.val (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
      (Fin.val_injective.injOn)
  rw [front,sum_filter,←Fintype.sum_fiberwise b]
  calc
    _ = ∑ i ∈ J, ∑ p : Part b i, rate (Ω p.val) := by
      unfold J
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < j
      · rw [ite_eq_left hi]
        exact sum_congr rfl fun p _ => ite_eq_left (by rw [p.property]; exact hi)
      rw [ite_eq_right hi]
      exact sum_eq_zero fun p _ => ite_eq_right (by rw [p.property];exact hi)
    _ ≤ ∑ _i ∈ J, (20:ℝ) := sum_le_sum fun i _ => g i
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)

lemma prefix_inside : short u b k y K j ⊆ (front b j univ).powerset := by
  intro A h
  exact mem_powerset.mpr fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2 _ hp⟩

lemma prefix_mass (h : Law Ω c) (g : light Ω b 20) (u : P → ℕ) (k y K j : ℕ) :
    mass Ω c (short u b k y K j) ≤ exp (40*j) := by
  have hn (p : P) : 0 ≤ c p := zero_le_one.trans (h.lo p)
  refine le_trans (sum_le_sum_of_subset_of_nonneg prefix_inside
    (fun _ _ _ => prod_nonneg fun p _ => mul_nonneg (hn p) rate_nn)) ?_
  rw [full_mass h]
  have hp (p : P) : c p ≤ exp (2*rate (Ω p)) := by
    have t := mul_le_mul_of_nonneg_right (h.hi p) (rate_nn (Ω:=Ω p))
    exact le_trans (by linarith only [t,h.form p]) (add_one_le_exp _)
  apply le_trans (prod_le_prod₀ (fun p _ => hn p) (fun p _ => hp p))
  rw [←exp_sum,exp_le_exp,←mul_sum]
  linarith only [light_prefix g j]


end
end Linnik2.Sieve.Shell.Hybrid

end

/- HyLevel -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {S : Band} {L t j k K y z : ℕ} {A B : Finset S.Idx} {δ ε : ℝ}

lemma tail_total (K L j : ℕ) :
    (∑ i : Fin L, if j ≤ i.val then (limits K i : ℝ)/2^i.val else 0) ≤ K * carry j := by
  let v (i : ℕ) := (K:ℝ) * carry (max j i)
  let w (i : ℕ) := if j ≤ i then (width K i:ℝ)/2^i else 0
  have e (i : ℕ) : w i = v i - v (i+1) := by
    unfold w v
    by_cases h : j ≤ i
    · rw [ite_eq_left h,max_eq_right h,max_eq_right (h.trans (Nat.le_succ _)),
        carry_step,mul_sub]
    rw [ite_eq_right h,max_eq_left (by omega),max_eq_left (by omega),sub_self]
  change (∑ i : Fin L, w i.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range w L]
  simp_rw [e]
  rw [sum_range_sub']
  unfold v
  rw [max_eq_left (Nat.zero_le _)]
  exact sub_le_self _ (by unfold carry; positivity)

lemma short_log (hs : ∀ p, S.num p ≤ y) (ha : A ∈ tail (partition S y) K j) :
    ∑ p ∈ A, log (S.num p) ≤ (K*carry j) * log y := by
  obtain ⟨ha,hp⟩ := mem_filter.mp ha
  apply le_trans _ (mul_le_mul_of_nonneg_right (tail_total K (y+1) j) (log_natCast_nonneg _))
  have e : (∑ p ∈ A, log (S.num p)) =
      ∑ p, if p ∈ A then log (S.num p) else 0 := by rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [e,←Fintype.sum_fiberwise (partition S y),sum_mul]
  apply sum_le_sum
  intro i _
  by_cases hi : j ≤ i.val
  · apply (group_estimate hs A i).trans
    rw [ite_eq_left hi,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (in_sheet.mp ha i))
      (div_nonneg (log_natCast_nonneg _) (by positivity))
  rw [ite_eq_right hi,zero_mul]
  apply le_of_eq
  exact sum_eq_zero fun p _ => ite_eq_right fun ht => hi (by
    rw [←p.property]
    exact hp _ ht)


end
end Linnik2.Sieve.Shell.Hybrid

end

/- HyDegree -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins
open scoped BigOperators Topology
noncomputable section

variable {S : Band} {L t j k K y z : ℕ} {A B : Finset S.Idx} {δ ε : ℝ}
def total (S : Band) (y K k : ℕ) :=
  cutset S.num (partition S y) k y K

def rest (S : Band) (y K j : ℕ) :=
  tail (partition S y) K j

lemma cost_of_tail (hy : 0 < y) (hs : ∀ p, S.num p ≤ y) (ha : A ∈ rest S y K j) :
    (↑(∏ p ∈ A, S.num p):ℝ) ≤ (y:ℝ) ^ ((K:ℝ)*carry j) := by
  have hx := short_log hs ha
  calc
    _ = exp (∑ p ∈ A, log (S.num p)) := by
      rw [Nat.cast_prod,Real.exp_sum]
      exact prod_congr rfl fun p _ => (exp_log (Nat.cast_pos.mpr (S.prime p).pos)).symm
    _ ≤ exp (K*carry j * log y) := exp_le_exp.mpr hx
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hy),mul_comm]

lemma cost_of_total (hy : 0 < y) (hs : ∀ p, S.num p ≤ y) (ha : A ∈ total S y K k) :
    (↑(∏ p ∈ A, S.num p):ℝ) ≤ (y:ℝ) ^ (1+(K:ℝ)*carry k) := by
  have ht := (split (le_refl k) ha).2
  have hl : ∏ p ∈ front (partition S y) k A, S.num p ≤ y := (mem_filter.mp ha).2
  rw [←Hybrid.join (partition S y) k A,prod_union (separate ..),Nat.cast_mul,
    Real.rpow_add (Nat.cast_pos.mpr hy),Real.rpow_one]
  exact mul_le_mul (Nat.cast_le.mpr hl) (cost_of_tail hy hs ht) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem carry_limit (K : ℕ) : Tendsto (fun j => (K:ℝ)*carry j) atTop (𝓝 0) := by
  have h (k : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)
  have g := ((((h 2).add ((h 1).const_mul 5)).add ((h 0).const_mul 8)).const_mul 2).const_mul (K:ℝ)
  simp only [mul_zero,add_zero] at g
  refine g.congr' (Eventually.of_forall fun j => ?_)
  unfold carry
  ring


end
end Linnik2.Sieve.Shell.Hybrid

end

/- FineLimit -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [LinearOrder P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ}
variable {D : Finset (Finset P)}

omit [Fintype I] [DecidableEq I] [∀ p, Fintype (Ω p)] [∀ p, DecidableEq (Ω p)] [Fintype P] [LinearOrder P] [∀ p, Nonempty (Ω p)] in
lemma collision_sub (g : Collision s d) (A : Finset I) :
    Collision (fun p (i : A) => s p i.val) d :=
  ⟨g.1,fun p i j ne => g.2 p i j (fun e => ne (Subtype.ext e))⟩

omit [LinearOrder P] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)] in
lemma friction_pos (I : Type*) [Fintype I] [DecidableEq I] (hd : ∀ p, 0 ≤ d p) :
    0 ≤ friction I Ω d :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => toll_nn hd _)

omit [LinearOrder P] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)] in
lemma friction_sub (A : Finset I) (hd : ∀ p, 0 ≤ d p) :
    friction (↥A) Ω d ≤ friction I Ω d := by
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => toll_nn hd _)
  unfold price
  apply Nat.cast_le.mpr
  simp only [Fintype.card_finset,Slot,Fintype.card_prod,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (card_le_univ A))

def fineFee (I : Type*) [Fintype I] [DecidableEq I] (Ω : P → Type*) [∀ p, Fintype (Ω p)]
    (d : P → ℝ) :=
  friction I Ω d * ((2:ℝ)^Fintype.card I * Real.exp (friction I Ω d))

omit [LinearOrder P] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)] in
lemma fee_sub (A : Finset I) (hd : ∀ p, 0 ≤ d p) :
    fineFee (↥A) Ω d ≤ fineFee I Ω d := by
  have e := friction_sub (Ω:=Ω) A hd
  refine mul_le_mul e (mul_le_mul ?_ (Real.exp_le_exp.mpr e) (Real.exp_pos _).le
    (by positivity)) (by positivity) (friction_pos I hd)
  rw [Fintype.card_coe]
  exact pow_le_pow_right₀ (by norm_num) (card_le_univ A)


end
end Linnik2.Sieve.Shell

end

/- FineSubset -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [LinearOrder P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ}
variable {D : Finset (Finset P)}

omit [Fintype I] [DecidableEq I] in
lemma mean_plain (hD : ∅ ∈ D) (h : Law Ω c) (s : Sites I Ω) (i : I) :
    (𝔼 x, squareWeight c D (oneSite s i) x) = 1 := by
  have hm := (zero_lt_one.trans_le (mass_lower h hD)).ne'
  simp only [squareWeight,div_eq_mul_inv,←expect_mul,square h,mul_inv_cancel₀ hm]

lemma truncated (hD : ∅ ∈ D) (h : Law Ω c) (g : Collision s d)
    (hm : (∏ p, c p) ≤ 2 * mass Ω c D) :
    |(𝔼 x, ∏ i, squareWeight c D (oneSite s i) x) - 1| ≤ fineFee I Ω d := by
  have e := normalized hD h g
  rw [independent (Ω:=fun _ : I => Space Ω)
    (fun i x => squareWeight c D (oneSite s i) x)] at e
  simp only [mean_plain hD h,prod_const_one] at e
  have hp := zero_lt_one.trans_le (mass_lower h hD)
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (friction_pos I g.1)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (div_nonneg (prod_nonneg fun _ _ => zero_le_one.trans (h.lo _)) hp.le)
    ((div_le_iff₀ hp).mpr hm) _

lemma trunc_sub (hD : ∅ ∈ D) (h : Law Ω c) (g : Collision s d)
    (hm : (∏ p, c p) ≤ 2 * mass Ω c D) (A : Finset I) :
    |(𝔼 x, ∏ i ∈ A, squareWeight c D (oneSite s i) x) - 1| ≤ fineFee I Ω d := by
  have e := (truncated hD h (collision_sub g A) hm).trans (fee_sub A g.1)
  have t (x : Space Ω) := prod_attach A fun i => squareWeight c D (oneSite s i) x
  simp_rw [←t]
  exact e


end
end Linnik2.Sieve.Shell

end

/- FineCenter -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {P I : Type*} [Fintype I] [DecidableEq I] [LinearOrder P] [Fintype P]
variable {Ω : P → Type*} [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)] [∀ p, DecidableEq (Ω p)]
variable {s : Sites I Ω} {c d : P → ℝ}
variable {D : Finset (Finset P)}

def finePenalty (I : Type*) [Fintype I] [DecidableEq I]
    (Ω : P → Type*) [∀ p, Fintype (Ω p)] (d : P → ℝ) :=
  (2:ℝ)^Fintype.card I * fineFee I Ω d

theorem fine_model [Nonempty I] (hD : ∅ ∈ D) (h : Law Ω c) (g : Collision s d)
    (hm : (∏ p, c p) ≤ 2 * mass Ω c D) :
    |𝔼 x, ∏ i, centered c D (oneSite s i) x| ≤ finePenalty I Ω d := by
  let u (x : Space Ω) (i : I) := squareWeight c D (oneSite s i) x
  let v (_ : Unit) (_ : I) := (1:ℝ)
  have a (A : Finset I) :
      |fragment (fun _ => 1) u A - fragment (fun _ => 1) v A| ≤ fineFee I Ω d := by
    simpa only [fragment,u,v,prod_const_one,one_mul,expect_const univ_nonempty]
      using trunc_sub hD h g hm A
  have b := whole_error a
  have e : full (fun _ => 1) v = 0 := by simp [full,v]
  rw [e,sub_zero] at b
  simpa only [full,one_mul,u,squareWeight,centered,finePenalty] using b


end
end Linnik2.Sieve.Shell

end

/- FineLine -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

theorem Setup.fine_window [Nonempty I] (h : Setup q u c v D H z)
    (hm : (∏ p, v p) ≤ 2 * mass (Rings u) v D) (s : Sites I (Rings q))
    {t : Sites I (Rings u)} {d : Q → ℝ} (g : Collision t d) (hb : b ≤ n) (r a : ℕ) :
    |𝔼 x : ZMod n, segment a b x * blend s t c v D x| ≤
    (∏ p, c p)^Fintype.card I *
      (2*spill I q u D.card (disc I n H r z) r + finePenalty I (Rings u) d) := by
  have l := h.interval s t hb r a
  have k := fine_model h.zero h.law g hm
  have w : (↑(b-a:ℕ):ℝ)/n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (Nat.sub_le b a).trans hb)
    (Nat.cast_nonneg _)
  have j := (mul_le_of_le_one_left (abs_nonneg _) w).trans k
  have p := mul_le_mul j (ref_bound s h.one) (abs_nonneg _) ((abs_nonneg _).trans k)
  rw [←abs_of_nonneg (show 0 ≤ (↑(b-a:ℕ):ℝ)/n by positivity),←abs_mul,←abs_mul] at p
  have y := (abs_add_le _ _).trans (add_le_add l p)
  rw [sub_add_cancel] at y
  exact y.trans_eq (by ring)


end
end Linnik2.Sieve.Shell

end

/- FineWrap -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

open Ram
variable {P Q : Type*} [Fintype P] [LinearOrder P] [Fintype Q] [LinearOrder Q]
variable {q : P → ℕ} {u : Q → ℕ} [∀ p, NeZero (q p)] [∀ p, NeZero (u p)]
variable {I : Type*} [Fintype I] [DecidableEq I] {c : P → ℝ} {v : Q → ℝ}
variable {H z r n a b : ℕ} [NeZero n] {D : Finset (Finset Q)}

theorem Setup.fine_wrapped [Nonempty I] (h : Setup q u c v D H z)
    (hm : (∏ p, v p) ≤ 2 * mass (Rings u) v D) (y : I → ZMod n)
    {d : (I → Bool) → Q → ℝ} (g : ∀ k, Collision (points u y k) (d k)) (r : ℕ) :
    |𝔼 x : ZMod n, ∏ i, signal q u c v D (x-y i)| ≤
    ∑ k, (∏ p, c p)^Fintype.card I *
      (2*spill I q u D.card (disc I n H r z) r + finePenalty I (Rings u) (d k)) := by
  let w (i : I) := (y i).val
  have j (x : ZMod n) : (∏ i, signal q u c v D (x-y i)) =
      ∑ k, zone w k x * blend (points q y k) (points u y k) c v D x := by
    dsimp only [w]
    simp_rw [←zone_bridge,←sum_mul,zone_sum,one_mul]
  simp_rw [j,partial_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  obtain ⟨a,b,hb,e⟩ := zone_segment (n:=n) w k
  rw [e]
  exact h.fine_window hm _ (g k) hb r a


end
end Linnik2.Sieve.Shell

end

/- FineBand -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {n z : ℕ} [NeZero n] (S : Band)

def Band.weight (z : ℕ) (x : ZMod n) :=
  squareWeight S.muler (divisors S.num z) (fun _ => 0) (sample S.num x)

lemma Band.prepare (hz : 1 < z) : Setup (fun _ : Fin 0 => 1) S.num (fun _ => 1)
    S.muler (divisors S.num z) 1 z := by
  refine ⟨fun i => Fin.elim0 i, S.pair,fun _ i => Fin.elim0 i,le_rfl,
    fun _ => le_rfl,fun _ => le_rfl, S.law, ?_,fun _ h => (mem_filter.mp h).2⟩
  simp [divisors,hz.le]

def truncateCost (I : Type*) [Fintype I] (n z : ℕ) :=
  2*((z:ℝ)^Fintype.card (Slot I) * disc I n 1 1 z)

theorem Band.centered_bound (hz : 1 < z)
    (hm : (∑ p, Real.log (S.num p)/(S.num p : ℝ)) ≤ Real.log z / 2)
    (y : I → ZMod n) {d : (I → Bool) → S.Idx → ℝ} (g : ∀ k, Collision (points S.num y k) (d k)) :
    |Sieve.centered y (S.weight z)| ≤
      ∑ k, (truncateCost I n z + finePenalty I (Rings S.num) (d k)) := by
  have j := (S.prepare hz).fine_wrapped (by linarith only [retain S.law hz hm]) y g 1
  simp [signal,rough,spill,tail,univ_eq_empty (α:=Fin 0)] at j
  apply j.trans
  apply sum_le_sum
  intro k _
  have l := card_divisors S.pair S.two z
  have e : 0 ≤ disc I n 1 1 z := by unfold disc cost; positivity
  simp only [truncateCost,Slot,Fintype.card_prod,Fintype.card_bool]
  gcongr


end
end Linnik2.Sieve.Shell

end

/- WheelFactors -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

variable {B j d p n : ℕ}

/-- The next power of a prime after the powers dividing B. -/
def nextPower (B p : ℕ) := p^(B.factorization p+1)

lemma factor_exit (hB : B ≠ 0) (hj : j ≠ 0) (hd : d ∣ B*j) (h : ¬d ∣ B) :
    ∃ p ∈ j.primeFactors, nextPower B p ∣ d := by
  have hn := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (mul_ne_zero hB hj))).ne'
  rw [←Nat.factorization_le_iff_dvd hn hB,Finsupp.le_def] at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  have g := Finsupp.le_def.mp ((Nat.factorization_le_iff_dvd hn (mul_ne_zero hB hj)).mpr hd) p
  rw [Nat.factorization_mul hB hj,Finsupp.add_apply] at g
  have ep : p ∈ j.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
  exact ⟨p,ep,(Nat.pow_dvd_pow p hp).trans (Nat.ordProj_dvd _ _)⟩

lemma next_gt (n : ℕ) (hp : p.Prime) : n < nextPower n.factorial p := by
  by_contra! h
  exact Nat.pow_succ_factorization_not_dvd (Nat.factorial_pos _).ne' hp
    (Nat.dvd_factorial (pow_pos hp.pos _) h)

lemma totient_next (B : ℕ) (hp : p.Prime) :
    nextPower B p ≤ 2*(nextPower B p).totient := by
  unfold nextPower
  rw [Nat.totient_prime_pow_succ hp,pow_succ,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by have := hp.two_le;omega)


end
end Linnik2.Wheel

end

/- WheelOrder -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

variable {q B j n : ℕ}

lemma mersenne_iff (q k : ℕ) :
    q ∣ 2^k-1 ↔ orderOf (2 : ZMod q) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one,←Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)),
    ←ZMod.natCast_eq_natCast_iff]
  simp [eq_comm]

lemma progress (hq : q.Prime) (ho : 2 < q) (hB : 0 < B) (hj : 0 < j)
    (h : ¬q ∣ 2^B-1) (g : q ∣ 2^(B*j)-1) :
    ∃ p ∈ j.primeFactors, q % nextPower B p = 1 % nextPower B p := by
  let : Fact q.Prime := ⟨hq⟩
  have e : (2 : ZMod q) ≠ 0 := by
    have a : ¬q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) ho
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp a
  obtain ⟨p,hp,hpd⟩ := factor_exit hB.ne' hj.ne' ((mersenne_iff q _).mp g)
    (mt (mersenne_iff q _).mpr h)
  exact ⟨p,hp,((Nat.modEq_iff_dvd' hq.one_le).mpr
    (hpd.trans (ZMod.orderOf_dvd_card_sub_one e))).symm⟩

lemma few_primes (hj : 0 < j) : j.primeFactors.card ≤ Nat.log 2 j := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [←prod_const]
  exact le_trans (prod_le_prod₀ (fun _ _ => Nat.zero_le 2) fun _ h =>
    (Nat.prime_of_mem_primeFactors h).two_le) (Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd _))


end
end Linnik2.Wheel

end

/- WheelBT -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {d n : ℕ} {S : Finset ℕ}

def Congruent (d : ℕ) (S : Finset ℕ) := ∀ p ∈ S, p.Prime ∧ p % d = 1 % d

lemma beyond (h : Congruent d S) (p : ℕ) (hp : p ∈ S) : d < p := by
  obtain ⟨a,b⟩ := h p hp
  have e : d ∣ p - 1 := (Nat.modEq_iff_dvd' a.one_le).mp (Nat.ModEq.symm b)
  have w := Nat.le_of_dvd (by have := a.two_le; omega : 0 < p-1) e
  have := a.two_le
  omega

lemma bt (hd : 0 < d) (h : Congruent d S) (k : ℕ) (hu : ∀ p ∈ S, p ≤ d*2^(k+1)) :
    (S.card : ℝ) ≤ 2 * (d*2^(k+1):ℝ) /
      (d.totient * ((k+1 : ℝ)*log 2)) := by
  have b : d < d*2^(k+1) := lt_mul_of_one_lt_right hd (one_lt_pow₀ (by decide) (by omega))
  have u := Conjectures.Goldbach.MontgomeryVaughan1973BrunTitchmarshExplicit
    (d*2^(k+1)) d 1 hd b (Nat.coprime_one_left _)
  have sub : S ⊆ (Icc 2 (d*2^(k+1))).filter (fun p => p.Prime ∧ p % d=1 % d) :=
    fun p hp => mem_filter.mpr ⟨mem_Icc.mpr ⟨(h p hp).1.two_le,hu p hp⟩,h p hp⟩
  apply (Nat.cast_le.mpr (card_le_card sub)).trans
  have e : (0:ℝ)<d := by exact_mod_cast hd
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ e.ne',
    log_pow,Nat.cast_add,Nat.cast_one] at u
  convert u using 1
  congr 3


end
end Linnik2.Wheel

end

/- WheelSlice -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {d n : ℕ} {S : Finset ℕ}

lemma bt_slice (hnd : 0 < n) (hd : n < d) (hf : d ≤ 2*d.totient)
    (h : Congruent d S) (k : ℕ) (hu : ∀ p ∈ S, p ≤ d*2^(k+1))
    (hl : ∀ p ∈ S, d*2^k < p) : (∑ p ∈ S,(p:ℝ)⁻¹) ≤
      (16/(n : ℝ)) * ((k:ℝ)+1)⁻¹ := by
  have a := hnd.trans hd
  have e : 0 < (d:ℝ) := by exact_mod_cast a
  have u : 0 < (n:ℝ) := by exact_mod_cast hnd
  have t : (n:ℝ) < 2*d.totient := by exact_mod_cast hd.trans_le hf
  have v : 0 < (d.totient:ℝ) := by linarith
  have l : (0.5:ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have j : 0 < log 2 := by linarith
  have b := bt a h k hu
  simp only [inv_eq_one_div]
  apply (sum_le_sum (s:=S) fun p hp => one_div_le_one_div_of_le
    (show 0 < (d:ℝ)*2^k by positivity)
    (show (d:ℝ)*2^k ≤ p by exact_mod_cast (hl p hp).le)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ) ≤ 1/(d*2^k))).trans
  calc
    _ = (4/(d.totient*log 2)) * (1/((k:ℝ)+1)) := by
      rw [pow_succ]
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) u]
      linarith [mul_le_mul_of_nonneg_left l.le v.le]


end
end Linnik2.Wheel

end

/- WheelHarmonic -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {d n : ℕ} {S : Finset ℕ}

lemma progression (hn : 0 < n) (hd : n < d) (hf : d ≤ 2*d.totient)
    (h : Congruent d S) (k : ℕ) (hu : ∀ p ∈ S, p ≤ d*2^k) :
    (∑ p ∈ S,(p:ℝ)⁻¹) ≤ (16/(n : ℝ)) * harmonic k := by
  induction k generalizing S with
  | zero =>
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr
      fun p hp => (beyond h p hp).not_ge (by simpa using hu p hp)
    simp [e]
  | succ k ih =>
    rw [←sum_filter_add_sum_filter_not S (fun p => p ≤ d*2^k)]
    have l := ih (S:=S.filter fun p => p ≤ d*2^k)
      (fun p hp => h p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    have u := bt_slice hn hd hf (S:=S.filter fun p => ¬ p ≤ d*2^k)
      (fun p hp => h p (mem_filter.mp hp).1) k (fun p hp => hu p (mem_filter.mp hp).1)
      (fun _ hp => lt_of_not_ge (mem_filter.mp hp).2)
    simpa [harmonic_succ,mul_add] using add_le_add l u

theorem progression_log (hn : 0 < n) (hd : n < d) (hf : d ≤ 2*d.totient)
    (h : Congruent d S) (k : ℕ) (hu : ∀ p ∈ S, p ≤ d*2^k) :
    (∑ p ∈ S,(p:ℝ)⁻¹) ≤ (16/(n : ℝ)) * (1 + log k) :=
  (progression hn hd hf h k hu).trans (mul_le_mul_of_nonneg_left
    (harmonic_le_one_add_log k) (by positivity))


end
end Linnik2.Wheel

end

/- WheelEarly -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}

def Outside (B : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, q.Prime ∧ 2 < q ∧ ¬q ∣ 2^B-1

lemma early (hn : 0 < n) (hj : 0 < j) (h : Outside n.factorial S)
    (g : ∀ q ∈ S, q ∣ 2^(n.factorial*j)-1) (hk : ∀ q ∈ S, q ≤ 2^k) :
    (∑ q ∈ S, (q:ℝ)⁻¹) ≤ (Nat.log 2 j:ℝ) * ((16/n) * (1 + log k)) := by
  let vote (p q : ℕ) := q % nextPower n.factorial p = 1 % nextPower n.factorial p
  have w (q : ℕ) (hq : q ∈ S) :
      (q:ℝ)⁻¹ ≤ ∑ p ∈ j.primeFactors, if vote p q then (q:ℝ)⁻¹ else 0 := by
    obtain ⟨p,hp,e⟩ := progress (h q hq).1 (h q hq).2.1 (Nat.factorial_pos _) hj
      (h q hq).2.2 (g q hq)
    apply le_trans _ (single_le_sum (f:=fun i => if vote i q then (q:ℝ)⁻¹ else 0)
      (fun _ _ => by split <;> positivity) hp)
    exact (ite_eq_left (show vote p q from e)).symm.le
  apply (sum_le_sum w).trans
  rw [sum_comm]
  have hk1 : 0 ≤ 1 + log k := by
    rcases k with _|k
    · simp
    exact add_nonneg zero_le_one (log_nonneg (by simp))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (few_primes hj)) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p hp => ?_
  rw [←sum_filter]
  have a := Nat.prime_of_mem_primeFactors hp
  have b := next_gt n a
  exact progression_log hn b (totient_next _ a)
    (fun q hq => ⟨(h q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩) k
    (fun q hq => (hk q (mem_filter.mp hq).1).trans (Nat.le_mul_of_pos_left _ (hn.trans b)))


end
end Linnik2.Wheel

end

/- WheelLarge -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}

lemma large_inv {M : ℕ} (hn : 0 < n) (hM : 0 < M)
    (hc : S.card ≤ M) (hu : ∀ p ∈ S, n*M ≤ p) :
    (∑ p ∈ S, (p:ℝ)⁻¹) ≤ (n:ℝ)⁻¹ := by
  have b : (0:ℝ) < n*M := by positivity
  apply (sum_le_sum (s:=S) fun p hp => inv_anti₀ b
    (show (n:ℝ)*M ≤ p by exact_mod_cast hu p hp)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (inv_nonneg.mpr b.le)).trans
  have m : 0 < (M:ℝ) := by positivity
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ m.ne',one_mul]

lemma prime_count {m M : ℕ} (hm : m ≠ 0) (hM : m ≤ 2^M) (s : S ⊆ m.primeFactors) :
    S.card ≤ M := by
  by_contra! h
  have e := lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) h)
    (show 2^S.card ≤ m from by
      rw [←prod_const]
      apply le_trans _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
        ((prod_dvd_prod_of_subset _ _ id s).trans (Nat.prod_primeFactors_dvd m)))
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ hp =>
        (Nat.prime_of_mem_primeFactors (s hp)).two_le)
  exact e.not_ge hM


end
end Linnik2.Wheel

end

/- WheelExit -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}

def shortBound (n T : ℕ) :=
  (Nat.log 2 T:ℝ) * ((16/n) * (1 + log (↑(n+n^2+T):ℝ))) + (n:ℝ)⁻¹

lemma early_scale {T : ℕ} (hj : j ≤ T) :
    n*(n.factorial*j) ≤ 2^(n+n^2+T) := by
  rw [pow_add,pow_add,←mul_assoc]
  have y : n.factorial ≤ 2^(n^2) := by
    rw [sq,pow_mul]
    exact n.factorial_le_pow.trans (Nat.pow_le_pow_left n.lt_two_pow_self.le n)
  exact Nat.mul_le_mul (Nat.mul_le_mul n.lt_two_pow_self.le y)
    (hj.trans T.lt_two_pow_self.le)

theorem short {T : ℕ} (hn : 0 < n) (hj : 0 < j) (ht : j ≤ T)
    (h : Outside n.factorial S) (g : ∀ q ∈ S, q ∣ 2^(n.factorial*j)-1) :
    (∑ q ∈ S, (q:ℝ)⁻¹) ≤ shortBound n T := by
  let M := n.factorial * j
  have hp : 0 < M := Nat.mul_pos (Nat.factorial_pos n) hj
  have hm : 2^M-1 ≠ 0 := (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hp.ne')).ne'
  have hs : S ⊆ (2^M-1).primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨(h q hq).1,g q hq,hm⟩
  rw [←sum_filter_add_sum_filter_not S (fun q => q ≤ n*M)]
  apply add_le_add _ (large_inv hn hp (prime_count hm (Nat.sub_le _ _)
    ((filter_subset _ S).trans hs)) fun q hq => (lt_of_not_ge (mem_filter.mp hq).2).le)
  apply (early hn hj (fun q hq => h q (mem_filter.mp hq).1)
    (fun q hq => g q (mem_filter.mp hq).1)
    (fun q hq => (mem_filter.mp hq).2.trans (early_scale ht))).trans
  have w : 0 ≤ log (↑(n+n^2+T):ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n+n^2+T))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.log_mono_right ht)) (by positivity)


end
end Linnik2.Wheel

end

/- WheelReciprocal -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}

def Recip (C : ℝ) :=
  ∀ {S : Finset ℕ} {M : ℕ}, 2 ≤ M → S.card ≤ M → (∀ p ∈ S, p.Prime) →
    (∑ p ∈ S, (p:ℝ)⁻¹) ≤ log (log M) + C

lemma recip : ∃ C : ℝ, Recip C := by
  obtain ⟨C,hC⟩ := Sieve.Shell.reciprocal_range
  refine ⟨C+1,?_⟩
  intro S M hM hs hp
  have hw : (2:ℝ) ≤ M := by exact_mod_cast hM
  have t : (0:ℝ) < M := by linarith
  have sub : S.filter (fun p => p ≤ M) ⊆ Sieve.Shell.primes (M:ℝ) := by
    intro p h
    obtain ⟨a,b⟩ := mem_filter.mp h
    exact Sieve.Shell.in_primes.mpr ⟨hp p a,by exact_mod_cast b⟩
  rw [←sum_filter_add_sum_filter_not S (fun p => p ≤ M),←add_assoc]
  apply add_le_add ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (hC M hw))
  have e : 0 < M := by omega
  simpa using large_inv (n:=1) (by decide) e ((card_filter_le _ _).trans hs)
    (S:=S.filter (fun p => ¬p ≤ M))
    (fun _ h => by rw [one_mul];exact (lt_of_not_ge (mem_filter.mp h).2).le)

lemma grow {M : ℕ} {C : ℝ} (h : Recip C) (hM : 2 ≤ M) (hs : S.card ≤ M)
    (hp : ∀ p ∈ S, p.Prime) (D : ℕ) :
    exp ((D:ℝ)*∑ p ∈ S, (p:ℝ)⁻¹) ≤ (log M * exp C)^D := by
  have l : 0 < log M := log_pos (by exact_mod_cast (by omega : 1 < M))
  apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h hM hs hp) (Nat.cast_nonneg D))).trans
  rw [exp_nat_mul,exp_add,exp_log l]


end
end Linnik2.Wheel

end

/- WheelThreshold -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}

def threshold (n D : ℕ) := (n^2)^(2*D)

lemma factorial_log (n : ℕ) : log n.factorial ≤ (n:ℝ)^2 := by
  have e : n.factorial ≤ 2^(n^2) := by
    rw [sq,pow_mul]
    exact n.factorial_le_pow.trans (Nat.pow_le_pow_left n.lt_two_pow_self.le n)
  have l := log_le_log (by exact_mod_cast n.factorial_pos : 0 < (n.factorial:ℝ))
    (Nat.cast_le.mpr e)
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,Nat.cast_pow] at l
  exact l.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))

lemma take_root (hd : 0 < D) (h : threshold n D ≤ k) :
    (n:ℝ)^2 ≤ (k:ℝ)^((2*(D:ℝ))⁻¹) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 2*D ≠ 0 by positivity)).mp
  rw [←rpow_mul_natCast (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat,inv_mul_cancel₀
    (show 2*(D:ℝ) ≠ 0 by positivity),rpow_one]
  unfold threshold at h
  exact_mod_cast h

lemma modest_log (hd : 0 < D) (hp : 0 < k) (h : threshold n D ≤ k) :
    log ((n.factorial:ℝ)*k^2) ≤ (1+4*(D:ℝ)) * (k:ℝ)^((2*(D:ℝ))⁻¹) := by
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
  have l := log_le_rpow_div (Nat.cast_nonneg (α:=ℝ) k)
    (show (0:ℝ)<(2*(D:ℝ))⁻¹ by positivity)
  rw [div_inv_eq_mul] at l
  linarith only [(factorial_log n).trans (take_root hd h),l]


end
end Linnik2.Wheel

end

/- WheelLog -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

lemma log_thresh (n D : ℕ) :
    log (threshold n D) = (4*(D:ℝ))*log n := by
  simp only [threshold,Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma thresh_le (hn : 2 ≤ n) (hd : 0 < D) : 4 ≤ threshold n D ∧ n^2 ≤ threshold n D := by
  have h := Nat.le_self_pow (show 2*D ≠ 0 by positivity) (n^2)
  exact ⟨le_trans (by nlinarith only [hn] : 4 ≤ n^2) h,h⟩

lemma log_base (ht : 4 ≤ T) : 1 ≤ log T ∧ (Nat.log 2 T : ℝ) ≤ 2 * log T := by
  have a := Nat.pow_log_le_self 2 (by omega : T ≠ 0)
  have b := log_le_log (show (0:ℝ) < 2^Nat.log 2 T by positivity)
    (show (2:ℝ)^Nat.log 2 T ≤ T by exact_mod_cast a)
  rw [log_pow] at b
  constructor
  · have hx := log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ T by exact_mod_cast ht)
    rw [log_pow,Nat.cast_ofNat] at hx
    linarith only [hx,log_two_gt_d9]
  linarith only [b,mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] :
    (0.5:ℝ) ≤ log 2) (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 T))]

lemma sum_log (hn : 2 ≤ n) (ht : 4 ≤ T) (hm : n^2 ≤ T) :
    1 + log (↑(n+n^2+T) : ℝ) ≤ 3*log T := by
  have a : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have b : n+n^2+T ≤ T^2 := by nlinarith
  have e := log_le_log (Nat.cast_pos.mpr (by omega : 0 < n+n^2+T))
    (show (↑(n+n^2+T):ℝ) ≤ (T:ℝ)^2 by exact_mod_cast b)
  rw [log_pow,Nat.cast_ofNat] at e
  linarith only [e,(log_base ht).1]


end
end Linnik2.Wheel

end

/- WheelSmall -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

lemma bound_short (hn : 2 ≤ n) (ht : 4 ≤ T) (hm : n^2 ≤ T) :
    shortBound n T ≤ 97 * (log T)^2 / n := by
  obtain ⟨e,l⟩ := log_base ht
  have g := sum_log hn ht hm
  have h : 0 ≤ log (↑(n+n^2+T):ℝ) :=
    log_nonneg (by exact_mod_cast (by omega : 1 ≤ n+n^2+T))
  unfold shortBound
  have y : (0:ℝ) ≤ log T := by linarith only [e]
  apply (add_le_add (mul_le_mul l (mul_le_mul_of_nonneg_left g (by positivity))
    (by positivity) (by positivity)) le_rfl).trans
  have p := Nat.cast_pos (α:=ℝ) |>.mpr (by omega : 0 < n)
  field_simp
  nlinarith only [e]

lemma exp_tiny {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : exp x - 1 ≤ exp 1 * x := by
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [←exp_add,neg_add_cancel,exp_zero] at b
  linarith only [b,mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) hx]


end
end Linnik2.Wheel

end

/- WheelCluster -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}

def repeated (B k q : ℕ) := ∃ j ∈ Icc 1 k, q ∣ 2^(B*j)-1

lemma count_repeat (hB : 0 < B) (hk : 0 < k)
    (h : ∀ p ∈ S, p.Prime ∧ repeated B k p) : S.card ≤ B*k^2 := by
  let m := ∏ j ∈ Icc 1 k, (2^(B*j)-1 : ℕ)
  have hp (j : ℕ) (hj : j ∈ Icc 1 k) : 0 < 2^(B*j)-1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by decide)
      (Nat.mul_pos hB (mem_Icc.mp hj).1).ne')
  have hm : m ≠ 0 := (prod_pos hp).ne'
  have hu : m ≤ 2^(B*k^2) := by
    have g : m ≤ ∏ _j ∈ Icc 1 k, 2^(B*k) := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      fun j hj => (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (mem_Icc.mp hj).2))
    rwa [prod_const,Nat.card_Icc,show k+1-1=k by omega,←pow_mul,mul_assoc B k k,←sq] at g
  refine prime_count hm hu ?_
  intro p hpp
  obtain ⟨w,j,hj,d⟩ := h p hpp
  exact Nat.mem_primeFactors.mpr ⟨w,d.trans (dvd_prod_of_mem (fun j => (2^(B*j)-1 : ℕ)) hj),hm⟩

def coefficient (C : ℝ) (D : ℕ) := ((1+4*(D:ℝ))*exp C)^D

theorem long (h : Recip C) (hd : 0 < D) (hp : 2 ≤ k) (ht : threshold n D ≤ k)
    (hs : ∀ q ∈ S, q.Prime ∧ repeated n.factorial k q) :
    exp ((D:ℝ)*∑ p ∈ S, (p:ℝ)⁻¹) ≤ coefficient C D * (k:ℝ)^((1:ℝ)/2) := by
  have hk : 0 < k := by omega
  have ha : 2 ≤ n.factorial*k^2 := hp.trans ((Nat.le_self_pow (by decide) k).trans
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)))
  have hl := grow h ha (count_repeat n.factorial_pos hk hs) (fun p w => (hs p w).1) D
  have hn := log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ n.factorial*k^2) : (1:ℝ) ≤ _)
  apply hl.trans
  rw [Nat.cast_mul,Nat.cast_pow] at hn ⊢
  apply (pow_le_pow_left₀ (mul_nonneg hn (exp_pos _).le)
    (mul_le_mul_of_nonneg_right (modest_log hd hk ht) (exp_pos C).le) D).trans
  rw [mul_right_comm,mul_pow,←rpow_mul_natCast (Nat.cast_nonneg _),
    show (2*(D:ℝ))⁻¹*D = 1/2 by have : (0:ℝ)<D := by positivity
                                field_simp]
  exact le_rfl


end
end Linnik2.Wheel

end

/- WheelEuler -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}

def charge (D : ℕ) (A : Finset ℕ) :=
  ∏ q ∈ A, (exp ((D:ℝ)*(q:ℝ)⁻¹)-1)

lemma charge_nn (D : ℕ) (A : Finset ℕ) : 0 ≤ charge D A :=
  prod_nonneg fun _ _ => sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))

def subs (S : Finset ℕ) := S.powerset.erase ∅

lemma mem_subs {A : Finset ℕ} : A ∈ subs S ↔ A ≠ ∅ ∧ A ⊆ S := by
  simp only [subs,mem_erase,mem_powerset]

lemma euler (D : ℕ) (S : Finset ℕ) :
    (∑ A ∈ S.powerset, charge D A) = exp ((D:ℝ)*∑ p ∈ S, (p:ℝ)⁻¹) := by
  simp only [charge,←prod_one_add,add_sub_cancel,mul_sum,exp_sum]

lemma euler_sub (D : ℕ) (S : Finset ℕ) :
    (∑ A ∈ subs S, charge D A) = exp ((D:ℝ)*∑ p ∈ S, (p:ℝ)⁻¹)-1 := by
  rw [←euler,←add_sum_erase _ (charge D) (show ∅ ∈ S.powerset by simp)]
  simp [charge,subs]

lemma restricted {P : ℕ → Prop} [DecidablePred P] :
    (subs S).filter (fun A => ∀ q ∈ A, P q) = subs (S.filter P) := by
  ext A
  simp only [mem_filter,mem_subs,subset_iff]
  grind


end
end Linnik2.Wheel

end

/- WheelRates -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

def levy (P : ℕ → Prop) (w : ℝ) (A : Finset ℕ) :=
  if ∀ q ∈ A, P q then w else 0

lemma levy_nn (P : ℕ → Prop) {w : ℝ} (hw : 0 ≤ w) (A : Finset ℕ) :
    0 ≤ levy P w A := by unfold levy;split <;> first | exact hw | exact le_rfl

lemma levy_cost (S : Finset ℕ) (P : ℕ → Prop) (w : ℝ) (D : ℕ) :
    (∑ A ∈ subs S, charge D A * levy P w A) =
    (exp ((D:ℝ)*∑ p ∈ S.filter P, (p:ℝ)⁻¹)-1) * w := by
  simp only [levy,mul_ite,mul_zero,←sum_filter,←sum_mul,restricted,euler_sub]

def near (B T : ℕ) (A : Finset ℕ) :=
  ∑ j ∈ Icc 1 T, levy (fun q => q ∣ 2^(B*j)-1) (j:ℝ)⁻¹ A

def distant (B T M : ℕ) (A : Finset ℕ) :=
  ∑ k ∈ Icc T (2*M), levy (repeated B k) (4/(k:ℝ)^2) A

lemma near_nn (B T : ℕ) (A : Finset ℕ) : 0 ≤ near B T A :=
  sum_nonneg fun _ _ => levy_nn _ (by positivity) _

lemma distant_nn (B T M : ℕ) (A : Finset ℕ) : 0 ≤ distant B T M A :=
  sum_nonneg fun _ _ => levy_nn _ (by positivity) _


end
end Linnik2.Wheel

end

/- WheelPay -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

lemma near_pay (hj : 0 < j) (h : j ≤ T) (g : ∀ q ∈ A, q ∣ 2^(B*j)-1) :
    1 ≤ j * near B T A := by
  have b := single_le_sum (s:=Icc 1 T)
    (f:=fun i => levy (fun q => q ∣ 2^(B*i)-1) (i:ℝ)⁻¹ A)
    (fun _ _ => levy_nn _ (by positivity) _) (mem_Icc.mpr ⟨hj,h⟩)
  rw [levy,ite_eq_left g] at b
  exact (mul_inv_cancel₀ (by positivity : (j:ℝ)≠0)).symm.le.trans
    (mul_le_mul_of_nonneg_left b (by positivity))

lemma far_pay (hj : 0 < j) (hm : j ≤ M) (h : T ≤ j)
    (g : ∀ q ∈ A, q ∣ 2^(B*j)-1) :
    1 ≤ j * distant B T M A := by
  have r : Ico j (2*j) ⊆ Icc T (2*M) := fun k hk => by
    rw [mem_Ico] at hk;rw [mem_Icc];omega
  have a (k : ℕ) (hk : k ∈ Ico j (2*j)) :
      1/(j:ℝ)^2 ≤ levy (repeated B k) (4/(k:ℝ)^2) A := by
    obtain ⟨y,z⟩ := mem_Ico.mp hk
    rw [levy,ite_eq_left (fun q hq => ⟨j,mem_Icc.mpr ⟨hj,y⟩,g q hq⟩)]
    have kp : (0:ℝ)<k := Nat.cast_pos.mpr (hj.trans_le y)
    have kb : (k:ℝ) ≤ 2*j := by exact_mod_cast z.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ kp.le kb 2]
  have u := (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg r
    (fun _ _ _ => levy_nn _ (by positivity) _))
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*j-j=j by omega] at u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg j))
  have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  field_simp
  exact le_rfl


end
end Linnik2.Wheel

end

/- PowerSpacing -/
section
namespace Linnik2.Power
open Finset
noncomputable section

lemma step {L : ℕ} {A : Finset ℕ} {z : ℝ} (nn : 0 ≤ z) (v : ∀ i ∈ A, i ≤ L)
    (w : ∀ i ∈ A, ∀ j ∈ A, i < j → 1 ≤ ((j:ℝ)-i)*z) :
    (A.card:ℝ) ≤ 1 + L*z := by
  have aux (i : ℕ) : ∀ B : Finset ℕ, B ⊆ A → i ∈ B → (∀ j ∈ B, i ≤ j) →
      (B.card:ℝ) ≤ 1 + (L-(i:ℝ))*z := by
    intro B
    induction B using Finset.strongInductionOn generalizing i with
    | _ B ih =>
      intro sub hi lo
      by_cases b : (B.erase i).Nonempty
      · let j := (B.erase i).min' b
        have t : j ∈ B.erase i := min'_mem _ _
        have r := ih (B.erase i) (erase_ssubset hi) j (Subset.trans (erase_subset _ _) sub)
          t (fun _ h => min'_le _ _ h)
        have l := (mem_erase.mp t).2
        have u := w i (sub hi) j (sub l) (lt_of_le_of_ne (lo _ l) (mem_erase.mp t).1.symm)
        rw [← card_erase_add_one hi,Nat.cast_add,Nat.cast_one]
        linarith only [r,u]
      rw [← card_erase_add_one hi,not_nonempty_iff_eq_empty.mp b,card_empty]
      have h : (i:ℝ) ≤ L := Nat.cast_le.mpr (v _ (sub hi))
      simpa using mul_nonneg (sub_nonneg.mpr h) nn
  by_cases a : A.Nonempty
  · have r := aux (A.min' a) _ (Subset.refl A) (min'_mem _ _) fun _ h => min'_le _ _ h
    exact r.trans (by gcongr; exact sub_le_self _ (Nat.cast_nonneg _))
  rw [not_nonempty_iff_eq_empty.mp a,card_empty,Nat.cast_zero]
  positivity


end
end Linnik2.Power

end

/- WheelLine -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

structure Line (B M : ℕ) (S : Finset ℕ) (f : ℕ → Finset ℕ) : Prop where
  sub : ∀ i ∈ range M, f i ⊆ S
  gap : ∀ i ∈ range M, ∀ j ∈ range M, i < j → ∀ q ∈ f i, q ∈ f j → q ∣ 2^(B*(j-i))-1

def occurrences (M : ℕ) (f : ℕ → Finset ℕ) (A : Finset ℕ) :=
  (range M).filter fun i => A ⊆ f i

variable {f : ℕ → Finset ℕ}

lemma Line.spacing (h : Line B M S f) (T : ℕ) (A : Finset ℕ) :
    ((occurrences M f A).card:ℝ) ≤ 1 + M*(near B T A + distant B T M A) := by
  apply Power.step (add_nonneg (near_nn ..) (distant_nn ..))
    (fun _ hi => (mem_range.mp (mem_filter.mp hi).1).le)
  intro i hi j hj e
  obtain ⟨u,v⟩ := mem_filter.mp hi
  obtain ⟨x,y⟩ := mem_filter.mp hj
  have g (q : ℕ) (hq : q ∈ A) := h.gap i u j x e q (v hq) (y hq)
  rw [←Nat.cast_sub e.le]
  rcases le_total (j-i) T with a|a
  · exact (near_pay (Nat.sub_pos_of_lt e) a g).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (distant_nn ..)) (Nat.cast_nonneg _))
  exact (far_pay (Nat.sub_pos_of_lt e) ((Nat.sub_le _ _).trans (mem_range.mp x).le) a g).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (near_nn ..)) (Nat.cast_nonneg _))


end
end Linnik2.Wheel

end

/- WheelSwap -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

def energy (D : ℕ) (S : Finset ℕ) := exp ((D:ℝ)*∑ p ∈ S, (p:ℝ)⁻¹) - 1

lemma energy_nn (D : ℕ) (S : Finset ℕ) : 0 ≤ energy D S :=
  sub_nonneg.mpr (one_le_exp_iff.mpr
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun _ _ => by positivity))))

lemma expand {U : Finset ℕ} (g : U ⊆ S) (D : ℕ) :
    energy D U = ∑ A ∈ subs S, if A ⊆ U then charge D A else 0 := by
  have e : (subs S).filter (fun A => A ⊆ U) = subs U := by
    ext A
    rw [mem_filter,mem_subs,mem_subs]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans g⟩,h.2⟩⟩
  rw [←sum_filter,e,euler_sub]
  rfl

variable {f : ℕ → Finset ℕ}

lemma Line.swap (h : Line B M S f) (D : ℕ) :
    (∑ i ∈ range M, energy D (f i)) =
      ∑ A ∈ subs S, charge D A * (occurrences M f A).card := by
  rw [sum_congr rfl (fun i hi => expand (h.sub i hi) D),sum_comm]
  apply sum_congr rfl
  intro A _
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

lemma Line.density (h : Line B M S f) (D T : ℕ) :
    (∑ i ∈ range M, energy D (f i)) ≤
      energy D S + M*((∑ A ∈ subs S, charge D A * near B T A) +
        ∑ A ∈ subs S, charge D A * distant B T M A) := by
  rw [h.swap,energy,←euler_sub,←sum_add_distrib,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  apply (mul_le_mul_of_nonneg_left (h.spacing T A) (charge_nn D A)).trans
  exact le_of_eq (by ring)


end
end Linnik2.Wheel

end

/- WheelNear -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

def tax (D n T : ℕ) :=
  (exp ((D:ℝ)*shortBound n T)-1) * harmonic T

lemma near_cost (hn : 0 < n) (h : Outside n.factorial S) (D T : ℕ) :
    (∑ A ∈ subs S, charge D A * near n.factorial T A) ≤ tax D n T := by
  simp only [near,mul_sum]
  rw [sum_comm,tax,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [levy_cost,Rat.cast_inv,Rat.cast_natCast]
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  refine mul_le_mul_of_nonneg_right (sub_le_sub ?_ le_rfl) (by positivity)
  have l (P : ℕ → Prop) (e : ∀ q, P q → q ∣ 2^(n.factorial*i)-1) :=
    short (S:=S.filter P) hn a b (fun p hp => h p (mem_filter.mp hp).1)
      (fun p hp => e p (mem_filter.mp hp).2)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (l (fun q => q ∣ 2^(n.factorial*i)-1) fun _ => id) (Nat.cast_nonneg _))


end
end Linnik2.Wheel

end

/- WheelDistant -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

def major (C : ℝ) (D k : ℕ) := 4 * coefficient C D * (k:ℝ)^(-(3:ℝ)/2)

lemma major_nn (C : ℝ) (D k : ℕ) : 0 ≤ major C D k := by
  unfold major coefficient; positivity

lemma distant_cost (u : Recip C) (h : Outside n.factorial S)
    (hd : 0 < D) (ht : threshold n D ≤ T) (hp : 2 ≤ T) (M : ℕ) :
    (∑ A ∈ subs S, charge D A * distant n.factorial T M A) ≤
    ∑ k ∈ Icc T (2*M), major C D k := by
  simp only [distant,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [levy_cost]
  have lk := (mem_Icc.mp hk).1
  have a := long u hd (hp.trans lk) (ht.trans lk)
    (S:=S.filter (repeated n.factorial k))
    (fun p hw => ⟨(h p (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩)
  apply (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans a)
    (by positivity : 0 ≤ 4/(k:ℝ)^2)).trans
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [major,show -(3:ℝ)/2 = 1/2-↑(2:ℕ) by norm_num,Real.rpow_sub kp,Real.rpow_natCast]
  exact le_of_eq (by ring)


end
end Linnik2.Wheel

end

/- WheelBound -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}

def boundary (C : ℝ) (D n M : ℕ) :=
  tax D n (threshold n D) + ∑ k ∈ Icc (threshold n D) (2*M), major C D k

theorem Line.bound (u : Recip C) (hn : 0 < n) (hd : 0 < D) (ht : 2 ≤ threshold n D)
    {f : ℕ → Finset ℕ} (h : Line n.factorial M S f) (g : Outside n.factorial S) :
    (∑ i ∈ range M, energy D (f i)) ≤ energy D S + M * boundary C D n M :=
  (h.density D (threshold n D)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (near_cost hn g _ _)
      (distant_cost u g hd le_rfl ht M)) (Nat.cast_nonneg M)))


end
end Linnik2.Wheel

end

/- WheelNearLimit -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology

lemma log_decay (D r : ℕ) (A : ℝ) :
    Tendsto (fun n : ℕ => A * log (threshold n D) ^ r / n) atTop (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have v := h.const_mul (A * (4*(D:ℝ))^r)
  simp only [Function.comp_def,one_mul,add_zero,mul_zero] at v
  refine v.congr fun i => ?_
  rw [log_thresh,mul_pow]
  ring

lemma harmonic_bound (T : ℕ) (h : 4 ≤ T) :
    0 ≤ (harmonic T:ℝ) ∧ (harmonic T:ℝ) ≤ 2*log T := by
  constructor
  · rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    exact sum_nonneg fun _ _ => by rw [Rat.cast_inv,Rat.cast_natCast]; positivity
  exact (harmonic_le_one_add_log _).trans (by linarith [(log_base h).1])

lemma tax_upper (hn : 2 ≤ n) (ht : 4 ≤ T) (hm : n^2 ≤ T)
    (hs : (97 * (D:ℝ)) * (log T)^2 / n ≤ 1) :
    tax D n T ≤ (194*(D:ℝ)*exp 1)*(log T)^3/n := by
  have h : (D:ℝ)*shortBound n T ≤ (97*(D:ℝ))*(log T)^2/n :=
    (mul_le_mul_of_nonneg_left (bound_short hn ht hm) (Nat.cast_nonneg _)).trans_eq (by ring)
  have a := (sub_le_sub (exp_le_exp.mpr h) (le_refl (1:ℝ))).trans (exp_tiny (by positivity) hs)
  have g := harmonic_bound T ht
  exact (mul_le_mul a g.2 g.1 (by positivity)).trans_eq (by ring)


end
end Linnik2.Wheel

end

/- WheelUniform -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology

lemma threshold_inf (hd : 0 < D) :
    Tendsto (fun n => threshold n D) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop k] with n hn ht
  exact ht.trans ((Nat.le_self_pow (by decide) n).trans (thresh_le hn hd).2)

lemma major_small (C : ℝ) (hd : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, ∑ k ∈ Icc (threshold n D) (2*M), major C D k ≤ ε := by
  have v : Summable (major C D) := (Real.summable_nat_rpow.mpr
    (show -(3:ℝ)/2 < -1 by norm_num)).mul_left (4*coefficient C D)
  have g := (v.hasSum.tendsto_sum_nat.comp (threshold_inf hd)).eventually
    (le_mem_nhds (sub_lt_self (∑' k, major C D k) he))
  filter_upwards [g] with n h
  intro M
  have e : Disjoint (range (threshold n D)) (Icc (threshold n D) (2*M)) :=
    disjoint_left.mpr fun k a b => (not_lt.mpr (mem_Icc.mp b).1) (mem_range.mp a)
  have u := Summable.sum_le_tsum
    (range (threshold n D) ∪ Icc (threshold n D) (2*M)) (fun k _ => major_nn C D k) v
  rw [sum_union e] at u
  change (∑' k, major C D k) - ε ≤ ∑ k ∈ range (threshold n D), major C D k at h
  linarith only [h,u]

theorem uniform (C : ℝ) (hd : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, boundary C D n M ≤ ε := by
  filter_upwards [eventually_ge_atTop (2:ℕ),major_small C hd (half_pos he),
    (log_decay D 2 (97*(D:ℝ))).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)),
    (log_decay D 3 (194*(D:ℝ)*exp 1)).eventually (ge_mem_nhds (half_pos he))] with n hn h a b
  intro M
  obtain ⟨hs,ht⟩ := thresh_le hn hd
  exact (add_le_add ((tax_upper hn hs ht a).trans b) (h M)).trans_eq (add_halves _)


end
end Linnik2.Wheel

end

/- WheelOne -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology

lemma one_upper (u : Recip C) (D : ℕ) (hm : 2 ≤ M) (h : Outside B S)
    (hc : S.card ≤ M^3) :
    energy D S ≤ (3*exp C)^D * (log M)^D := by
  have h3 := hm.trans (Nat.le_self_pow (by decide : (3:ℕ)≠0) M)
  apply (sub_le_self _ zero_le_one).trans
  have t := grow u h3 hc (fun p hp => (h p hp).1) D
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,mul_right_comm,mul_pow] at t
  exact t

lemma one_small (u : Recip C) (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ B : ℕ, ∀ S : Finset ℕ, Outside B S → S.card ≤ M^3 →
      energy D S ≤ M*ε := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 D one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have v := h.const_mul ((3*exp C)^D)
  simp only [Function.comp_def,one_mul,add_zero,mul_zero,←mul_div_assoc] at v
  filter_upwards [v.eventually (ge_mem_nhds he),eventually_ge_atTop (2:ℕ)] with M hx hm
  intro B S hw hc
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (by omega : 0 < M)
  exact (one_upper u D hm hw hc).trans ((div_le_iff₀ hp).mp hx |>.trans_eq (mul_comm _ _))


end
end Linnik2.Wheel

end

/- WheelResult -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology

/-- Uniform exponential control of the reciprocal-prime collision sum
for up to M³ primes along M consecutive exponent choices, on a factorial step. -/
theorem line_small (hd : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ S : Finset ℕ, Outside n.factorial S → S.card ≤ M^3 →
    ∀ f : ℕ → Finset ℕ, Line n.factorial M S f →
      (∑ i ∈ range M, energy D (f i)) ≤ M*ε := by
  obtain ⟨C,u⟩ := recip
  filter_upwards [uniform C hd (half_pos he),eventually_ge_atTop (2:ℕ)] with n hn hp
  filter_upwards [one_small u D (half_pos he)] with M hm
  intro S hs hc f h
  have ht : 2 ≤ threshold n D := le_trans (by decide : 2 ≤ 4) (thresh_le hp hd).1
  apply (h.bound u (by omega) hd ht hs).trans
  exact (add_le_add (hm _ S hs hc) (mul_le_mul_of_nonneg_left (hn M) (Nat.cast_nonneg M))).trans_eq
    (by ring)


end
end Linnik2.Wheel

end

/- WheelChoose -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

def choices (M m : ℕ) := (range M).powersetCard m

lemma count_choices (M m : ℕ) : (choices M m).card = M.choose m := by
  simp [choices]

def cost (m : ℕ) : ℝ := 2^m * (m.factorial:ℝ)

lemma cost_pos (m : ℕ) : 0 < cost m := by unfold cost; positivity

lemma choose_lower (h : 2*m ≤ M) : (M:ℝ)^m ≤ cost m * (choices M m).card := by
  have t := Nat.pow_sub_le_descFactorial M m
  rw [Nat.descFactorial_eq_factorial_mul_choose] at t
  have y := Nat.pow_le_pow_left (by omega : M ≤ 2*(M+1-m)) m
  rw [mul_pow] at y
  rw [count_choices,cost,mul_assoc]
  exact_mod_cast y.trans (Nat.mul_le_mul_left _ t)

lemma choose_upper (m M : ℕ) : ((choices M m).card : ℝ)*M ≤ (M:ℝ)^(m+1) := by
  rw [count_choices,pow_succ]
  exact_mod_cast Nat.mul_le_mul_right M (Nat.choose_le_pow M m)


end
end Linnik2.Wheel

end

/- WheelCover -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

def extend (f : Finset ℕ → Finset ℕ) (A : Finset ℕ) (i : ℕ) :=
  if i ∈ A then ∅ else f (insert i A)

theorem subset_lines (D M m : ℕ) (f : Finset ℕ → Finset ℕ) :
    (∑ A ∈ choices M (m+1), energy D (f A)) ≤
      ∑ U ∈ choices M m, ∑ i ∈ range M, energy D (extend f U i) := by
  let w (x : Finset ℕ × ℕ) := energy D (extend f x.1 x.2)
  let g (x : Finset ℕ × ℕ) := insert x.2 x.1
  have wn (x) : 0 ≤ w x := energy_nn _ _
  rw [←sum_product']
  apply le_trans _ (sum_fiberwise_le_sum_of_sum_fiber_nonneg
    (t:=choices M (m+1)) (s:=(choices M m).product (range M)) (g:=g) (f:=w)
    (fun _ _ => sum_nonneg (fun _ _ => wn _)))
  apply sum_le_sum
  intro A hA
  obtain ⟨h,c⟩ := mem_powersetCard.mp hA
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
  have mem : A.erase i ∈ choices M m :=
    mem_powersetCard.mpr ⟨(erase_subset _ _).trans h,by rw [card_erase_of_mem hi,c];omega⟩
  have e : g (A.erase i,i) = A := insert_erase hi
  apply le_trans _ (single_le_sum (fun _ _ => wn _)
    (mem_filter.mpr ⟨mem_product.mpr ⟨mem,h hi⟩,e⟩))
  simp [w,extend,insert_erase hi]


end
end Linnik2.Wheel

end

/- WheelMarked -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

def Lines (B M m : ℕ) (S : Finset ℕ) (f : Finset ℕ → Finset ℕ) :=
  ∀ U ∈ choices M m, Line B M S (extend f U)

theorem many_small (m : ℕ) (hd : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, Outside n.factorial S →
    S.card ≤ M^3 → ∀ f : Finset ℕ → Finset ℕ, Lines n.factorial M m S f →
      (∑ A ∈ choices M (m+1), energy D (f A)) ≤ (choices M (m+1)).card*ε := by
  have hp := cost_pos (m+1)
  have he' := div_pos he hp
  filter_upwards [line_small hd he'] with n hn
  filter_upwards [hn,eventually_ge_atTop (2*(m+1))] with M hM hm
  intro S hs hc f h
  apply (subset_lines D M m f).trans
  apply (sum_le_sum (s:=choices M m) fun U hu => hM _ hs hc _ (h U hu)).trans
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  apply (mul_le_mul_of_nonneg_right ((choose_upper m M).trans (choose_lower hm)) he'.le).trans
  apply le_of_eq
  field_simp


end
end Linnik2.Wheel

end

/- WheelCut -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

def cut (M : ℕ) (S : Finset ℕ) := S.filter fun q => q ≤ M^3

lemma cut_bound (h : Outside B S) (M : ℕ) : (cut M S).card ≤ M^3 := by
  have g : cut M S ⊆ Ioc 0 (M^3) := fun q hq =>
    mem_Ioc.mpr ⟨(h q (mem_filter.mp hq).1).1.pos,(mem_filter.mp hq).2⟩
  simpa using card_le_card g

lemma cut_out (h : Outside B S) (M : ℕ) : Outside B (cut M S) :=
  fun q hq => h q (mem_filter.mp hq).1

lemma extend_cut (M : ℕ) (f : Finset ℕ → Finset ℕ) (U : Finset ℕ) (i : ℕ) :
    extend (cut M ∘ f) U i = cut M (extend f U i) := by
  by_cases hi : i ∈ U <;> simp [extend,hi,cut]

lemma Lines.cut_down (h : Lines B M m S f) : Lines B M m (cut M S) (cut M ∘ f) := by
  intro U hU
  have e := h U hU
  rw [show extend (cut M ∘ f) U = cut M ∘ extend f U from funext (extend_cut _ _ _)]
  refine ⟨fun i hi p hp => ?_,fun i hi j hj u p a b => ?_⟩
  · exact mem_filter.mpr ⟨e.sub i hi (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  exact e.gap i hi j hj u p (mem_filter.mp a).1 (mem_filter.mp b).1


end
end Linnik2.Wheel

end

/- WheelBig -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

lemma cut_energy (hp : 0 < M) (hd : D ≤ M) (hs : S.card ≤ M^2) :
    energy D S ≤ exp 1 * (energy D (cut M S) + D/(M:ℝ)) := by
  have h := large_inv hp (pow_pos hp 2)
    (S:=S.filter fun q => ¬ q ≤ M^3) ((card_filter_le S (fun q => ¬q ≤ M^3)).trans hs)
    (fun q hq => by simpa only [pow_succ',pow_zero,mul_one] using (lt_of_not_ge (mem_filter.mp hq).2).le)
  have hp' : (0:ℝ)<M := by exact_mod_cast hp
  have u : (D:ℝ)/M ≤ 1 := (div_le_one hp').mpr (by exact_mod_cast hd)
  have t := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D : (0:ℝ)≤D)).trans_eq
    (div_eq_mul_inv (D:ℝ) M).symm
  unfold energy
  rw [←sum_filter_add_sum_filter_not S (fun q => q ≤ M^3),mul_add,exp_add]
  apply (sub_le_sub (mul_le_mul_of_nonneg_left (exp_le_exp.mpr t) (exp_pos _).le) le_rfl).trans
  have e := mul_le_mul_of_nonneg_right (exp_le_exp.mpr u) (energy_nn D (cut M S))
  unfold energy at e
  unfold cut at *
  linarith only [e,exp_tiny (by positivity) u]

def heavy (C : ℝ) (D M : ℕ) := exp C ^ D * (M:ℝ)^(2*D)

lemma heavy_nn (C : ℝ) (D M : ℕ) : 0 ≤ heavy C D M := by unfold heavy; positivity

lemma heavy_upper (u : Recip C) (D : ℕ) (hm : 0 < M) (h : Outside B S)
    (hc : S.card ≤ 2^(M^2)) :
    energy D S ≤ heavy C D M := by
  have g := grow u (Nat.one_lt_two_pow (by positivity : M^2≠0)) hc
    (fun p hp => (h p hp).1) D
  apply (sub_le_self _ zero_le_one).trans
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,Nat.cast_pow] at g
  apply g.trans
  rw [heavy,pow_mul,←mul_pow,mul_comm (exp C)]
  exact pow_le_pow_left₀ (by have := log_two_gt_d9; positivity)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (by linarith [log_two_lt_d9])) (exp_pos C).le) _


end
end Linnik2.Wheel

end

/- WheelRegular -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

structure Regular (B M m : ℕ) (S : Finset ℕ) (f : Finset ℕ → Finset ℕ) : Prop where
  lines : Lines B M m S f
  sub : ∀ A ∈ choices M (m+1), f A ⊆ S
  rare : ((choices M (m+1)).filter fun A => M^2 < (f A).card).card ≤ 1

lemma Regular.all (u : Recip C) (hm : 0 < M) (hd : D ≤ M) (hs : Outside B S)
    (hc : S.card ≤ 2^(M^2)) (h : Regular B M m S f) (A : Finset ℕ)
    (ha : A ∈ choices M (m+1)) : energy D (f A) ≤
    exp 1 * (energy D (cut M (f A)) + D/(M:ℝ)) +
    if M^2 < (f A).card then heavy C D M else 0 := by
  split
  · have a := h.sub A ha
    apply le_add_of_nonneg_of_le
    · exact mul_nonneg (exp_pos 1).le (add_nonneg (energy_nn _ _) (by positivity))
    exact heavy_upper u D hm (fun p hp => hs p (a hp)) ((card_le_card a).trans hc)
  next e =>
    rw [add_zero]
    exact cut_energy hm hd (not_lt.mp e)

lemma Regular.bound (u : Recip C) (hm : 0 < M) (hd : D ≤ M) (hs : Outside B S)
    (hc : S.card ≤ 2^(M^2)) (h : Regular B M m S f) :
    (∑ A ∈ choices M (m+1), energy D (f A)) ≤
      exp 1 * ((∑ A ∈ choices M (m+1), energy D (cut M (f A))) +
        (choices M (m+1)).card * ((D:ℝ)/M)) + heavy C D M := by
  apply (sum_le_sum (s:=choices M (m+1)) fun A ha => h.all u hm hd hs hc A ha).trans
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,
    sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (heavy_nn ..) (by exact_mod_cast h.rare))


end
end Linnik2.Wheel

end

/- WheelRare -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

lemma heavy_small (C : ℝ) (h : 2*D ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, heavy C D M ≤ (choices M (m+1)).card * ε := by
  have q := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (2*(m+1)),
    q.eventually (eventually_ge_atTop ((exp C ^D * cost (m+1))/ε))] with M hm hw
  have a : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le a)
  have p : (M:ℝ)^(2*D) * M ≤ cost (m+1) * (choices M (m+1)).card := by
    rw [←pow_succ]
    exact (pow_le_pow_right₀ a (Nat.succ_le_succ h)).trans (choose_lower hm)
  have t := (div_le_iff₀ he).mp hw
  unfold heavy
  calc
    _ = exp C ^ D * ((M:ℝ)^(2*D) * M) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left p (by positivity)).trans
      (by rw [←mul_assoc];exact (mul_le_mul_of_nonneg_right t (by positivity)).trans_eq (by ring))

lemma ratio_small (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, (D:ℝ)/M ≤ ε := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop ((D:ℝ)/ε))] with M h a
  have p : (0:ℝ)<M := by exact_mod_cast h
  exact (div_le_iff₀ p).mpr (((div_le_iff₀ he).mp a).trans_eq (mul_comm _ _))


end
end Linnik2.Wheel

end

/- WheelMany -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

lemma combine {ε R : ℝ} :
    exp 1 * (R * (ε/(4*exp 1)) + R * (ε/(4*exp 1))) + R * (ε/2) = R*ε := by
  field_simp
  ring

theorem many (hd : 0 < D) (h : 2*D ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, Outside n.factorial S →
    S.card ≤ 2^(M^2) → ∀ f : Finset ℕ → Finset ℕ, Regular n.factorial M m S f →
      (∑ A ∈ choices M (m+1), energy D (f A)) ≤ (choices M (m+1)).card*ε := by
  obtain ⟨C,u⟩ := recip
  have p : 0 < ε/(4*exp 1) := by positivity
  filter_upwards [many_small m hd p] with n hn
  filter_upwards [hn,ratio_small D p,heavy_small C h (half_pos he),
    eventually_ge_atTop D] with M hw ht hp hm
  intro S hs hc f g
  have a := hw _ (cut_out hs M) (cut_bound hs M) _ g.lines.cut_down
  apply (g.bound u (hd.trans_le hm) hm hs hc).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add a (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)))
    (exp_pos 1).le) hp).trans_eq combine


end
end Linnik2.Wheel

end

/- WheelProfile -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}

def marks (S : Finset ℕ) (x : ℤ) : Finset ℕ := S.filter fun q : ℕ => (q:ℤ) ∣ x

def dyad (B : ℕ) (A : Finset ℕ) : ℕ := ∑ i ∈ A, 2^(B*i)

lemma dyad_eq (hB : 0 < B) (A : Finset ℕ) :
    dyad B A = ∑ i ∈ A.image (B * ·), 2^i := by
  have e : Function.Injective (B * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hB h
  rw [sum_image e.injOn]
  rfl

lemma dyad_inj (hB : 0 < B) : Function.Injective (dyad B) := by
  intro A V h
  rw [dyad_eq hB,dyad_eq hB] at h
  have e : Function.Injective (B * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hB h
  exact (image_injective e) (geomSum_injective (by decide : 2 ≤ (2:ℕ)) h)

structure Profile (B M m : ℕ) (S : Finset ℕ) (x : Finset ℕ → ℤ) (w a b : ℤ) : Prop where
  nonzero : a ≠ 0
  unit : ∀ q ∈ S, ¬(q:ℤ) ∣ a
  identity : ∀ A ∈ choices M (m+1), w*x A = b + a * dyad B A
  size : ∀ A ∈ choices M (m+1), (x A).natAbs ≤ 2^(M^2)


end
end Linnik2.Wheel

end

/- WheelDifference -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}
variable {x : Finset ℕ → ℤ} {w a b : ℤ} {i q : ℕ}

lemma power_divide (hq : q.Prime) (ho : 2 < q) (ha : ¬(q:ℤ) ∣ a) (hij : i < j)
    (g : (q:ℤ) ∣ a * ((2:ℤ)^(B*j) - 2^(B*i))) :
    q ∣ 2^(B*(j-i))-1 := by
  have d := (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd g |>.resolve_left ha
  have t : (q:ℤ) ∣ (2:ℤ)^(B*i) * (2^(B*(j-i))-1) := by
    rw [mul_sub,←pow_add,←Nat.mul_add,Nat.add_sub_of_le hij.le,mul_one]
    exact d
  have u : ¬ (q:ℤ) ∣ (2:ℤ)^(B*i) := by
    intro e
    have z := (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow e
    exact ho.not_ge (Nat.le_of_dvd (by decide : 0 < 2) (by exact_mod_cast z))
  have v := ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd t).resolve_left u
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_sub (one_le_pow₀ (by decide : (1:ℕ)≤2)),Int.natCast_pow,Int.natCast_one,
    Nat.cast_ofNat]
  exact v

lemma adjoin (hA : A ∈ choices M m) (hi : i ∈ range M) (ei : i ∉ A) :
    insert i A ∈ choices M (m+1) :=
  mem_powersetCard.mpr ⟨insert_subset hi (mem_powersetCard.mp hA).1,by
    rw [card_insert_of_notMem ei,(mem_powersetCard.mp hA).2]⟩


end
end Linnik2.Wheel

end

/- WheelMark -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}
variable {x : Finset ℕ → ℤ} {w a b : ℤ} {i q : ℕ}

lemma unmark (h : q ∈ extend (marks S ∘ x) A i) :
    i ∉ A ∧ q ∈ S ∧ (q:ℤ) ∣ x (insert i A) := by
  by_cases g : i ∈ A
  · simp [extend,g] at h
  simpa only [extend,g,↓reduceIte,Function.comp_apply,marks,mem_filter,true_and,
    not_false_eq_true] using h

theorem Profile.lines (p : Profile B M m S x w a b) (h : Outside B S) :
    Lines B M m S (marks S ∘ x) := by
  intro U hU
  refine ⟨fun i _ q hq => (unmark hq).2.1, ?_⟩
  intro i hi j hj e q u v
  obtain ⟨ei,hq,ui⟩ := unmark u
  obtain ⟨ej,_,vj⟩ := unmark v
  have g := dvd_sub (dvd_mul_of_dvd_right vj w) (dvd_mul_of_dvd_right ui w)
  rw [p.identity _ (adjoin hU hj ej),p.identity _ (adjoin hU hi ei), add_sub_add_left_eq_sub,←mul_sub] at g
  apply power_divide (h q hq).1 (h q hq).2.1 (p.unit q hq) e
  simpa only [dyad,sum_insert ei,sum_insert ej,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat, add_sub_add_right_eq_sub] using g


end
end Linnik2.Wheel

end

/- WheelUnique -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}
variable {x : Finset ℕ → ℤ} {w a b : ℤ} {i q : ℕ}

lemma few_marks (h : Outside B S) {y : ℤ} (hy : y ≠ 0)
    (hm : y.natAbs ≤ 2^(M^2)) : (marks S y).card ≤ M^2 := by
  have t : y.natAbs ≠ 0 := by omega
  refine prime_count (S:=marks S y) t hm ?_
  intro p hp
  obtain ⟨g,u⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(h p g).1,
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr u),t⟩

lemma Profile.rare (hp : Profile B M m S x w a b) (hB : 0 < B) (h : Outside B S) :
    ((choices M (m+1)).filter fun A => M^2 < (marks S (x A)).card).card ≤ 1 := by
  have l (A : Finset ℕ) (ha : A ∈ choices M (m+1)) (he : M^2 < (marks S (x A)).card) :
      b + a * dyad B A = 0 := by
    have e : x A = 0 := by
      by_contra nh
      exact he.not_ge (few_marks h nh (hp.size A ha))
    rw [←hp.identity A ha,e,mul_zero]
  apply card_le_one.mpr
  intro A hA U hU
  obtain ⟨s,v⟩ := mem_filter.mp hA
  obtain ⟨t,z⟩ := mem_filter.mp hU
  have e := mul_left_cancel₀ hp.nonzero (add_left_cancel ((l A s v).trans (l U t z).symm))
  exact dyad_inj hB (by exact_mod_cast e)


end
end Linnik2.Wheel

end

/- WheelDyadic -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}
variable {x : Finset ℕ → ℤ} {w a b : ℤ} {i q : ℕ}

lemma Profile.regular (p : Profile B M m S x w a b) (hB : 0 < B) (h : Outside B S) :
    Regular B M m S (marks S ∘ x) :=
  ⟨p.lines h,fun _ _ => filter_subset _ _,p.rare hB h⟩

/-- Exponential moment estimate for an affine dyadic sum at integer sites.
The coefficients, moduli and sites may all depend on M. -/
theorem dyadic (hd : 0 < D) (h : 2*D ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, Outside n.factorial S →
    S.card ≤ 2^(M^2) → ∀ (x : Finset ℕ → ℤ) (w a b : ℤ),
    Profile n.factorial M m S x w a b →
    (∑ A ∈ choices M (m+1), energy D (marks S (x A))) ≤ (choices M (m+1)).card*ε := by
  filter_upwards [many hd h he] with n hn
  filter_upwards [hn] with M hM
  exact fun S hs hc _ _ _ _ g => hM S hs hc _ (g.regular (Nat.factorial_pos n) hs)


end
end Linnik2.Wheel

end

/- TileSites -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)

abbrev Band.Space := ∀ p : S.Idx, ZMod (S.num p)

def Band.tilt (t : S.Space) (z : ℕ) (x : ZMod N) :=
  squareWeight S.muler (divisors S.num z) t (sample S.num x)

def Band.positions (t : S.Space) (y : I → ZMod N) (k : I → Bool) (p : S.Idx) (i : I) :=
  t p + points S.num y k p i

lemma tilted_col (x y : ZMod N) (m : ℕ) (t : ZMod m) (c : ℝ) {k : Bool} [NeZero m]
    (e : decide (x.val < y.val) = k) :
    col c t (↑(x-y).val : ZMod m) = col c (t + (bump N m k + ↑y.val)) (↑x.val : ZMod m) := by
  have g := shift_eq x y m
  subst k
  unfold col cent hit bump
  rw [g]
  simp only [decide_eq_true_eq]
  by_cases h : x.val < y.val
  · have v : ((x.val:ZMod m)+N-y.val = t) ↔ ((x.val:ZMod m)=t+(-N+y.val)) := by
      rw [sub_eq_iff_eq_add,←eq_sub_iff_add_eq]
      abel_nf
    simp only [h,↓reduceIte,v]
  simp only [h,↓reduceIte,add_zero,zero_add,sub_eq_iff_eq_add]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
lemma Band.at_site (t : S.Space) (z : ℕ) (x : ZMod N) (y : I → ZMod N) (k : I → Bool)
    (e : wrap (fun i => (y i).val) x = k) (i : I) :
    S.tilt t z (x-y i)-1 =
    centered S.muler (divisors S.num z) (oneSite (S.positions t y k) i) (sample S.num x) := by
  unfold tilt squareWeight centered poly
  congr 3
  exact sum_congr rfl fun A _ => prod_congr rfl fun p _ => tilted_col x (y i)
    (S.num p) (t p) (S.muler p) (congrFun e i)


end
end Linnik2.Sieve.Shell

end

/- TileInterval -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)

theorem Band.tilted_bound (hz : 1 < z)
    (hm : (∑ p, Real.log (S.num p)/(S.num p : ℝ)) ≤ Real.log z / 2)
    (t : S.Space) (y : I → ZMod N) {d : (I → Bool) → S.Idx → ℝ}
    (g : ∀ k, Collision (S.positions t y k) (d k)) :
    |Sieve.centered y (S.tilt t z)| ≤
      ∑ k, (truncateCost I N z + finePenalty I (Rings S.num) (d k)) := by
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
  have h := (S.prepare hz).fine_window (by linarith only [retain S.law hz hm])
    (fun _ _ => 0) (g k) hb 1 a
  simp [blend,screen,spill,tail,univ_eq_empty (α:=Fin 0)] at h
  apply h.trans
  have l := card_divisors S.pair S.two z
  have nn : 0 ≤ disc I N 1 1 z := by unfold disc cost; positivity
  simp only [truncateCost,Slot,Fintype.card_prod,Fintype.card_bool]
  gcongr


end
end Linnik2.Sieve.Shell

end

/- TileOffsets -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)

def shiftVal (y : I → ZMod N) (k : I → Bool) (i : I) : ℤ :=
  (if k i then -(N:ℤ) else 0) + (y i).val

def diff (y : I → ZMod N) (k : I → Bool) (e : I × I) : ℤ :=
  if e.1 = e.2 then 1 else shiftVal y k e.1 - shiftVal y k e.2

def flag (q : ℕ) (x : ℤ) : ℝ := if (q:ℤ) ∣ x then 1 else 0
def Band.flags {J : Type*} [Fintype J] (v : J → ℤ) (p : S.Idx) := ∑ i, flag (S.num p) (v i)

lemma flag_nn (q : ℕ) (x : ℤ) : 0 ≤ flag q x := by unfold flag;split <;> norm_num

omit [Fintype I] [Nonempty I] [DecidableEq I] in
lemma shift_point (q : ℕ) (y : I → ZMod N) (k : I → Bool) (i : I) :
    (shiftVal y k i : ZMod q) = bump N q (k i) + (y i).val := by
  cases e : k i <;> simp [shiftVal,e,bump]

omit [Nonempty I] in
lemma Band.collide (t : S.Space) (y : I → ZMod N) (k : I → Bool) :
    Collision (S.positions t y k) (S.flags (diff y k)) := by
  refine ⟨fun _ => sum_nonneg fun _ _ => flag_nn _ _,?_⟩
  intro p i j ne e
  apply le_trans _ (single_le_sum (f:=fun a => flag (S.num p) (diff y k a))
    (fun _ _ => flag_nn _ _) (mem_univ (i,j)))
  have a := add_left_cancel e
  have h : (S.num p:ℤ) ∣ diff y k (i,j) := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,diff,ite_eq_right ne,Int.cast_sub,
      shift_point,shift_point,sub_eq_zero]
    exact a
  rw [flag,ite_eq_left h]


end
end Linnik2.Sieve.Shell

end

/- TileSum -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)
variable {J : Type*} [Fintype J]

def Band.pairs (x : ℤ) := ∑ q ∈ Wheel.marks S.support x, (q:ℝ)⁻¹
def Band.base := ∑ q ∈ S.support, (q:ℝ)⁻¹ ^ 2

lemma Band.pairs_nn (x : ℤ) : 0 ≤ S.pairs x := sum_nonneg fun _ _ => by positivity
lemma Band.base_nn : 0 ≤ S.base := sum_nonneg fun _ _ => sq_nonneg _

lemma Band.one_sum (x : ℤ) :
    (∑ p, flag (S.num p) x * rate (Rings S.num p)) = S.pairs x := by
  have e (p : S.Idx) : rate (Rings S.num p) = (S.num p:ℝ)⁻¹ := by
    rw [rate,show Fintype.card (Rings S.num p) = S.num p from ZMod.card _]
  simp only [e,pairs,Wheel.marks,sum_filter,flag,ite_mul,one_mul,zero_mul]
  exact sum_coe_sort S.support (fun q => if (q:ℤ) ∣ x then (q:ℝ)⁻¹ else 0)

lemma Band.toll_id (v : J → ℤ) :
    (∑ p, toll (Rings S.num) (S.flags v) p) = 24*S.base + ∑ i, S.pairs (v i) := by
  simp only [toll,flags,sum_mul,sum_add_distrib,←mul_sum]
  congr 1
  · have e (p : S.Idx) : rate (Rings S.num p) = (S.num p:ℝ)⁻¹ := by
      rw [rate,show Fintype.card (Rings S.num p) = S.num p from ZMod.card _]
    simp only [e,base]
    exact congrArg ((24:ℝ)*·) (sum_coe_sort S.support (fun q => (q:ℝ)⁻¹^2))
  rw [sum_comm]
  exact sum_congr rfl fun i _ => S.one_sum (v i)


end
end Linnik2.Sieve.Shell

end

/- TileBase -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)
variable {n : ℕ}

lemma beyond_wheel (h : Wheel.Outside n.factorial S.support) (p : ℕ)
    (hp : p ∈ S.support) : n < p := by
  obtain ⟨g,u,v⟩ := h p hp
  let : Fact p.Prime := ⟨g⟩
  have a : (2:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) u)
  by_contra! e
  exact v ((Wheel.mersenne_iff p _).mpr
    ((ZMod.orderOf_dvd_card_sub_one a).trans (Nat.dvd_factorial (by omega) (by omega))))

lemma rec_sq (q : ℕ) (h : 0 < q) :
    (↑(q+1:ℕ):ℝ)⁻¹^2 ≤ (q:ℝ)⁻¹ - (↑(q+1:ℕ):ℝ)⁻¹ := by
  have a := Nat.cast_pos (α:=ℝ) |>.mpr h
  push_cast
  field_simp
  linarith

lemma window_sq (hn : 0 < n) (t : ℕ) :
    (∑ q ∈ Ico (n+1) (n+t+1), (q:ℝ)⁻¹^2) ≤
      (n:ℝ)⁻¹ - (↑(n+t:ℕ):ℝ)⁻¹ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc n t 1,sum_Ico_succ_top (by omega : n+1 ≤ n+t+1)]
    exact (add_le_add ih (rec_sq (n+t) (by omega))).trans_eq (by ring)

lemma Band.base_le (hn : 0 < n) (h : Wheel.Outside n.factorial S.support) :
    S.base ≤ (n:ℝ)⁻¹ := by
  let b := ∑ q ∈ S.support, q
  have e : S.support ⊆ Ico (n+1) (n+b+1) := fun q hq => by
    have w : q ≤ b := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hq
    exact mem_Ico.mpr ⟨beyond_wheel S h q hq,by omega⟩
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q:ℝ)⁻¹^2)
    e (fun _ _ _ => sq_nonneg _)).trans
  exact (window_sq hn b).trans (sub_le_self _ (by positivity))


end
end Linnik2.Sieve.Shell

end

/- TileExponent -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)
open Real

def exponent (I : Type*) [Fintype I] [DecidableEq I] :=
  2 * Fintype.card (Finset (Slot I)) * Fintype.card (I × I)

lemma exponent_pos : 0 < exponent I := by unfold exponent; positivity

def drift (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) := 48 * price I * (n:ℝ)⁻¹

def Band.loss (I : Type*) [Fintype I] [DecidableEq I] (v : I × I → ℤ) :=
  ∑ i, Wheel.energy (exponent I) (Wheel.marks S.support (v i))

omit [Nonempty I] in
lemma Band.loss_nn (v : I × I → ℤ) : 0 ≤ S.loss I v :=
  sum_nonneg fun _ _ => Wheel.energy_nn _ _

lemma Band.max_rate {n : ℕ} (hn : 0 < n) (h : Wheel.Outside n.factorial S.support)
    (v : I × I → ℤ) :
    ∃ j, 2*friction I (Rings S.num) (S.flags v) ≤
      drift I n + (exponent I:ℝ) * S.pairs (v j) := by
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset (I × I))
    (fun j => S.pairs (v j)) univ_nonempty
  refine ⟨j,?_⟩
  have r := sum_le_sum (s:=univ) fun i hi => hj i hi
  rw [sum_const,card_univ,nsmul_eq_mul] at r
  have t := add_le_add (mul_le_mul_of_nonneg_left (S.base_le hn h)
    (show (0:ℝ)≤24 by norm_num)) r
  rw [friction,S.toll_id]
  have k : 0 ≤ price I := Nat.cast_nonneg _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t k) (by norm_num : (0:ℝ)≤2)).trans
  simp only [drift,exponent,Nat.cast_mul,Nat.cast_ofNat,price]
  exact le_of_eq (by ring)


end
end Linnik2.Sieve.Shell

end

/- TilePenalty -/
section
namespace Linnik2.Sieve.Shell
open Finset
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
variable {N z : ℕ} [NeZero N] (S : Band)
open Real

lemma bill_exp {x : ℝ} (hx : 0 ≤ x) : x*exp x ≤ exp (2*x) - 1 := by
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos x).le
  rw [two_mul,exp_add]
  linarith only [e,one_le_exp_iff.mpr hx]

lemma fee_exp {x d t y : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hp : d ≤ 1)
    (h : 2*x ≤ d+t) (ht : 0 ≤ t) (hy : exp t - 1 ≤ y) :
    x*exp x ≤ exp 1 * (d+y) := by
  apply (bill_exp hx).trans
  apply (sub_le_sub (exp_le_exp.mpr h) (le_refl (1:ℝ))).trans
  rw [exp_add]
  have e := mul_le_mul (exp_le_exp.mpr hp) hy (sub_nonneg.mpr (one_le_exp_iff.mpr ht))
    (exp_pos 1).le
  linarith only [e,Wheel.exp_tiny hd hp]

def bulk (I : Type*) [Fintype I] := (2:ℝ)^Fintype.card I*((2:ℝ)^Fintype.card I * exp 1)

lemma Band.tariff {n : ℕ} (hn : 0 < n) (h : Wheel.Outside n.factorial S.support)
    (hd : drift I n ≤ 1) (v : I × I → ℤ) :
    finePenalty I (Rings S.num) (S.flags v) ≤ bulk I * (drift I n + S.loss I v) := by
  obtain ⟨j,g⟩ := S.max_rate hn h v
  have e := fee_exp (friction_pos I (fun p => sum_nonneg
    (f:=fun i => flag (S.num p) (v i)) fun _ _ => flag_nn _ _))
    (by unfold drift price; positivity) hd g (mul_nonneg (Nat.cast_nonneg _) (S.pairs_nn _))
    (show exp ((exponent I:ℝ)*S.pairs (v j)) - 1 ≤ S.loss I v from
      single_le_sum (f:=fun i => Wheel.energy (exponent I) (Wheel.marks S.support (v i)))
        (fun _ _ => Wheel.energy_nn _ _) (mem_univ j))
  unfold finePenalty fineFee bulk
  rw [mul_left_comm (friction ..),mul_assoc ((2:ℝ)^Fintype.card I)
    ((2:ℝ)^Fintype.card I * exp 1),mul_assoc ((2:ℝ)^Fintype.card I) (exp 1)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity)) (by positivity)


end
end Linnik2.Sieve.Shell

end

/- WheelSite -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}
variable {x : Finset ℕ → ℤ} {w a b : ℤ} {i q : ℕ}

abbrev Label (M m : ℕ) := ↥(choices M (m+1))

def onSets (g : Label M m → ℤ) (A : Finset ℕ) :=
  if h : A ∈ choices M (m+1) then g ⟨A,h⟩ else 0

structure Site (B : ℕ) (S : Finset ℕ) (g : Label M m → ℤ) (w a b : ℤ) : Prop where
  nonzero : a ≠ 0
  unit : ∀ q ∈ S, ¬(q:ℤ) ∣ a
  identity : ∀ l, w*g l = b + a * dyad B l.val
  size : ∀ l, (g l).natAbs ≤ 2^(M^2)

lemma Site.extend {g : Label M m → ℤ} (h : Site B S g w a b) :
    Profile B M m S (onSets g) w a b := by
  refine ⟨h.nonzero,h.unit,?_,?_⟩
  · intro A hA
    rw [onSets,dite_eq_left hA]
    exact h.identity ⟨A,hA⟩
  intro A hA
  rw [onSets,dite_eq_left hA]
  exact h.size _

def Bound (B M m D : ℕ) (S : Finset ℕ) (ε : ℝ) :=
  ∀ (g : Label M m → ℤ) (w a b : ℤ), Site B S g w a b →
    (𝔼 l, energy D (marks S (g l))) ≤ ε


end
end Linnik2.Wheel

end

/- WheelBounded -/
section
namespace Linnik2.Wheel
open Finset
open scoped BigOperators
noncomputable section

open Real
variable {n B j k : ℕ} {S : Finset ℕ}
variable {D M : ℕ} {C : ℝ}
open scoped Classical
variable {T : ℕ} {A : Finset ℕ}
open Filter
open scoped Topology
variable {m : ℕ} {f : Finset ℕ → Finset ℕ}
variable {x : Finset ℕ → ℤ} {w a b : ℤ} {i q : ℕ}

lemma label_size (hM : m+1 ≤ M) : 0 < (choices M (m+1)).card := by
  rw [count_choices]
  exact Nat.choose_pos hM

lemma label_exists (hM : m+1 ≤ M) : Nonempty (Label M m) :=
  (card_pos.mp (label_size hM)).to_subtype

theorem sites (hd : 0 < D) (h : 2*D ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, Outside n.factorial S →
      S.card ≤ 2^(M^2) → Bound n.factorial M m D S ε := by
  filter_upwards [dyadic hd h he] with n hn
  filter_upwards [hn,eventually_ge_atTop (m+1)] with M hM hp
  intro S hs hc g w a b v
  have r := hM S hs hc _ w a b v.extend
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_coe,div_le_iff₀
    (Nat.cast_pos.mpr (label_size hp)),mul_comm ε]
  apply le_trans _ r
  rw [←sum_attach (choices M (m+1)) (fun A => energy D (marks S (onSets g A)))]
  exact (sum_congr (show (univ:Finset (Label M m)) = _ by rfl)
    (fun l _ => by simp [onSets,l.property])).le


end
end Linnik2.Wheel

end

/- WordSwap -/
section
namespace Linnik2.Word
open Finset Function
open scoped BigOperators ComplexConjugate
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]

omit [Fintype I] [Fintype J] [Nonempty J] in
def sw (i : I) : (I → J) × J ≃ (I → J) × J :=
  let f : (I → J) × J → (I → J) × J := fun p => (update p.1 i p.2, p.1 i)
  have h : LeftInverse f f := by
    intro p
    simp [f]
  ⟨f,f,h,h⟩

lemma resample (i : I) (g : (I → J) → ℂ) :
    (𝔼 z, g z) = 𝔼 z, 𝔼 u, g (update z i u) := by
  have h := Equiv.sum_comp (sw (J:=J) i) (fun t => g t.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have w : (∑ z : I → J, ∑ u : J, g (update z i u)) =
      ∑ z : I → J, ∑ _ : J, g z := h
  conv_lhs => arg 2; ext z; rw [←expect_const (univ_nonempty (α:=J)) (g z)]
  simp only [expect_eq_sum_div_card,←sum_div,w]


end
end Linnik2.Word

end

/- GridFork -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

def mix (A : Finset I) (z w : I → J) (j : I) := if j ∈ A then w j else z j

def corners (S : Finset I) (f : (I → J) → ℝ) (z w : I → J) :=
  ∏ A ∈ S.powerset, f (mix A z w)

lemma mix_up {i : I} {A : Finset I} (hi : i ∉ A) (z w : I → J) (u : J) :
    mix A (update z i u) w = update (mix A z w) i u := by
  ext j
  by_cases h : j = i
  · subst j; simp [mix,hi]
  simp [mix,update_of_ne h]

lemma fork {i : I} {A : Finset I} (hi : i ∉ A) (z w : I → J) :
    mix (insert i A) z w = mix A (update z i (w i)) w := by
  ext j
  by_cases h : j = i
  · subst j; simp [mix,hi]
  simp [mix,h]

lemma double {i : I} {S : Finset I} (hi : i ∉ S) (f : (I → J) → ℝ) (z w : I → J) :
    corners (insert i S) f z w = corners S f z w * corners S f (update z i (w i)) w := by
  rw [corners,prod_powerset_insert hi]
  congr 1
  refine prod_congr rfl fun A hA => ?_
  rw [fork (fun h => hi (mem_powerset.mp hA h))]

lemma corners_abs {S : Finset I} {f : (I → J) → ℝ} (h : ∀ z, |f z| ≤ 1) (z w : I → J) :
    |corners S f z w| ≤ 1 := by
  rw [corners,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => h _)


end
end Linnik2.GridCS

end

/- GridProduct -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

omit [DecidableEq I] in
def avoids (i : I) (f : (I → J) → ℝ) :=
  ∀ z w, (∀ j, j ≠ i → z j = w j) → f z = f w

lemma right_free {i : I} {S : Finset I} (hi : i ∉ S) (f : (I → J) → ℝ) (z w : I → J) (u : J) :
    corners S f z (update w i u) = corners S f z w := by
  refine prod_congr rfl fun A hA => congrArg f ?_
  funext j
  by_cases h : j = i
  · subst j; simp [mix,notMem_mono (mem_powerset.mp hA) hi]
  simp [mix,update_of_ne h]

lemma left_free {i : I} {S : Finset I} {f : (I → J) → ℝ}
    (h : avoids i f) (z w : I → J) (u : J) :
    corners S f (update z i u) w = corners S f z w := by
  refine prod_congr rfl fun A _ => h _ _ ?_
  intro j ne
  simp [mix,ne]

lemma corners_prod (f : I → (I → J) → ℝ) (v : (I → J) → ℝ)
    (S U : Finset I) (z w : I → J) :
    corners S (fun y => v y * ∏ i ∈ U, f i y) z w =
      corners S v z w * ∏ i ∈ U, corners S (f i) z w := by
  simp only [corners,prod_mul_distrib]
  rw [prod_comm (s:=S.powerset) (t:=U)]


end
end Linnik2.GridCS

end

/- GridSpin -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

variable [Fintype I] [Fintype J] [Nonempty J]

lemma resample (i : I) (g : (I → J) → ℝ) :
    (𝔼 z, g z) = 𝔼 z, 𝔼 u, g (update z i u) := by
  have h := Equiv.sum_comp (Word.sw (J:=J) i) (fun t => g t.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have w : (∑ z : I → J, ∑ u : J, g (update z i u)) =
      ∑ z : I → J, ∑ _ : J, g z := h
  conv_lhs => arg 2; ext z; rw [←expect_const (univ_nonempty (α:=J)) (g z)]
  simp only [expect_eq_sum_div_card,←sum_div,w]

lemma step_pair {i : I} {f g : (I → J) → ℝ}
    (h : ∀ z u, g (update z i u) = g z) (hb : ∀ z, |g z| ≤ 1) :
    (𝔼 z, f z*g z)^2 ≤ 𝔼 z, 𝔼 v, f z*f (update z i v) := by
  conv_lhs => rw [resample i]
  conv_rhs => rw [resample i]
  simp only [h,←expect_mul,update_idem,←mul_expect]
  refine (Model.sq_avg _).trans (expect_le_expect fun z _ => ?_)
  rw [mul_pow,←sq]
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb z) 2)


end
end Linnik2.GridCS

end

/- GridExchange -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

variable [Fintype I] [Fintype J] [Nonempty J]

lemma exchange {i : I} {f g : (I → J) → (I → J) → ℝ}
    (hf : ∀ z w u, f z (update w i u) = f z w)
    (hg : ∀ z w u, g (update z i u) w = g z w)
    (hb : ∀ z w, |g z w| ≤ 1) :
    (𝔼 w, 𝔼 z, f z w*g z w)^2 ≤ 𝔼 w, 𝔼 z, f z w*f (update z i (w i)) w := by
  refine (Model.sq_avg _).trans ?_
  conv_rhs => rw [resample i]
  apply expect_le_expect
  intro w _
  simp only [hf,update_self]
  rw [expect_comm (f:=fun u z => f z w * f (update z i u) w)]
  exact step_pair (i:=i) (f:=fun z => f z w) (g:=fun z => g z w)
    (fun z => hg z w) (fun z => hb z w)


end
end Linnik2.GridCS

end

/- GridStep -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

variable [Fintype I] [Fintype J] [Nonempty J]

def stage (v : (I → J) → ℝ) (S : Finset I) :=
  𝔼 w, 𝔼 z, corners S v z w

lemma step {i : I} {S : Finset I} {f : (I → J) → ℝ} (hi : i ∉ S)
    (ha : avoids i f) (hb : ∀ z, |f z| ≤ 1) (v : (I → J) → ℝ) :
    (stage (fun z => v z * f z) S)^2 ≤ stage v (insert i S) := by
  have h := exchange (i:=i) (f:=corners S v) (g:=corners S f)
    (right_free hi v) (left_free ha) (corners_abs hb)
  unfold stage
  simp_rw [double hi]
  simp only [corners,prod_mul_distrib] at h ⊢
  exact h

theorem iterate {f : I → (I → J) → ℝ} (ha : ∀ i, avoids i (f i))
    (hb : ∀ i z, |f i z| ≤ 1) (v : (I → J) → ℝ)
    (S U : Finset I) (h : Disjoint S U) :
    stage (fun z => v z * ∏ i ∈ U, f i z) S ^ (2^U.card) ≤
      stage v (S ∪ U) := by
  induction U using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i U hi ih =>
    obtain ⟨hs,hd⟩ := disjoint_insert_right.mp h
    have e := step hs (ha i) (hb i) (fun z => v z * ∏ j ∈ U, f j z)
    have d := ih (insert i S) (disjoint_insert_left.mpr ⟨hi,hd⟩)
    rw [card_insert_of_notMem hi,pow_succ',pow_mul,union_insert,←insert_union]
    simp_rw [prod_insert hi, mul_comm (f i _),←mul_assoc]
    exact (pow_le_pow_left₀ (sq_nonneg _) e _).trans d


end
end Linnik2.GridCS

end

/- GridInput -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

variable [Fintype I] [Fintype J] [Nonempty J]

lemma sample_prod (u : I → J → ℝ) (s : Finset I) :
    (𝔼 z : I → J, ∏ i ∈ s, u i (z i)) = ∏ i ∈ s, 𝔼 j, u i j := by
  induction s using Finset.induction_on with
  | empty => simp [expect_const univ_nonempty]
  | @insert i s hi ih =>
    rw [resample i,prod_insert hi]
    have c (z : I → J) (v : J) :
        ∏ j ∈ s, u j (update z i v j) = ∏ j ∈ s, u j (z j) :=
      prod_congr rfl fun j h => by rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp only [prod_insert hi,update_self,c,←expect_mul,←mul_expect,ih]

lemma hyper {f : I → (I → J) → ℝ} (ha : ∀ i, avoids i (f i))
    (hb : ∀ i z, |f i z| ≤ 1) (v : (I → J) → ℝ) :
    (𝔼 z, v z * ∏ i, f i z) ^ (2^Fintype.card I) ≤
      𝔼 w, 𝔼 z, corners univ v z w := by
  have e := iterate ha hb v ∅ univ (by simp)
  have h (z w : I → J) : mix ∅ z w = z := funext fun _ => by simp [mix]
  simpa only [stage,corners,empty_union,powerset_empty,prod_singleton,h,
    expect_const univ_nonempty,card_univ] using e


end
end Linnik2.GridCS

end

/- GridFaces -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

open Model
variable {G : Type*} [AddCommGroup G] [Fintype I]

def offset (a : I → J → G) (z : I → J) := ∑ i, a i (z i)

def face (a : I → J → G) (h : I → G → ℝ) (x : G) (i : I) (z : I → J) :=
  h i (x - offset a z + a i (z i))

lemma omit_label (a : I → J → G) (h : I → G → ℝ) (x : G) (i : I) :
    avoids i (face a h x i) := by
  intro z w c
  have e := sum_congr (s₁:=univ.erase i) (s₂:=univ.erase i) rfl
    (f:=fun j => a j (z j)) (g:=fun j => a j (w j))
    fun j hj => by rw [c j (mem_erase.mp hj).1]
  simp only [face,offset,←add_sum_erase _ _ (mem_univ i),e]
  congr 1
  abel

variable [Fintype G] [Fintype J] [Nonempty J]

def row (a : I → J → G) (w : G → ℝ) (h : I → G → ℝ) (x : G) :=
  𝔼 z, w (x-offset a z) * ∏ i, face a h x i z

lemma avg_row (a : I → J → G) (w : G → ℝ) (h : I → G → ℝ) :
    (𝔼 x, row a w h x) = 𝔼 x, w x * ∏ i, shift (a i) (h i) x := by
  have eq (x : G) : (∏ i, shift (a i) (h i) x) =
      𝔼 z : I → J, ∏ i, h i (x+a i (z i)) :=
    (sample_prod (fun i j => h i (x+a i j)) univ).symm
  simp only [row,eq,mul_expect]
  rw [expect_comm,expect_comm (f:=fun x (z : I → J) => w x * ∏ i, h i (x+a i (z i)))]
  refine expect_congr rfl fun z _ => ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (offset a z)) _ _ fun x => by simp [face]


end
end Linnik2.GridCS

end

/- GridBound -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

open Model

lemma pow_avg [Fintype J] (f : J → ℝ) (n : ℕ) :
    (𝔼 x, f x)^(2^n) ≤ 𝔼 x, (f x)^(2^n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' 2 n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (sq_avg f) _).trans (ih (fun x => f x^2))

variable {G : Type*} [AddCommGroup G] [Fintype I] [Fintype G] [Fintype J] [Nonempty J]

def volume (a : I → J → G) (w : G → ℝ) :=
  𝔼 x, 𝔼 v, 𝔼 z, corners univ (fun t => w (x-offset a t)) z v

lemma test_one (a : I → J → G) (w : G → ℝ) (h : I → G → ℝ)
    (hb : ∀ i y, |h i y| ≤ 1) :
    (𝔼 x, w x * ∏ i, shift (a i) (h i) x)^(2^Fintype.card I) ≤ volume a w := by
  rw [←avg_row]
  apply (pow_avg _ _).trans
  exact expect_le_expect fun x _ => hyper (omit_label a h x)
    (fun i _ => hb i _) (fun z => w (x-offset a z))

omit [Nonempty J] in
lemma translate (a : I → J → G) (w : G → ℝ) (b : G) :
    volume a (fun x => w (x+b)) = volume a w := by
  unfold volume
  rw [←mean_shift b (fun x => 𝔼 v, 𝔼 z, corners univ (fun t => w (x-offset a t)) z v)]
  simp only [sub_add_eq_add_sub]


end
end Linnik2.GridCS

end

/- GridVolume -/
section
namespace Linnik2.GridCS
open Finset Function
open scoped BigOperators
noncomputable section

variable {I J : Type*} [DecidableEq I]

open Sieve

variable {G : Type*} [AddCommGroup G] [Fintype G] [Fintype J] [Fintype I]

abbrev Vertex (I : Type*) [Fintype I] := ↥(univ : Finset I).powerset

def vertex (a : I → J → G) (z v : I → J) (s : Vertex I) := offset a (mix s.val z v)

lemma expansion (a : I → J → G) (X : G → ℝ) :
    volume a (X-1) = 𝔼 v, 𝔼 z, centered (vertex a z v) X := by
  unfold volume centered
  rw [expect_comm]
  refine expect_congr rfl fun v _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun z _ => expect_congr rfl fun x _ => ?_
  simp only [corners,Pi.sub_apply,Pi.one_apply,vertex]
  exact (prod_attach (univ : Finset I).powerset fun s => X (x-offset a (mix s z v))-1).symm


end
end Linnik2.GridCS

end

/- CubeFrame -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → Label M m → ℕ}

structure Frame (S : Band) (B N : ℕ) (A : I → Label M m → ℕ) : Prop where
  room : 2*N ≤ 2^(M^2)
  small : ∀ z : I → Label M m, (∑ i, A i (z i)) < N
  axis : ∀ i, ∃ w a b : ℤ, a ≠ 0 ∧ (∀ p ∈ S.support, ¬(p:ℤ) ∣ a) ∧
    ∀ l, w*A i l = b + a*dyad B l.val

abbrev shifts (N : ℕ) (A : I → Label M m → ℕ) : I → Label M m → ZMod N :=
  fun i l => A i l

omit [NeZero N] in
lemma Frame.value (h : Frame S B N A) (z v : I → Label M m) (p : Vertex I) :
    (vertex (shifts N A) z v p).val = ∑ i, A i (mix p.val z v i) := by
  unfold vertex offset shifts
  rw [←Nat.cast_sum,ZMod.val_natCast_of_lt (h.small _)]

omit [DecidableEq I] [Fintype I] in
lemma shift_bound (y : I → ZMod N) (k : I → Bool) (i : I) :
    -(N:ℤ) ≤ shiftVal y k i ∧ shiftVal y k i ≤ N := by
  have a := (y i).val_lt
  unfold shiftVal; split <;> omega

omit [Fintype I] in
lemma diff_bound (y : I → ZMod N) (k : I → Bool) (e : I × I) :
    (Sieve.Shell.diff y k e).natAbs ≤ 2*N := by
  have j := shift_bound y k e.1
  have l := shift_bound y k e.2
  have := NeZero.pos N
  unfold Sieve.Shell.diff; split <;> omega


end
end Linnik2.Cubes

end

/- CubeAxis -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → Label M m → ℕ}
variable (z v : I → Label M m) (k : Vertex I → Bool)

omit [NeZero N] in
lemma Frame.axis_at (h : Frame S B N A) (p : Vertex I) (i : I) :
    ∃ c : ℤ, ∀ l, shiftVal (vertex (shifts N A) (update z i l) v) k p =
      c + if i ∈ p.val then 0 else (A i l:ℤ) := by
  let r := ∑ j ∈ univ.erase i, A j (mix p.val z v j)
  let d := if k p then -(N:ℤ) else 0
  have e (l : Label M m) :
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
end Linnik2.Cubes

end

/- CubePair -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → Label M m → ℕ}
variable (z v : I → Label M m) (k : Vertex I → Bool)

def delta (N : ℕ) (A : I → Label M m → ℕ) (v z : I → Label M m)
    (k : Vertex I → Bool) :=
  Sieve.Shell.diff (vertex (shifts N A) z v) k

omit [NeZero N] in
lemma index (p q : Vertex I) (e : p ≠ q) :
    ∃ i : I, ¬(i ∈ p.val ↔ i ∈ q.val) := by
  by_contra! a
  exact e (Subtype.ext (Finset.ext a))

lemma Frame.slice (h : Frame S B N A) {p q : Vertex I} (e : p ≠ q)
    {i : I} (hi : ¬(i ∈ p.val ↔ i ∈ q.val)) :
    ∃ w a b : ℤ, Site B S.support
      (fun l => delta N A v (update z i l) k (p,q)) w a b := by
  have size (l : Label M m) :
      (delta N A v (update z i l) k (p,q)).natAbs ≤ 2^(M^2) :=
    (diff_bound _ _ _).trans h.room
  obtain ⟨c,hc⟩ := Frame.axis_at z v k h p i
  obtain ⟨d,hd⟩ := Frame.axis_at z v k h q i
  obtain ⟨w,a,b,h₀,u,r⟩ := h.axis i
  push Not at hi
  rcases hi with ⟨f,g⟩|⟨f,g⟩
  · refine ⟨w,-a,w*(c-d)-b,neg_ne_zero.mpr h₀,fun j hj => by simpa using u j hj,?_,size⟩
    intro l
    simp only [delta,Sieve.Shell.diff,e,↓reduceIte,hc,hd,f,g]
    linear_combination -(r l)
  refine ⟨w,a,w*(c-d)+b,h₀,u,?_,size⟩
  intro l
  simp only [delta,Sieve.Shell.diff,e,↓reduceIte,hc,hd,f,g]
  linear_combination r l


end
end Linnik2.Cubes

end

/- CubeAverage -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → Label M m → ℕ}
variable [Nonempty (Label M m)] {ε : ℝ}

lemma diagonal (S : Band) (D : ℕ) : energy D (marks S.support 1) = 0 := by
  have e : marks S.support 1 = ∅ := by
    ext q
    simp only [marks,mem_filter,notMem_empty,iff_false]
    rintro ⟨hq,d⟩
    have a : q ∣ 1 := by exact_mod_cast d
    exact (S.valid q hq).not_dvd_one a
  simp [e,energy]

lemma Frame.pair_avg (h : Frame S B N A) (he : 0 ≤ ε)
    (hb : Bound B M m (exponent (Vertex I)) S.support ε)
    (v : I → Label M m) (k : Vertex I → Bool) (e : Vertex I × Vertex I) :
    (𝔼 z, energy (exponent (Vertex I)) (marks S.support (delta N A v z k e))) ≤ ε := by
  obtain ⟨p,q⟩ := e
  by_cases t : p = q
  · subst q
    simpa only [delta,Sieve.Shell.diff,↓reduceIte,diagonal,expect_const univ_nonempty] using
      (show (0:ℝ) ≤ ε from he)
  obtain ⟨i,hi⟩ := index p q t
  rw [GridCS.resample i]
  conv_rhs => rw [←expect_const (univ_nonempty (α:=I → Label M m)) ε]
  refine expect_le_expect fun z _ => ?_
  obtain ⟨w,a,b,g⟩ := Frame.slice z v k h t hi
  exact hb _ w a b g

lemma Frame.loss_avg (h : Frame S B N A) (he : 0 ≤ ε)
    (hb : Bound B M m (exponent (Vertex I)) S.support ε)
    (v : I → Label M m) (k : Vertex I → Bool) :
    (𝔼 z, S.loss (Vertex I) (delta N A v z k)) ≤
      (Fintype.card (Vertex I × Vertex I):ℝ) * ε := by
  rw [←card_univ,←nsmul_eq_mul,←sum_const]
  simp only [Band.loss,partial_sum]
  exact sum_le_sum fun e _ => h.pair_avg he hb v k e


end
end Linnik2.Cubes

end

/- CubeBlock -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → Label M m → ℕ}
variable [Nonempty (Label M m)] {ε : ℝ}
variable {n z : ℕ}

def midCost (J : Type*) [Fintype J] [DecidableEq J] (N z n : ℕ) (ε : ℝ) :=
  truncateCost J N z + bulk J * (drift J n + (Fintype.card (J × J):ℝ)*ε)

lemma Frame.piece (h : Frame S n.factorial N A) (he : 0 ≤ ε)
    (hb : Bound n.factorial M m (exponent (Vertex I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support) (hd : drift (Vertex I) n ≤ 1)
    (v : I → Label M m) (k : Vertex I → Bool) :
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
end Linnik2.Cubes

end

/- CubeVolume -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {M m N B : ℕ} [NeZero N]
variable {S : Band} {A : I → Label M m → ℕ}
variable [Nonempty (Label M m)] {ε : ℝ}
variable {n z : ℕ}

def ceiling (J : Type*) [Fintype J] [DecidableEq J] (N z n : ℕ) (ε : ℝ) :=
  (Fintype.card (J → Bool):ℝ) * midCost J N z n ε

theorem Frame.volume_bound (h : Frame S n.factorial N A) (he : 0 ≤ ε)
    (hb : Bound n.factorial M m (exponent (Vertex I)) S.support ε)
    (hn : 0 < n) (hs : Outside n.factorial S.support) (hd : drift (Vertex I) n ≤ 1)
    (hz : 1 < z) (hm : (∑ p, Real.log (S.num p)/(S.num p : ℝ)) ≤ Real.log z / 2)
    (t : S.Space) :
    volume (shifts N A) (S.tilt t z-1) ≤ ceiling (Vertex I) N z n ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  rw [GridCS.expansion]
  apply le_trans _ (expect_const (univ_nonempty (α:=I → Label M m)) _).le
  refine expect_le_expect fun v _ => ?_
  have e (u : I → Label M m) := le_of_abs_le (S.tilted_bound hz hm t
    (vertex (shifts N A) u v) (fun k => S.collide t _ k))
  apply (expect_le_expect (s:=univ) fun u _ => e u).trans
  rw [partial_sum,ceiling,←card_univ,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun k _ => h.piece he hb hn hs hd v k


end
end Linnik2.Cubes

end

/- CubeBudget -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

open Real
variable {J : Type*} [Fintype J] [DecidableEq J] {N z n : ℕ} {ε : ℝ}

def budget (J : Type*) [Fintype J] [DecidableEq J] :=
  (Fintype.card (J → Bool):ℝ) * (1 + bulk J * (1 + Fintype.card (J × J)))

lemma budget_pos (J : Type*) [Fintype J] [DecidableEq J] : 0 < budget J := by
  have c : 0 < Fintype.card (J → Bool) := Fintype.card_pos
  unfold budget bulk; positivity

lemma ceiling_le (h : truncateCost J N z ≤ ε) (g : drift J n ≤ ε) :
    ceiling J N z n ε ≤ budget J * ε := by
  unfold ceiling midCost budget
  have e : 0 ≤ bulk J := by unfold bulk; positivity
  rw [mul_assoc _ (1+_),add_mul,one_mul,mul_assoc (bulk J),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h (mul_le_mul_of_nonneg_left (add_le_add g le_rfl)
    e)) (Nat.cast_nonneg _)


end
end Linnik2.Cubes

end

/- CubeTruncate -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

open Real
variable {J : Type*} [Fintype J] {N z : ℕ} {ε : ℝ}

lemma truncate_formula (J : Type*) [Fintype J] (N z : ℕ) :
    truncateCost J N z = 4*(z:ℝ)^(4*Fintype.card J)/N := by
  simp only [truncateCost,disc,Sieve.Shell.cost,Slot,Fintype.card_prod,Fintype.card_bool,Nat.cast_one,one_pow,mul_one,
    Nat.cast_pow]
  rw [show 4*Fintype.card J = Fintype.card J*2+Fintype.card J*2 by omega,pow_add]
  ring

lemma truncate_limit (hz : 0 < z) (h : z^(4*Fintype.card J+1) ≤ N)
    (he : 4/(z:ℝ) ≤ ε) : truncateCost J N z ≤ ε := by
  have g : 0 < (z:ℝ) := by positivity
  have p : 0 < (N:ℝ) := by exact_mod_cast (pow_pos hz _).trans_le h
  rw [truncate_formula]
  apply le_trans _ he
  rw [div_le_div_iff₀ p g,mul_assoc,←pow_succ]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)


end
end Linnik2.Cubes

end

/- CubeMain -/
section
namespace Linnik2.Cubes
open Sieve Sieve.Shell GridCS Finset Wheel Function
open scoped BigOperators
noncomputable section

open Filter Real
variable (I : Type*) [DecidableEq I] [Fintype I] {m : ℕ}

structure Ready (I : Type*) [Fintype I] (n M N z : ℕ) (S : Band) : Prop where
  outside : Outside n.factorial S.support
  count : S.support.card ≤ 2^(M^2)
  depth : z^(4*Fintype.card (Vertex I)+1) ≤ N
  retains : (∑ p, log (S.num p)/(S.num p : ℝ)) ≤ log z / 2

/-- Uniform box bound for boundedly many directions and an arbitrary residue sieve. -/
theorem control (hm : 2*exponent (Vertex I) ≤ m) {ε : ℝ} (he : 0 < ε) :
    ∃ z₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ M : ℕ in atTop,
    ∀ (N : ℕ) [NeZero N] (z : ℕ), z₀ ≤ z → ∀ S : Band, Ready I n M N z S →
    ∀ A : I → Label M m → ℕ, Frame S n.factorial N A → ∀ t : S.Space,
      volume (shifts N A) (S.tilt t z-1) ≤ ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  let δ := ε / budget (Vertex I)
  have hp : 0 < δ := div_pos he (budget_pos _)
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨z₀,hz₀,c⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (lim.eventually (eventually_ge_atTop (4/δ)))).exists
  refine ⟨z₀,?_⟩
  filter_upwards [sites exponent_pos hm hp,eventually_ge_atTop 1,
    lim.eventually (eventually_ge_atTop (48*price (Vertex I)/min δ 1))] with n a hn b
  have hd : drift (Vertex I) n ≤ min δ 1 := by
    have h := (div_le_iff₀ (lt_min hp zero_lt_one)).mp b
    rw [drift,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    exact h.trans_eq (mul_comm _ _)
  filter_upwards [a,eventually_ge_atTop (m+1)] with M ha hl
  let : Nonempty (Label M m) := label_exists hl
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
end Linnik2.Cubes

end

/- WheelAPSet -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]

def wheel (B : ℕ) := 2*(2^B-1)

lemma wheel_pos (h : 0 < B) : 0 < wheel B :=
  Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) h.ne'))

def band (B y : ℕ) : Band :=
  ⟨(primes y).filter (fun q => ¬q ∣ wheel B),fun _ hp =>
    (in_primes.mp (mem_filter.mp hp).1).1⟩

lemma band_out (B y : ℕ) : Outside B (band B y).support := by
  intro q hq
  obtain ⟨a,b⟩ := mem_filter.mp hq
  have t := (in_primes.mp a).1
  refine ⟨t,lt_of_le_of_ne t.two_le ?_,fun g => b (dvd_mul_of_dvd_right g _)⟩
  rintro rfl
  exact b (dvd_mul_right _ _)

lemma top (p : (band B y).Idx) : (band B y).num p ≤ y := by
  have e := (in_primes.mp (mem_filter.mp p.property).1).2
  exact_mod_cast e

lemma band_count (B y : ℕ) : (band B y).support.card ≤ y := by
  have sub : (band B y).support ⊆ Ioc 0 y := fun p hp =>
    mem_Ioc.mpr ⟨((band B y).valid _ hp).pos,top (B:=B) (y:=y) ⟨p,hp⟩⟩
  simpa using card_le_card sub

lemma factor_clear (p : (band B y).Idx) : ¬ (band B y).num p ∣ wheel B :=
  (mem_filter.mp p.property).2


end
end Linnik2.Cubes.AP

end

/- WheelAPLevel -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]

def depth (I : Type*) [Fintype I] := 4*(4*Fintype.card (Vertex I)+1)

lemma bill (B : ℕ) (hy : 1 < y) (hl : log 4 + 4 ≤ log y) :
    (∑ p, log ((band B y).num p)/((band B y).num p:ℝ)) ≤ log (↑(y^4:ℕ):ℝ)/2 := by
  rw [(band B y).bill_id,Nat.cast_pow,log_pow,Nat.cast_ofNat]
  have sub : (band B y).support ⊆ primes y := filter_subset _ _
  apply le_trans _ ((log_sum (by exact_mod_cast hy.le : (1:ℝ) ≤ y)).trans
    (by linarith only [hl] : log y + (log 4 + 4) ≤ _))
  exact sum_le_sum_of_subset_of_nonneg sub fun p _ _ => div_nonneg (log_natCast_nonneg _) (by positivity)

omit [NeZero N] [DecidableEq I] in
lemma ready (hy : 1 < y) (hl : log 4 + 4 ≤ log y) (hr : 2*N ≤ 2^(M^2))
    (hd : y^depth I ≤ N) (n : ℕ) :
    Ready I n M N (y^4) (band n.factorial y) := by
  have e : depth I ≠ 0 := by unfold depth; positivity
  have g := (Nat.le_self_pow e y).trans hd
  refine ⟨band_out _ _,(band_count _ _).trans (g.trans (by omega)),?_,bill _ hy hl⟩
  rwa [←pow_mul]

lemma level (z₀ : ℕ) :
    ∀ᶠ y : ℕ in atTop, 1 < y ∧ z₀ ≤ y^4 ∧ log 4 + 4 ≤ log y := by
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop z₀,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (log 4 + 4))] with y hy hz hl
  exact ⟨hy,hz.trans (Nat.le_self_pow (by decide) y),hl⟩


end
end Linnik2.Cubes.AP

end

/- WheelAPEuler -/
section
namespace Linnik2.Cubes.AP
open Sieve Sieve.Shell GridCS Finset Wheel Function Real Filter
open scoped BigOperators
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]

def residueMass (B : ℕ) := Sieve.Shell.euler (wheel B).primeFactors

lemma residue_ge (B : ℕ) : 1 ≤ residueMass B :=
  one_le_prod₀ fun _ hp => (factor_bounds (Nat.prime_of_mem_primeFactors hp).two_le).1

lemma euler_band (h : 0 < B) (g : wheel B ≤ y) :
    Sieve.Shell.euler (primes y) = residueMass B * ∏ p, (band B y).muler p := by
  have e : (primes y).filter (fun p => p ∣ wheel B) = (wheel B).primeFactors := by
    ext q
    rw [mem_filter,in_primes,Nat.mem_primeFactors]
    constructor
    · exact fun x => ⟨x.1.1,x.2,(wheel_pos h).ne'⟩
    exact fun x => ⟨⟨x.1,Nat.cast_le.mpr ((Nat.le_of_dvd (wheel_pos h) x.2.1).trans g)⟩,x.2.1⟩
  rw [(band B y).euler_id,residueMass,←e]
  exact (prod_filter_mul_prod_filter_not (primes y) (fun p => p ∣ wheel B) factor).symm

lemma product_floor (h : 0 < B) (g : wheel B ≤ y) (hy : 1 < y)
    (hl : log 4 + 4 ≤ log y) :
    Sieve.Shell.euler (primes y) / 2 ≤ residueMass B *
      mass (Rings (band B y).num) (band B y).muler (divisors (band B y).num (y^4)) := by
  rw [euler_band h g,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (retain (band B y).law
    (one_lt_pow₀ hy (by decide)) (bill B hy hl)) (zero_le_one.trans (residue_ge B))


end
end Linnik2.Cubes.AP

end

/- MassHarmonic -/
section
namespace Linnik2.Skew.Band
open Finset Real Filter
open scoped Topology

noncomputable section

/-- Unrestricted harmonic mass of the squarefree sieve moduli. -/
def mu (n : ℕ) : ℝ := if Squarefree n then 1 / (n.totient:ℝ) else 0

lemma mu_nonneg (n : ℕ) : 0 ≤ mu n := by
  unfold mu
  split <;> positivity

def mass (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, mu n

lemma mass_eq (x : ℝ) : mass x = TZPS.sqfHarmonic 1 ⌊x⌋₊ := by
  simp [mass,mu,TZPS.sqfHarmonic,sum_filter]

theorem mass_asymptotic :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x : ℝ}, 1 ≤ x → |mass x - log x| ≤ C := by
  obtain ⟨C,hC,hh⟩ := TZPS.sqfHarmonic_approx (W:=1) le_rfl
  refine ⟨C+1,by linarith,?_⟩
  intro x hx
  have hf : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr hx)
  have hp : x ≤ 2*(⌊x⌋₊:ℝ) := by linarith only [hf,Nat.lt_floor_add_one x]
  have hu := log_le_log (zero_lt_one.trans_le hf) (Nat.floor_le (zero_le_one.trans hx))
  have hl := log_le_log (zero_lt_one.trans_le hx) hp
  rw [log_mul (by norm_num) (by positivity)] at hl
  have h := hh _ (Nat.floor_pos.mpr hx)
  rw [Nat.totient_one,Nat.cast_one,div_one,one_mul] at h
  rw [mass_eq,abs_le]
  constructor <;> linarith [abs_le.mp h,log_two_lt_d9]

theorem mu_mul {m n : ℕ} (h : m.Coprime n) : mu (m*n) = mu m * mu n := by
  unfold mu
  rw [Nat.totient_mul h,Nat.cast_mul]
  by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;>
    simp [Nat.squarefree_mul h,hm,hn]
  exact mul_comm _ _

lemma mu_prime {p : ℕ} (hp : p.Prime) : mu p = 1 / ((p:ℝ)-1) := by
  rw [mu,ite_eq_left hp.squarefree,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]


end
end Linnik2.Skew.Band

end
