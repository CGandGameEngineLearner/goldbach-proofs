import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace GJ
open Polynomial Finset
noncomputable section

def energy (P : ℤ[X]) : ℝ := ∑ i ∈ Finset.range (P.natDegree+1), (P.coeff i : ℝ)^2
def enc (S : Finset ℕ) : ℤ[X] := ∑ j ∈ S, (Polynomial.X : ℤ[X])^j
def hits (S : Finset ℕ) (d : ℕ) := (S.filter fun x => x+d ∈ S).card

def complexity (P : ℤ[X]) : Prop :=
  ∃ k : ℕ, ∃ F : Finset ℤ[X], F.card ≤ 2^(k+1) ∧
    (∀ Q : ℤ[X], Q * Q.reverse = P * P.reverse → Q ∈ F) ∧
    ∀ A : ℤ[X], A ≠ 0 →
      (5/4:ℝ)^k * (A.leadingCoeff:ℝ)^2 ≤ energy (A*P)

end
end GJ

namespace GJ
noncomputable section
open Polynomial Finset

theorem enc_coeff (S : Finset ℕ) (i : ℕ) :
    (enc S).coeff i = if i ∈ S then 1 else 0 := by
  simp only [enc, finsetSum_coeff, coeff_X_pow, sum_ite_eq]

theorem enc_injective : Function.Injective enc := by
  intro S T h
  ext i
  have he := congrArg (fun p : ℤ[X] => p.coeff i) h
  simp only [enc_coeff] at he
  constructor <;> intro hj <;> by_contra hn <;> simp [hj,hn] at he

private theorem enc_member_le {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    i ≤ (enc S).natDegree := by
  by_contra h
  have ht := coeff_eq_zero_of_natDegree_lt (not_le.mp h)
  rw [enc_coeff, ite_eq_left hi] at ht
  exact one_ne_zero ht

theorem enc_energy (S : Finset ℕ) : energy (enc S) = (S.card:ℝ) := by
  have h : S ⊆ range ((enc S).natDegree + 1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (enc_member_le hi))
  unfold energy
  rw [← sum_subset h]
  · simp only [enc_coeff]
    calc
      _ = ∑ _i ∈ S, (1:ℝ) := sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  · intro i _ hi
    simp [enc_coeff,hi]

theorem enc_deg {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 n) :
    (enc S).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  exact (enc_coeff S j).trans (ite_eq_right fun h => (not_le.mpr hj) (mem_Icc.mp (hs h)).2)

private theorem rev_sum (S : Finset ℕ) :
    (enc S).reverse = ∑ i ∈ S, (X : ℤ[X])^((enc S).natDegree-i) := by
  ext j
  rw [coeff_reverse]
  conv_lhs => arg 1; unfold enc
  rw [finsetSum_coeff,finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  have h : revAt (enc S).natDegree j = i ↔ j = (enc S).natDegree-i := by
    rw [← revAt_le (enc_member_le hi)]
    exact ⟨fun he => by rw [← he,revAt_invol], fun he => by rw [he,revAt_invol]⟩
  simp only [coeff_X_pow,h]

private theorem corr_high (S : Finset ℕ) (j : ℕ) (hj : (enc S).natDegree ≤ j) :
    (enc S * (enc S).reverse).coeff j = (hits S (j-(enc S).natDegree) : ℤ) := by
  rw [rev_sum, mul_sum, finsetSum_coeff, hits, ← sum_boole]
  apply sum_congr rfl
  intro i hi
  have h := enc_member_le hi
  rw [coeff_mul_X_pow', ite_eq_left (by omega), enc_coeff,
    show j - ((enc S).natDegree - i) = i + (j - (enc S).natDegree) by omega]

private theorem corr_low (S : Finset ℕ) (j : ℕ) (hj : j ≤ (enc S).natDegree) :
    (enc S * (enc S).reverse).coeff j = (hits S ((enc S).natDegree-j) : ℤ) := by
  change (((∑ i ∈ S, (X : ℤ[X])^i) * (enc S).reverse).coeff j) = _
  rw [sum_mul, finsetSum_coeff, hits, ← sum_boole]
  apply sum_congr rfl
  intro i _
  rw [coeff_X_pow_mul']
  by_cases h : i ≤ j
  · rw [ite_eq_left h, coeff_reverse, revAt_le (by omega), enc_coeff,
      show (enc S).natDegree - (j-i) = i + ((enc S).natDegree-j) by omega]
  · have hnot : i + ((enc S).natDegree-j) ∉ S := fun hi => by
      have h' := enc_member_le hi
      omega
    rw [ite_eq_right h,ite_eq_right hnot]

private theorem no_far_hits {n d : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 n)
    (h : n < d) : hits S d = 0 := by
  unfold hits
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have h' := (mem_Icc.mp (hs (mem_filter.mp hx).2)).2
  omega

theorem enc_corr {n : ℕ} {S T : Finset ℕ} (hs : S ⊆ Finset.Icc 1 n)
    (ht : T ⊆ Finset.Icc 1 n) (hc : S.card = T.card)
    (hd : (enc S).natDegree = (enc T).natDegree)
    (hf : ∀ d ∈ Finset.Icc 1 n, hits S d = hits T d) :
    enc S * (enc S).reverse = enc T * (enc T).reverse := by
  have hall (d : ℕ) : hits S d = hits T d := by
    by_cases h : d = 0
    · subst d
      simpa [hits] using hc
    by_cases h' : n < d
    · rw [no_far_hits hs h',no_far_hits ht h']
    · exact hf d (mem_Icc.mpr ⟨by omega,by omega⟩)
  ext j
  rcases le_total (enc S).natDegree j with h | h
  · rw [corr_high S j h,corr_high T j (by omega),hd,hall]
  · rw [corr_low S j h,corr_low T j (by omega),hd,hall]

end
end GJ

namespace GJ
open Polynomial Finset
noncomputable section

theorem energy_lead (P : ℤ[X]) : (P.leadingCoeff : ℝ)^2 ≤ energy P := by
  rw [energy, ← coeff_natDegree]
  exact single_le_sum (f := fun i => (P.coeff i : ℝ)^2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_self _))

private theorem energy_eq_coeff {P : ℤ[X]} {N : ℕ} (h : P.natDegree ≤ N) :
    energy P = ((P * P.reflect N).coeff N : ℝ) := by
  rw [energy, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Int.cast_sum]
  refine (sum_subset (range_mono (Nat.succ_le_succ h)) ?_).trans ?_
  · intro i _ hi
    rw [coeff_eq_zero_of_natDegree_lt (by simp only [mem_range] at hi; omega)]
    simp
  · refine sum_congr rfl fun i hi => ?_
    rw [coeff_reflect, ← revAt_le (mem_range_succ_iff.mp hi), revAt_invol, Int.cast_mul, sq]

private theorem energy_mul_reverse (A R : ℤ[X]) :
    energy (A*R.reverse) = energy (A*R) := by
  have hm : (A*R.reverse).natDegree ≤ A.natDegree + R.natDegree :=
    (natDegree_mul_le).trans (Nat.add_le_add_left R.reverse_natDegree_le _)
  rw [energy_eq_coeff hm, energy_eq_coeff (P := A*R) (N := A.natDegree + R.natDegree)
    natDegree_mul_le, reflect_mul A R.reverse le_rfl R.reverse_natDegree_le,
    reflect_mul A R le_rfl le_rfl, reverse, reflect_reflect]
  congr 2
  ring_nf

theorem parallelogram (A R : ℤ[X]) (hR : R.coeff 0 ≠ 0) :
    energy (A*(R+R.reverse)) + energy (A*(R-R.reverse)) = 4 * energy (A*R) := by
  have hr : R.reverse.natDegree = R.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hR), Nat.sub_zero]
  let N := A.natDegree + R.natDegree
  have h : (A*R).natDegree ≤ N := natDegree_mul_le
  have g : (A*R.reverse).natDegree ≤ N :=
    natDegree_mul_le.trans (Nat.add_le_add_left hr.le _)
  have hp := natDegree_add_le_of_degree_le h g
  have hm := (natDegree_sub_le _ _).trans (max_le h g)
  rw [mul_add, mul_sub, energy_eq_coeff hp, energy_eq_coeff hm, reflect_add, reflect_sub,
    ← Int.cast_add]
  have e : (A*R+A*R.reverse) * ((A*R).reflect N + (A*R.reverse).reflect N) +
      (A*R-A*R.reverse) * ((A*R).reflect N - (A*R.reverse).reflect N) =
      (A*R * (A*R).reflect N + A*R * (A*R).reflect N) +
      (A*R.reverse * (A*R.reverse).reflect N + A*R.reverse * (A*R.reverse).reflect N) := by
    ring_nf
  rw [← coeff_add, e]
  simp only [coeff_add, Int.cast_add]
  rw [← energy_eq_coeff h, ← energy_eq_coeff g, energy_mul_reverse]
  ring_nf

private theorem int_lead_one {P : ℤ[X]} (h : P ≠ 0) : (1:ℝ) ≤ (P.leadingCoeff:ℝ)^2 := by
  have hh := leadingCoeff_ne_zero.mpr h
  have h' : (1:ℤ) ≤ P.leadingCoeff ^ 2 := by
    rcases show P.leadingCoeff ≤ -1 ∨ 1 ≤ P.leadingCoeff by omega with hc | hc <;> nlinarith
  exact_mod_cast h'

private theorem int_lead_four {P : ℤ[X]} {n : ℕ} (hd : P.natDegree ≤ n)
    (h : P.coeff n ≤ -2 ∨ 2 ≤ P.coeff n) : (4:ℝ) ≤ (P.leadingCoeff:ℝ)^2 := by
  have e : P.natDegree = n := hd.antisymm (le_natDegree_of_ne_zero (by omega))
  rw [← e, coeff_natDegree] at h
  have h' : (4:ℤ) ≤ P.leadingCoeff ^ 2 := by rcases h with h|h <;> nlinarith
  exact_mod_cast h'

theorem lead_pair (R : ℤ[X]) (hR : R.coeff 0 ≠ 0) (h1 : R.reverse ≠ R)
    (h2 : R.reverse ≠ -R) :
    (5:ℝ) ≤ ((R+R.reverse).leadingCoeff:ℝ)^2 + ((R-R.reverse).leadingCoeff:ℝ)^2 := by
  have hn : R ≠ 0 := by intro h; simp [h] at hR
  have hl := leadingCoeff_ne_zero.mpr hn
  have he : R.reverse.coeff R.natDegree = R.coeff 0 := by
    rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
  have h : ((R+R.reverse).coeff R.natDegree ≤ -2 ∨ 2 ≤ (R+R.reverse).coeff R.natDegree) ∨
      ((R-R.reverse).coeff R.natDegree ≤ -2 ∨ 2 ≤ (R-R.reverse).coeff R.natDegree) := by
    rw [coeff_add, coeff_sub, he, coeff_natDegree]
    omega
  rcases h with h | h
  · have ha := int_lead_four (natDegree_add_le_of_degree_le le_rfl R.reverse_natDegree_le) h
    have hb := int_lead_one (P := R-R.reverse) (sub_ne_zero.mpr h1.symm)
    linarith
  · have ha := int_lead_one (P := R+R.reverse) (by
      intro e
      exact h2 (eq_neg_of_add_eq_zero_right e))
    have hb := int_lead_four ((natDegree_sub_le _ _).trans (max_le le_rfl R.reverse_natDegree_le)) h
    linarith

end
end GJ

namespace GJ
open Polynomial Finset
noncomputable section

private theorem nonzero_correl {P Q : ℤ[X]} (hp : P ≠ 0)
    (he : Q * Q.reverse = P * P.reverse) : Q ≠ 0 := by
  intro h
  exact mul_ne_zero hp (mt reverse_eq_zero.mp hp) (he.symm.trans (by rw [h, zero_mul]))

private theorem reverse_back {R : ℤ[X]} (hr : R.coeff 0 ≠ 0) :
    R.reverse.reverse = R := by
  have hd : R.reverse.natDegree = R.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hr), Nat.sub_zero]
  change reflect R.reverse.natDegree (reflect R.natDegree R) = R
  rw [hd, reflect_reflect]

private theorem reverse_factor {R Q : ℤ[X]} (hd : R ∣ Q.reverse) :
    R.reverse ∣ Q := by
  have h : R.reverse ∣ Q.reverse.reverse := by
    obtain ⟨T, ht⟩ := hd
    exact ⟨T.reverse, by rw [ht, reverse_mul_of_domain]⟩
  apply dvd_trans h
  refine ⟨X ^ Q.natTrailingDegree, ?_⟩
  have eq := reflect_mul Q.reverse 1 le_rfl
    (show (1 : ℤ[X]).natDegree ≤ Q.natTrailingDegree by simp)
  rw [mul_one, ← natDegree_eq_reverse_natDegree_add_natTrailingDegree, reflect_one] at eq
  exact (reflect_reflect (N := Q.natDegree) (p := Q)).symm.trans eq

private theorem factor_remove {R B Q : ℤ[X]} (hr : R ≠ 0) (hd : R ∣ Q)
    (he : Q * Q.reverse = R * B * (R * B).reverse) :
    ∃ T : ℤ[X], Q = R * T ∧ T * T.reverse = B * B.reverse := by
  obtain ⟨T, rfl⟩ := hd
  refine ⟨T, rfl, ?_⟩
  rw [reverse_mul_of_domain, reverse_mul_of_domain] at he
  apply mul_left_cancel₀ (mul_ne_zero hr (mt reverse_eq_zero.mp hr))
  calc
    R * R.reverse * (T * T.reverse) = R * T * (R.reverse * T.reverse) := by ac_rfl
    _ = R * B * (R.reverse * B.reverse) := he
    _ = R * R.reverse * (B * B.reverse) := by ac_rfl

private theorem no_flip {R B : ℤ[X]} (hr : Prime R) (hb : B ≠ 0)
    (hf : R.coeff 0 = 0 ∨ R.reverse = R ∨ R.reverse = -R)
    {Q : ℤ[X]} (he : Q * Q.reverse = R * B * (R * B).reverse) : R ∣ Q := by
  have hd : R ∣ Q * Q.reverse := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right R B) _
  rcases hr.dvd_mul.mp hd with h | h
  · exact h
  rcases hf with hh | hh | hh
  · have hq := nonzero_correl (mul_ne_zero hr.ne_zero hb) he
    obtain ⟨T, ht⟩ := h
    have heq := congrArg (fun P : ℤ[X] => P.coeff 0) ht
    simp only [coeff_zero_reverse, mul_coeff_zero, hh, zero_mul] at heq
    exact (leadingCoeff_ne_zero.mpr hq heq).elim
  · simpa only [hh] using reverse_factor h
  · simpa only [hh, neg_dvd] using reverse_factor h

private theorem energy_scale (A R : ℤ[X]) (hr : R ≠ 0) :
    (A.leadingCoeff : ℝ)^2 ≤ ((A*R).leadingCoeff : ℝ)^2 := by
  have hn := leadingCoeff_ne_zero.mpr hr
  have h : (1:ℤ) ≤ R.leadingCoeff ^ 2 := by
    rcases show R.leadingCoeff ≤ -1 ∨ 1 ≤ R.leadingCoeff by omega with h | h <;> nlinarith
  rw [leadingCoeff_mul, Int.cast_mul, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast h)

private theorem plain_factor {B R : ℤ[X]} (hr : Prime R) (hb : B ≠ 0)
    (hf : R.coeff 0 = 0 ∨ R.reverse = R ∨ R.reverse = -R)
    (ih : complexity B) : complexity (R*B) := by
  classical
  obtain ⟨k, F, hk, hmem, he⟩ := ih
  refine ⟨k, F.image (R * ·), card_image_le.trans hk, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨T, ht, heq⟩ := factor_remove hr.ne_zero (no_flip hr hb hf hQ) hQ
    exact mem_image.mpr ⟨T, hmem T heq, ht.symm⟩
  · intro A hA
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (energy_scale A R hr.ne_zero) (by positivity))
      (he _ (mul_ne_zero hA hr.ne_zero))

private theorem unit_complexity {P : ℤ[X]} (hp : IsUnit P) : complexity P := by
  classical
  have h0 := natDegree_eq_zero_of_isUnit hp
  refine ⟨0, {P, -P}, card_le_two, ?_, ?_⟩
  · intro Q hQ
    have hn := nonzero_correl hp.ne_zero hQ
    have hd := congrArg natDegree hQ
    rw [natDegree_mul hn (mt reverse_eq_zero.mp hn),
      natDegree_mul hp.ne_zero (mt reverse_eq_zero.mp hp.ne_zero), h0] at hd
    have hp' := P.reverse_natDegree_le
    have hq : Q.natDegree = 0 := by omega
    have fixed (R : ℤ[X]) (hr : R.natDegree = 0) : R.reverse = R := by
      rw [eq_C_of_natDegree_eq_zero hr, reverse_C]
    rw [fixed Q hq, fixed P h0, ← sq, ← sq] at hQ
    simpa only [mem_insert, mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp hQ
  · intro A _
    rw [pow_zero, one_mul]
    exact (energy_scale A P hp.ne_zero).trans (energy_lead _)

private theorem flipped_energy (k : ℕ) (R B : ℤ[X])
    (hr : R.coeff 0 ≠ 0) (h₁ : R.reverse ≠ R) (h₂ : R.reverse ≠ -R)
    (ih : ∀ A : ℤ[X], A ≠ 0 → (5/4:ℝ)^k * (A.leadingCoeff:ℝ)^2 ≤ energy (A*B))
    (A : ℤ[X]) (hA : A ≠ 0) :
    (5/4:ℝ)^(k+1) * (A.leadingCoeff:ℝ)^2 ≤ energy (A*(R*B)) := by
  have hplus : R + R.reverse ≠ 0 := fun e => h₂ (eq_neg_of_add_eq_zero_right e)
  have hminus : R - R.reverse ≠ 0 := sub_ne_zero.mpr h₁.symm
  have h (U : ℤ[X]) (hU : U ≠ 0) :
      (5/4:ℝ)^k * (A.leadingCoeff:ℝ)^2 * (U.leadingCoeff:ℝ)^2 ≤ energy (A*B*U) := by
    have e := ih _ (mul_ne_zero hA hU)
    rw [leadingCoeff_mul, Int.cast_mul, mul_pow, ← mul_assoc,
      show A * U * B = A * B * U by ac_rfl] at e
    exact e
  have pair := mul_le_mul_of_nonneg_left (lead_pair R hr h₁ h₂)
    (show 0 ≤ (5/4:ℝ)^k * (A.leadingCoeff:ℝ)^2 by positivity)
  rw [mul_add] at pair
  have sum := pair.trans (add_le_add (h _ hplus) (h _ hminus))
  rw [parallelogram (A*B) R hr, show A*B*R = A*(R*B) by ac_rfl] at sum
  rw [pow_succ]
  linarith only [sum]

private theorem flipped_factor {B R : ℤ[X]} (hr : Prime R)
    (hc : R.coeff 0 ≠ 0) (h₁ : R.reverse ≠ R) (h₂ : R.reverse ≠ -R)
    (ih : complexity B) : complexity (R*B) := by
  classical
  obtain ⟨k, F, hk, hmem, he⟩ := ih
  refine ⟨k+1, F.image (R * ·) ∪ F.image (R.reverse * ·), ?_, ?_,
    flipped_energy k R B hc h₁ h₂ he⟩
  · apply (card_union_le _ _).trans
    rw [pow_succ _ (k+1), mul_two]
    exact add_le_add (card_image_le.trans hk) (card_image_le.trans hk)
  · intro Q hQ
    have hd : R ∣ Q * Q.reverse := by rw [hQ]; exact dvd_mul_of_dvd_left (dvd_mul_right R B) _
    rcases hr.dvd_mul.mp hd with h | h
    · obtain ⟨T, ht, heq⟩ := factor_remove hr.ne_zero h hQ
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨T, hmem T heq, ht.symm⟩))
    · have heq : Q * Q.reverse = R.reverse * B * (R.reverse * B).reverse := by
        rw [hQ, reverse_mul_of_domain, reverse_mul_of_domain, reverse_back hc]
        ac_rfl
      obtain ⟨T, ht, ht'⟩ :=
        factor_remove (mt reverse_eq_zero.mp hr.ne_zero) (reverse_factor h) heq
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨T, hmem T ht', ht.symm⟩))

theorem complexity_all (P : ℤ[X]) : P ≠ 0 → complexity P := by
  refine UniqueFactorizationMonoid.induction_on_prime
    (P := fun Q : ℤ[X] => Q ≠ 0 → complexity Q) P ?_ ?_ ?_
  · intro h
    exact (h rfl).elim
  · intro Q h _
    exact unit_complexity h
  · intro B R hb hr ih _
    by_cases h : R.coeff 0 = 0 ∨ R.reverse = R ∨ R.reverse = -R
    · exact plain_factor hr hb h (ih hb)
    · exact flipped_factor hr (fun e => h (.inl e)) (fun e => h (.inr (.inl e)))
        (fun e => h (.inr (.inr e))) (ih hb)

end
end GJ

namespace GJ
open Polynomial Finset

theorem count_all (hcpx : ∀ P : ℤ[X], P ≠ 0 → complexity P)
    (hinj : Function.Injective enc) (he : ∀ S : Finset ℕ, energy (enc S) = (S.card:ℝ))
    (hdeg : ∀ {n : ℕ} {S : Finset ℕ}, S ⊆ Finset.Icc 1 n → (enc S).natDegree ≤ n)
    (hcorr : ∀ {n : ℕ} {S T : Finset ℕ}, S ⊆ Finset.Icc 1 n → T ⊆ Finset.Icc 1 n →
      S.card = T.card → (enc S).natDegree = (enc T).natDegree →
      (∀ d ∈ Finset.Icc 1 n, hits S d = hits T d) →
      enc S*(enc S).reverse = enc T*(enc T).reverse)
    {n : ℕ} (F : Finset (Finset ℕ)) (hs : ∀ S ∈ F, S ⊆ Finset.Icc 1 n)
    (hf : ∀ S ∈ F, ∀ T ∈ F, ∀ d ∈ Finset.Icc 1 n, hits S d = hits T d) :
    (F.card:ℝ) ≤ 2 * ((n:ℝ)+1)^6 := by
  classical
  let key := fun S : Finset ℕ => (S.card,(enc S).natDegree)
  let keys := range (n+1) ×ˢ range (n+1)
  have hc (S : Finset ℕ) (hS : S ∈ F) : S.card ≤ n := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card (hs S hS)
  have hmap : Set.MapsTo key (F : Set (Finset ℕ)) (keys : Set (ℕ × ℕ)) := by
    intro S hS
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hc S hS)),
      mem_range.mpr (Nat.lt_succ_of_le (hdeg (hs S hS)))⟩
  have hb (j : ℕ × ℕ) :
      ((F.filter fun S => key S = j).card : ℝ) ≤ 2 * ((n:ℝ)+1)^4 := by
    let D := F.filter fun S => key S = j
    change (D.card:ℝ) ≤ _
    by_cases hD : D.Nonempty
    · obtain ⟨S, hS⟩ := hD
      obtain ⟨hsF, hskey⟩ := mem_filter.mp hS
      have hj (T : Finset ℕ) (ht : T ∈ D) :
          T.card = S.card ∧ (enc T).natDegree = (enc S).natDegree := by
        have hij : key T = key S := (mem_filter.mp ht).2.trans hskey.symm
        exact Prod.mk.inj hij
      by_cases hzero : enc S = 0
      · have hempty : S = ∅ := hinj (by simpa [enc] using hzero)
        have heD (T : Finset ℕ) (ht : T ∈ D) : T = ∅ :=
          card_eq_zero.mp (by rw [(hj T ht).1, hempty, card_empty])
        have hone : D.card ≤ 1 := card_le_one.mpr fun T ht R hr =>
          (heD T ht).trans (heD R hr).symm
        have hc1 : (D.card : ℝ) ≤ 1 := by exact_mod_cast hone
        have hpow := one_le_pow₀ (show (1:ℝ) ≤ n+1 by simp) (n := 4)
        linarith
      obtain ⟨k,L,hL,hmem,hbound⟩ := hcpx (enc S) hzero
      have hcard : D.card ≤ 2^(k+1) := by
        apply le_trans _ hL
        refine card_le_card_of_injOn enc ?_ hinj.injOn
        intro T ht
        have htf := (mem_filter.mp ht).1
        exact hmem (enc T) (hcorr (hs T htf) (hs S hsF) (hj T ht).1
          (hj T ht).2 (hf T htf S hsF))
      have hh : (5/4:ℝ)^k ≤ (S.card:ℝ) := by
        simpa only [leadingCoeff_one, Int.cast_one, one_pow, mul_one, one_mul, he] using
          hbound 1 one_ne_zero
      have hh' : (5/4:ℝ)^k ≤ (n:ℝ)+1 := by
        have hsle : (S.card:ℝ) ≤ n := by exact_mod_cast hc S hsF
        linarith
      calc
        _ ≤ (2:ℝ)^(k+1) := by exact_mod_cast hcard
        _ = 2 * (2:ℝ)^k := by rw [pow_succ, mul_comm]
        _ ≤ 2 * ((5/4:ℝ)^4)^k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
        _ = 2 * ((5/4:ℝ)^k)^4 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 k]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh' 4) (by norm_num)
    · rw [not_nonempty_iff_eq_empty.mp hD, card_empty, Nat.cast_zero]
      positivity
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ keys, 2 * ((n:ℝ)+1)^4 := sum_le_sum fun j _ => hb j
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      simp only [keys, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

end GJ

namespace GJ
open Real Filter

theorem eventual_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 * ((n:ℝ)+1)^6 ≤ (2:ℝ)^((n : ℝ) / (Real.log n) ^ ((5:ℝ) / 2 - ε)) := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (show (0:ℝ) < 1 by norm_num)).bound
    (show 0 < log 2 / 13 by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [ht.eventually (eventually_ge_atTop 2), ht.eventually
    (tendsto_log_atTop.eventually (eventually_ge_atTop 1)), ht.eventually h] with n hn hl hh
  have hn' : (2:ℝ) ≤ n := hn
  have hl' : 1 ≤ log n := hl
  have hpos : 0 < log n := zero_lt_one.trans_le hl'
  have hn0 : 0 < (n:ℝ) := by linarith
  have h4 : (log n)^4 ≤ log 2 / 13 * (n:ℝ) := by
    simpa only [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hpos.le 4),
      abs_of_nonneg hn0.le] using hh
  have hlog : log 2 ≤ log n := Real.log_le_log (by norm_num) hn'
  have hlog' : log ((n:ℝ)+1) ≤ log 2 + log n := by
    rw [← Real.log_mul (by norm_num) hn0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have h3 : log n ^ ((5:ℝ)/2-ε) ≤ log n ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl' (by push_cast; linarith)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_rpow (by norm_num),
      div_mul_eq_mul_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr
  calc
    _ ≤ 13 * log n * (log n ^ ((5:ℝ)/2-ε)) :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) (Real.rpow_nonneg hpos.le _)
    _ ≤ 13 * log n * log n ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 13 * log n ^ 4 := by ring
    _ ≤ _ := by linarith

end GJ

theorem Conjectures.TriangleLogSaving.Gj09 : (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let A := I.filter Nat.Prime
let B := I.filter fun x => (n-x).Prime
let U := I.filter fun x => Real.sqrt L < Real.log (n-x).minFac
let m := (Finset.range (n+1)).sup fun j : ℕ =>
   if (2:ℝ)^j ≤ (n:ℝ)/(8*Real.sqrt L) then (2:ℕ)^j else 0
let E := A.filter fun x => x ∈ U ∧ x ∉ B ∧
  (∀ a ∈ A, a % m = x % m → a = x) ∧
  (∃ y ∈ B, x % (2*m)=y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs)
let groupAt := fun (x : ℕ) => insert x (B.filter fun y =>
    x % (2*m)=y % (2*m) ∧ n < 8*((x:ℤ)-(y:ℤ)).natAbs)
let V := E.biUnion groupAt
let R := fun (V : Finset ℕ) (d : ℕ) => (V.filter fun x => x+d ∈ V).card
∀ f : ℕ → ℕ,
 let family := I.powerset.filter fun S =>
   S \ V = B \ V ∧ (∀ d ∈ Finset.Icc 1 n, R S d = f d)
 (family.card:ℝ) ≤ (2:ℝ) ^ ((n:ℝ) / L^((5:ℝ)/2-ε))) := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := GJ.eventual_bound hε
  refine ⟨N, ?_⟩
  intro n hn _ _ L I A B U m E groupAt V R f family
  refine le_trans (GJ.count_all GJ.complexity_all GJ.enc_injective GJ.enc_energy
    GJ.enc_deg GJ.enc_corr family ?_ ?_) (hN n hn)
  · intro S hS
    simp only [family, Finset.mem_filter] at hS
    exact (Finset.mem_powerset.mp hS.1).trans (Finset.filter_subset _ _)
  · intro S hS T hT d hd
    simp only [family, Finset.mem_filter] at hS hT
    exact (hS.2.2 d hd).trans (hT.2.2 d hd).symm
