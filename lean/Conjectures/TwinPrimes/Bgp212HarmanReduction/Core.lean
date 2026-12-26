import Mathlib
import Conjectures.EmberEdisonNumberTheory.PrimeGap186Conditional.CorrelationEstimates

-- SPDX-License-Identifier: Apache-2.0

namespace Bgp212HarmanAux

open Finset

def AsympEq' (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y

def IsCoeff' (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l

def LocScale' (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N

def DConv' (α β : ℕ → ℂ) : ℕ → ℂ :=
  fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)

noncomputable def SumErr' (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
  (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
    (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n

def CopBelow' (a : ℕ) (x : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → Nat.Coprime a p

def IsSmooth' (c C : ℝ) (b : ℕ → ℝ) (m : ℕ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∃ ψ : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
    (∀ t : ℝ, ψ t ≠ 0 → t ∈ Set.Icc c C) ∧
    (∀ (j : ℕ) (t : ℝ), ‖iteratedDeriv j ψ t‖ ≤ b j * (Real.log N) ^ m j) ∧
    ∀ n : ℕ, α n = ψ ((n : ℝ) / N)

def HasSW' (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
      ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
        (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
      S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B

noncomputable def slack' : ℝ := 1 / 10 ^ 10

noncomputable def deltaQ : ℝ := 41 / 2500
noncomputable def epsQ : ℝ := 1 / 125
def nQ : ℕ := 1
noncomputable def AQ (i : Fin (nQ + 1)) : ℝ := (i.val : ℝ) * (53 / 200) - 1 / 125

noncomputable def gap212Cap' (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if m = 1 then 777 / 5000
  else if m = 2 then 794 / 5000
  else if m = 3 then 875 / 5000
  else if m = 4 then 917 / 5000
  else if m = 5 then 953 / 5000
  else if m = 6 then 983 / 5000
  else if m = 7 then 1016 / 5000
  else if m = 8 then 1042 / 5000
  else if m = 9 then 1063 / 5000
  else 1081 / 5000

noncomputable def BQ (_ : Fin nQ) (m : ℕ) : ℝ := gap212Cap' m

def Qgen' (x : ℝ) (j j' : Fin nQ) (m m' : ℕ) (ε₀ : ℝ) : Set ℕ :=
  {q | ∃ (e e' : ℕ) (f : Fin m → ℕ) (f' : Fin m' → ℕ),
    q = e * e' * (∏ i, f i) * (∏ i, f' i) ∧ 1 ≤ q ∧ (q : ℝ) ≤ x ∧
    ((∏ i, f i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * BQ j m) ∧
    ((∏ i, f' i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * BQ j' m') ∧
    ((e * ∏ i, f i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * (AQ j.succ - epsQ)) ∧
    ((e' * ∏ i, f' i : ℕ) : ℝ) ≤ x ^ ((1 - ε₀) * (AQ j'.succ + epsQ)) ∧
    (∀ r : ℕ, r.Prime → r ∣ e * e' → (r : ℝ) < x ^ deltaQ) ∧
    (∀ i, x ^ deltaQ ≤ (f i : ℝ)) ∧ (∀ i, x ^ deltaQ ≤ (f' i : ℝ))}

def Qstar' (x ε₀ : ℝ) : Set ℕ :=
  ⋃ j : Fin nQ, ⋃ j' : Fin nQ,
    ⋃ m ∈ Finset.Iic ⌊1 / deltaQ⌋₊, ⋃ m' ∈ Finset.Iic ⌊1 / deltaQ⌋₊, Qgen' x j j' m m' ε₀

noncomputable def qstarFinset (x ε₀ : ℝ) : Finset ℕ := by
  classical
  exact {q ∈ Finset.Icc 1 ⌊x⌋₊ | q ∈ Qstar' x ε₀}

noncomputable def qstarSqf (x ε₀ : ℝ) : Finset ℕ := by
  classical
  exact (qstarFinset x ε₀).filter Squarefree

lemma prod_ge_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma rpow_neg_zero_eq_one (a : ℝ) : Real.rpow a (-(0 : ℝ)) = 1 := by
  rw [neg_zero]
  exact Real.rpow_zero a

lemma qstarSqf_subset_rpow {x ε₀ : ℝ} (hx : 1 ≤ x) (hε₀ : 0 < ε₀) :
    qstarSqf x ε₀ ⊆ Finset.Icc 1 ⌊x ^ (3 / 5 : ℝ)⌋₊ := by
  classical
  intro q hq
  have hmem : q ∈ qstarFinset x ε₀ := (Finset.mem_filter.mp hq).1
  have hIcc : q ∈ Finset.Icc 1 ⌊x⌋₊ := (Finset.mem_filter.mp hmem).1
  have hQ : q ∈ Qstar' x ε₀ := (Finset.mem_filter.mp hmem).2
  simp only [Qstar', Set.mem_iUnion, exists_prop] at hQ
  obtain ⟨j, j', m, _, m', _, e, e', f, f', hqeq, _, _, _, _, h1, h2, _, _, _⟩ := hQ
  have hj0 : j.val = 0 := by
    have hlt := j.isLt
    dsimp only [nQ] at hlt
    omega
  have hj'0 : j'.val = 0 := by
    have hlt := j'.isLt
    dsimp only [nQ] at hlt
    omega
  have hAj : AQ j.succ - epsQ = 249 / 1000 := by
    simp only [AQ, epsQ, Fin.val_succ, hj0]; norm_num
  have hAj' : AQ j'.succ + epsQ = 265 / 1000 := by
    simp only [AQ, epsQ, Fin.val_succ, hj'0]; norm_num
  rw [hAj] at h1
  rw [hAj'] at h2
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hqmul : q = (e * ∏ i, f i) * (e' * ∏ i, f' i) := by rw [hqeq]; ring
  have hqle : (q : ℝ) ≤ x ^ (3 / 5 : ℝ) := by
    calc (q : ℝ)
        = ((e * ∏ i, f i : ℕ) : ℝ) * ((e' * ∏ i, f' i : ℕ) : ℝ) := by
          rw [hqmul]; push_cast; ring
      _ ≤ x ^ ((1 - ε₀) * (249 / 1000 : ℝ)) * x ^ ((1 - ε₀) * (265 / 1000 : ℝ)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((1 - ε₀) * (249 / 1000 : ℝ) + (1 - ε₀) * (265 / 1000 : ℝ)) :=
          (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (3 / 5 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hx
          linarith
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hIcc).1, Nat.le_floor hqle⟩

lemma coprime_of_coprimeBelow {a q : ℕ} {x : ℝ}
    (hq1 : 1 ≤ q) (hqx : (q : ℝ) ≤ x) (ha : CopBelow' a x) :
    Nat.Coprime a q := by
  by_contra hnc
  have hg : a.gcd q ≠ 1 := hnc
  have hp : (a.gcd q).minFac.Prime := Nat.minFac_prime hg
  have hpdvd : (a.gcd q).minFac ∣ a.gcd q := Nat.minFac_dvd _
  have hpa : (a.gcd q).minFac ∣ a := hpdvd.trans (Nat.gcd_dvd_left a q)
  have hpq : (a.gcd q).minFac ∣ q := hpdvd.trans (Nat.gcd_dvd_right a q)
  have hqpos : 0 < q := by omega
  have hple : (a.gcd q).minFac ≤ q := Nat.le_of_dvd hqpos hpq
  have hpx : ((a.gcd q).minFac : ℝ) ≤ x := (Nat.cast_le.mpr hple).trans hqx
  have hcop : Nat.Coprime a (a.gcd q).minFac := ha _ hp hpx
  have hd1 : (a.gcd q).minFac ∣ 1 := by
    have := Nat.dvd_gcd hpa (dvd_refl _)
    rwa [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one hd1

lemma qstarSqf_coprime {x ε₀ : ℝ} {a : ℕ} (hx : 0 ≤ x) (ha : CopBelow' a x) :
    ∀ q ∈ qstarSqf x ε₀, Nat.Coprime a q := by
  classical
  intro q hq
  have hIcc : q ∈ Finset.Icc 1 ⌊x⌋₊ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  exact coprime_of_coprimeBelow (Finset.mem_Icc.mp hIcc).1
    ((Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le hx)) ha

lemma finsum_mem_finsupp (f : ℕ →₀ ℂ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ᶠ n ∈ {n : ℕ | P n}, f n) = ∑ n ∈ f.support, if P n then f n else 0 := by
  rw [finsum_mem_def]
  have hsub : Function.support (Set.indicator {n : ℕ | P n} (fun n => f n)) ⊆ (f.support : Set ℕ) := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hn
    simp [Set.indicator_apply, h0]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Set.indicator_apply]

lemma sumErr_eq_fullDiscrepancy (f : ℕ →₀ ℂ) (d a : ℕ) :
    SumErr' (fun n => f n) d a = PrimeGap186.fullDiscrepancy f d a := by
  classical
  unfold SumErr' PrimeGap186.fullDiscrepancy PrimeGap186.progressionMass PrimeGap186.reducedMass
  rw [finsum_mem_finsupp f (fun n => n ≡ a [MOD d]),
      finsum_mem_finsupp f (fun n => Nat.Coprime n d),
      one_div_mul_eq_div]
  rfl

lemma sw_lhs_eq_fullDiscrepancy (f : ℕ →₀ ℂ) (q r a : ℕ) :
    (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, f n) -
      (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, f n =
    PrimeGap186.fullDiscrepancy (f.filter (fun n => Nat.Coprime n r)) q a := by
  classical
  rw [finsum_mem_finsupp f (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n r),
      finsum_mem_finsupp f (fun n => Nat.Coprime n (q * r)),
      one_div_mul_eq_div]
  unfold PrimeGap186.fullDiscrepancy PrimeGap186.progressionMass PrimeGap186.reducedMass
  rw [Finsupp.support_filter]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (if n % q = a % q ∧ Nat.Coprime n r then f n else 0) =
      if Nat.Coprime n r then
        if n % q = a % q then (f.filter (fun n => Nat.Coprime n r)) n else 0
      else 0
    by_cases hr : Nat.Coprime n r
    · have hflt : (f.filter (fun m => Nat.Coprime m r)) n = f n :=
        Finsupp.filter_apply_pos (fun m => Nat.Coprime m r) f hr
      rw [ite_eq_left_iff.mpr (fun h => absurd hr h), hflt]
      by_cases hm : n % q = a % q
      · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hm, hr⟩ h),
            ite_eq_left_iff.mpr (fun h => absurd hm h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hm),
            ite_eq_right_iff.mpr (fun h => absurd h hm)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hr),
          ite_eq_right_iff.mpr (fun h => absurd h.2 hr)]
  · congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hr : Nat.Coprime n r
    · have hflt : (f.filter (fun m => Nat.Coprime m r)) n = f n :=
        Finsupp.filter_apply_pos (fun m => Nat.Coprime m r) f hr
      rw [ite_eq_left_iff.mpr (fun h => absurd hr h), hflt]
      by_cases hq : Nat.Coprime n q
      · rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.coprime_mul_iff_right.mpr ⟨hq, hr⟩) h),
            ite_eq_left_iff.mpr (fun h => absurd hq h)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd (Nat.coprime_mul_iff_right.mp h).1 hq),
            ite_eq_right_iff.mpr (fun h => absurd h hq)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hr),
          ite_eq_right_iff.mpr (fun h => absurd (Nat.coprime_mul_iff_right.mp h).2 hr)]

lemma coeff_mul_eq_dconv (u v : MonoidAlgebra ℂ ℕ)
    (hu0 : u.coeff 0 = 0) (hv0 : v.coeff 0 = 0) (n : ℕ) :
    (u * v).coeff n = DConv' (fun k => u.coeff k) (fun k => v.coeff k) n := by
  unfold DConv'
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.divisors_zero, Finset.sum_empty]
    by_contra hne
    have hmem : (0 : ℕ) ∈ (u * v).coeff.support := Finsupp.mem_support_iff.mpr hne
    have hsub := MonoidAlgebra.support_coeff_mul_subset u v hmem
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_mul.mp hsub
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact Finsupp.mem_support_iff.mp ha hu0
    · exact Finsupp.mem_support_iff.mp hb hv0
  · rw [MonoidAlgebra.coeff_mul_antidiag u v n n.divisorsAntidiagonal
      (by simp [Nat.mem_divisorsAntidiagonal, hn])]
    exact Nat.sum_divisorsAntidiagonal (fun d k => u.coeff d * v.coeff k)

lemma exists_subset_sum_in_band {α : Type*} [DecidableEq α]
    (t : α → ℝ) (S₀ A : Finset α) (lo hi step : ℝ)
    (hdisj : Disjoint S₀ A)
    (hstep0 : 0 ≤ step)
    (hstep : step ≤ hi - lo)
    (hA : ∀ a ∈ A, 0 ≤ t a ∧ t a ≤ step)
    (hlo : ∑ i ∈ S₀, t i < lo)
    (hhi : hi < ∑ i ∈ S₀ ∪ A, t i) :
    ∃ T : Finset α, T ⊆ A ∧ lo ≤ ∑ i ∈ S₀ ∪ T, t i ∧ ∑ i ∈ S₀ ∪ T, t i ≤ hi := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.union_empty] at hhi
    linarith
  | @insert a B ha ih =>
    have hdisjB : Disjoint S₀ B := Disjoint.mono_right (Finset.subset_insert a B) hdisj
    have haS0 : a ∉ S₀ := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a B)
    have haUB : a ∉ S₀ ∪ B := by simp [haS0, ha]
    have hsum_ins : ∑ i ∈ S₀ ∪ insert a B, t i = t a + ∑ i ∈ S₀ ∪ B, t i := by
      rw [Finset.union_insert, Finset.sum_insert haUB]
    have hta := hA a (Finset.mem_insert_self a B)
    by_cases hgt : hi < ∑ i ∈ S₀ ∪ B, t i
    · obtain ⟨T, hTB, h1, h2⟩ := ih hdisjB (fun b hb => hA b (Finset.mem_insert_of_mem hb)) hgt
      exact ⟨T, hTB.trans (Finset.subset_insert a B), h1, h2⟩
    · by_cases hge : lo ≤ ∑ i ∈ S₀ ∪ B, t i
      · exact ⟨B, Finset.subset_insert a B, hge, not_lt.mp hgt⟩
      · exfalso
        linarith

lemma heathBrown_k5_trichotomy {m : ℕ} (j : ℕ) (t : Fin m → ℝ)
    (ht0 : ∀ i, 0 ≤ t i)
    (hsum : ∑ i, t i = 1)
    (hmu : ∀ i : Fin m, i.val < j → t i ≤ 1 / 5 + (1 : ℝ) / 10 ^ 12) :
    let δ₁ : ℝ := 1 / 10 ^ 12
    let δ₂ : ℝ := 1 / 10 ^ 11
    (∃ i : Fin m, j ≤ i.val ∧ 19 / 50 - δ₂ ≤ t i) ∨
    (∃ S : Finset (Fin m), S.Nonempty ∧ Sᶜ.Nonempty ∧
      2 / 5 - δ₂ ≤ ∑ i ∈ S, t i ∧ ∑ i ∈ S, t i ≤ 3 / 5 + δ₂) ∨
    (∃ i₁ i₂ i₃ : Fin m, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      j ≤ i₁.val ∧ j ≤ i₂.val ∧ j ≤ i₃.val ∧
      1 / 5 + δ₁ < t i₁ ∧ t i₁ < 19 / 50 - δ₂ ∧
      1 / 5 + δ₁ < t i₂ ∧ t i₂ < 19 / 50 - δ₂ ∧
      1 / 5 + δ₁ < t i₃ ∧ t i₃ < 19 / 50 - δ₂ ∧
      3 / 5 + δ₂ < t i₁ + t i₂ ∧
      3 / 5 + δ₂ < t i₁ + t i₃ ∧
      3 / 5 + δ₂ < t i₂ + t i₃) := by
  classical
  intro δ₁ δ₂
  let lo : ℝ := 2 / 5 - δ₂
  let hi : ℝ := 3 / 5 + δ₂
  let step : ℝ := 1 / 5 + δ₁
  have hstep0 : 0 ≤ step := by norm_num [step, δ₁]
  have hstep : step ≤ hi - lo := by norm_num [step, hi, lo, δ₁, δ₂]
  by_cases hI : ∃ i : Fin m, j ≤ i.val ∧ 19 / 50 - δ₂ ≤ t i
  · exact Or.inl hI
  by_cases hII : ∃ S : Finset (Fin m), S.Nonempty ∧ Sᶜ.Nonempty ∧
      lo ≤ ∑ i ∈ S, t i ∧ ∑ i ∈ S, t i ≤ hi
  · exact Or.inr (Or.inl hII)
  right; right
  have hnoBand : ∀ S : Finset (Fin m), ¬ (lo ≤ ∑ i ∈ S, t i ∧ ∑ i ∈ S, t i ≤ hi) := by
    intro S ⟨h1, h2⟩
    have hSne : S.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at h1
      norm_num [lo, δ₂] at h1
    have hScne : Sᶜ.Nonempty := by
      by_contra hE
      have hU : S = Finset.univ := by simpa using Finset.not_nonempty_iff_eq_empty.mp hE
      rw [hU, hsum] at h2
      norm_num [hi, δ₂] at h2
    exact hII ⟨S, hSne, hScne, h1, h2⟩
  let Big : Finset (Fin m) := Finset.univ.filter (fun i => step < t i)
  let Small : Finset (Fin m) := Bigᶜ
  have hBig_ge : ∀ i ∈ Big, j ≤ i.val := by
    intro i hi
    have hgt : step < t i := (Finset.mem_filter.mp hi).2
    by_contra hlt
    have hle := hmu i (not_le.mp hlt)
    dsimp only [step, δ₁] at hgt
    linarith
  have hBig_lt : ∀ i ∈ Big, t i < 19 / 50 - δ₂ := by
    intro i hi
    by_contra hge
    exact hI ⟨i, hBig_ge i hi, not_lt.mp hge⟩
  have hSmall_le : ∀ i ∈ Small, 0 ≤ t i ∧ t i ≤ step := by
    intro i hi
    refine ⟨ht0 i, ?_⟩
    have : i ∉ Big := by simpa [Small] using hi
    simpa [Big] using this
  have hSmall_lt : ∑ i ∈ Small, t i < lo := by
    by_contra hge
    have hloS : lo ≤ ∑ i ∈ Small, t i := not_lt.mp hge
    by_cases hhiS : ∑ i ∈ Small, t i ≤ hi
    · exact hnoBand Small ⟨hloS, hhiS⟩
    · obtain ⟨T, _, h1, h2⟩ := exists_subset_sum_in_band t ∅ Small lo hi step
        (Finset.disjoint_empty_left _) hstep0 hstep hSmall_le
        (by norm_num [lo, δ₂]) (by simpa using not_le.mp hhiS)
      exact hnoBand (∅ ∪ T) ⟨h1, h2⟩
  have hsum_split : ∑ i ∈ Big, t i + ∑ i ∈ Small, t i = 1 := by
    simpa [Small, hsum] using Finset.sum_add_sum_compl Big t
  have hBig_gt : hi < ∑ i ∈ Big, t i := by
    have : lo + hi = 1 := by norm_num [lo, hi]
    linarith
  have hBig_card_ne0 : Big.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hBig_gt
    norm_num [hi, δ₂] at hBig_gt
  have hBig_card_ne1 : Big.card ≠ 1 := by
    intro h1
    obtain ⟨i₁, hEq⟩ := Finset.card_eq_one.mp h1
    have hgt : hi < t i₁ := by simpa [hEq] using hBig_gt
    have hlt := hBig_lt i₁ (by rw [hEq]; exact Finset.mem_singleton_self i₁)
    norm_num [hi, δ₂] at hgt hlt
    linarith
  have hBig_card_ne2 : Big.card ≠ 2 := by
    intro h2
    obtain ⟨i₁, i₂, hne, hEq⟩ := Finset.card_eq_two.mp h2
    have hi₁B : i₁ ∈ Big := by rw [hEq]; simp
    have hi₂B : i₂ ∈ Big := by rw [hEq]; simp
    have ht1 : t i₁ < lo := by
      have := hBig_lt i₁ hi₁B
      norm_num [lo, δ₂] at this ⊢; linarith
    have ht2 : t i₂ < 19 / 50 - δ₂ := hBig_lt i₂ hi₂B
    have hdisj1 : Disjoint ({i₁} : Finset (Fin m)) Small := by
      rw [Finset.disjoint_singleton_left]
      simpa [Small] using hi₁B
    have hsum1 : ∑ i ∈ ({i₁} : Finset (Fin m)) ∪ Small, t i = 1 - t i₂ := by
      have hcompl : ({i₁} : Finset (Fin m)) ∪ Small = ({i₂} : Finset (Fin m))ᶜ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Small, Finset.mem_compl, hEq,
          Finset.mem_insert]
        constructor
        · rintro (rfl | hx)
          · exact hne
          · exact fun h => hx (Or.inr h)
        · intro hx2
          by_cases hx1 : x = i₁
          · exact Or.inl hx1
          · exact Or.inr (by rintro (rfl | rfl) <;> contradiction)
      rw [hcompl]
      have hsc := Finset.sum_add_sum_compl ({i₂} : Finset (Fin m)) t
      rw [Finset.sum_singleton, hsum] at hsc
      linarith
    have hhi1 : hi < ∑ i ∈ ({i₁} : Finset (Fin m)) ∪ Small, t i := by
      rw [hsum1]
      norm_num [hi, δ₂] at ht2 ⊢; linarith
    obtain ⟨T, _, h1, h2⟩ := exists_subset_sum_in_band t {i₁} Small lo hi step
      hdisj1 hstep0 hstep hSmall_le (by simpa using ht1) hhi1
    exact hnoBand ({i₁} ∪ T) ⟨h1, h2⟩
  have hBig_card_le3 : Big.card ≤ 3 := by
    by_contra hgt3
    have h4 : 4 ≤ Big.card := by omega
    obtain ⟨U, hUB, hU4⟩ := Finset.exists_subset_card_eq h4
    have hpair_gt : ∀ a b : Fin m, a ∈ Big → b ∈ Big → a ≠ b → hi < t a + t b := by
      intro a b ha hb hab
      have hta : step < t a := (Finset.mem_filter.mp ha).2
      have htb : step < t b := (Finset.mem_filter.mp hb).2
      have hlo2 : lo ≤ ∑ i ∈ ({a, b} : Finset (Fin m)), t i := by
        rw [Finset.sum_pair hab]
        norm_num [lo, step, δ₁, δ₂] at hta htb ⊢; linarith
      by_contra hle
      exact hnoBand {a, b} ⟨hlo2, by rw [Finset.sum_pair hab]; linarith⟩
    obtain ⟨i₁, hi₁U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let U₁ := U.erase i₁
    have hU₁ : U₁.card = 3 := by rw [Finset.card_erase_of_mem hi₁U, hU4]
    obtain ⟨i₂, hi₂U₁⟩ := Finset.card_pos.mp (by omega : 0 < U₁.card)
    let U₂ := U₁.erase i₂
    have hU₂ : U₂.card = 2 := by rw [Finset.card_erase_of_mem hi₂U₁, hU₁]
    obtain ⟨i₃, i₄, h34, hU₂eq⟩ := Finset.card_eq_two.mp hU₂
    have hi₃U₂ : i₃ ∈ U₂ := by rw [hU₂eq]; simp
    have hi₄U₂ : i₄ ∈ U₂ := by rw [hU₂eq]; simp
    have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂U₁).1.symm
    have h13 : i₁ ≠ i₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₃U₂).2).1.symm
    have h14 : i₁ ≠ i₄ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi₄U₂).2).1.symm
    have h23 : i₂ ≠ i₃ := (Finset.mem_erase.mp hi₃U₂).1.symm
    have h24 : i₂ ≠ i₄ := (Finset.mem_erase.mp hi₄U₂).1.symm
    have hi₂U : i₂ ∈ U := Finset.mem_of_mem_erase hi₂U₁
    have hi₃U : i₃ ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃U₂)
    have hi₄U : i₄ ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₄U₂)
    have hsum12 := hpair_gt i₁ i₂ (hUB hi₁U) (hUB hi₂U) h12
    have hsum34 := hpair_gt i₃ i₄ (hUB hi₃U) (hUB hi₄U) h34
    have h4sub : ({i₁, i₂, i₃, i₄} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle1 : ∑ i ∈ ({i₁, i₂, i₃, i₄} : Finset (Fin m)), t i ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg h4sub (fun i _ _ => ht0 i)
    have hsum4 : ∑ i ∈ ({i₁, i₂, i₃, i₄} : Finset (Fin m)), t i =
        t i₁ + t i₂ + t i₃ + t i₄ := by
      rw [Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_pair h34]
      ring
    norm_num [hi, δ₂] at hsum12 hsum34
    linarith
  have hBig_card3 : Big.card = 3 := by omega
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hEq⟩ := Finset.card_eq_three.mp hBig_card3
  have hi₁B : i₁ ∈ Big := by rw [hEq]; simp
  have hi₂B : i₂ ∈ Big := by rw [hEq]; simp
  have hi₃B : i₃ ∈ Big := by rw [hEq]; simp
  have hpair_gt : ∀ a b : Fin m, a ∈ Big → b ∈ Big → a ≠ b → hi < t a + t b := by
    intro a b ha hb hab
    have hta : step < t a := (Finset.mem_filter.mp ha).2
    have htb : step < t b := (Finset.mem_filter.mp hb).2
    have hlo2 : lo ≤ ∑ i ∈ ({a, b} : Finset (Fin m)), t i := by
      rw [Finset.sum_pair hab]
      norm_num [lo, step, δ₁, δ₂] at hta htb ⊢; linarith
    by_contra hle
    exact hnoBand {a, b} ⟨hlo2, by rw [Finset.sum_pair hab]; linarith⟩
  exact ⟨i₁, i₂, i₃, h12, h13, h23,
    hBig_ge i₁ hi₁B, hBig_ge i₂ hi₂B, hBig_ge i₃ hi₃B,
    (Finset.mem_filter.mp hi₁B).2, hBig_lt i₁ hi₁B,
    (Finset.mem_filter.mp hi₂B).2, hBig_lt i₂ hi₂B,
    (Finset.mem_filter.mp hi₃B).2, hBig_lt i₃ hi₃B,
    hpair_gt i₁ i₂ hi₁B hi₂B h12,
    hpair_gt i₁ i₃ hi₁B hi₃B h13,
    hpair_gt i₂ i₃ hi₂B hi₃B h23⟩

lemma rpow_of_log_ratio {x P Q s : ℝ}
    (hx : Real.exp (2 * 10 ^ 13 : ℝ) ≤ x)
    (hPlo : x / 2 ^ 10 ≤ P) (hPhi : P ≤ 2 ^ 11 * x)
    (hQpos : 0 < Q)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hQlog : Real.log Q = s * Real.log P) :
    x ^ (s - (1 : ℝ) / 10 ^ 12) ≤ Q ∧ Q ≤ x ^ (s + (1 : ℝ) / 10 ^ 12) := by
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hlogx : (2 * 10 ^ 13 : ℝ) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hPpos : 0 < P := lt_of_lt_of_le (by positivity) hPlo
  have hlog2 : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) h2e
  have hlogP_lo : Real.log x - 10 ≤ Real.log P := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < x / 2 ^ 10) hPlo
    rw [Real.log_div hxpos.ne' (by positivity), Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogP_hi : Real.log P ≤ Real.log x + 11 := by
    have h1 := Real.log_le_log hPpos hPhi
    rw [Real.log_mul (by positivity) hxpos.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlo : (s - (1 : ℝ) / 10 ^ 12) * Real.log x ≤ Real.log Q := by
    rw [hQlog]
    have h1 : s * (Real.log x - 10) ≤ s * Real.log P :=
      mul_le_mul_of_nonneg_left hlogP_lo hs0
    nlinarith
  have hhi : Real.log Q ≤ (s + (1 : ℝ) / 10 ^ 12) * Real.log x := by
    rw [hQlog]
    have h1 : s * Real.log P ≤ s * (Real.log x + 11) :=
      mul_le_mul_of_nonneg_left hlogP_hi hs0
    nlinarith
  constructor
  · rw [Real.rpow_def_of_pos hxpos, mul_comm]
    calc Real.exp ((s - 1 / 10 ^ 12) * Real.log x)
        ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr hlo
      _ = Q := Real.exp_log hQpos
  · rw [Real.rpow_def_of_pos hxpos, mul_comm]
    calc Q = Real.exp (Real.log Q) := (Real.exp_log hQpos).symm
      _ ≤ Real.exp ((s + 1 / 10 ^ 12) * Real.log x) := Real.exp_le_exp.mpr hhi

lemma hb_prod_support_and_coeff {m : ℕ} (hm : m ≤ 10)
    (β : Fin m → MonoidAlgebra ℂ ℕ) (N : Fin m → ℝ)
    (last : Fin m)
    (hN : ∀ i, 1 ≤ N i)
    (hsupp : ∀ i n, n ∈ (β i).coeff.support → N i / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N i)
    (hnorm : ∀ i n, 1 ≤ n →
      ‖(β i).coeff n‖ ≤ if i = last then 1 + Real.log (n : ℝ) else 1)
    (S : Finset (Fin m)) :
    (∀ n ∈ (∏ i ∈ S, β i).coeff.support,
      (∏ i ∈ S, N i) / 2 ^ 10 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ 10 * (∏ i ∈ S, N i)) ∧
    (∏ i ∈ S, β i).coeff 0 = 0 ∧
    IsCoeff' 1 10 1 (fun n => (∏ i ∈ S, β i).coeff n) := by
  classical
  have hstrong : ∀ T : Finset (Fin m),
      (∀ n ∈ (∏ i ∈ T, β i).coeff.support,
        (∏ i ∈ T, N i) / 2 ^ T.card ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ T.card * (∏ i ∈ T, N i)) ∧
      (∏ i ∈ T, β i).coeff 0 = 0 ∧
      (∀ n ≥ (1 : ℕ), ‖(∏ i ∈ T, β i).coeff n‖ ≤
        (n.divisors.card : ℝ) ^ T.card * (if last ∈ T then 1 + Real.log (n : ℝ) else 1)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_, ?_⟩
      · intro n hn
        simp only [Finset.prod_empty, Finset.card_empty, pow_zero, div_one, one_mul] at hn ⊢
        have hn1 : n = 1 := by
          by_contra hne
          apply Finsupp.mem_support_iff.mp hn
          simp [MonoidAlgebra.one_def, Ne.symm hne]
        subst hn1; norm_num
      · simp [MonoidAlgebra.one_def]
      · intro n _
        simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Finset.notMem_empty,
          ite_false, mul_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        split_ifs <;> simp
    | @insert i T hi ih =>
      obtain ⟨ihSupp, ih0, ihNorm⟩ := ih
      have hi0 : (β i).coeff 0 = 0 := by
        by_contra hne
        have h := (hsupp i 0 (Finsupp.mem_support_iff.mpr hne)).1
        have hNi := hN i
        simp only [Nat.cast_zero] at h
        linarith
      have hmul : ∏ r ∈ insert i T, β r = β i * ∏ r ∈ T, β r := Finset.prod_insert hi
      have hNpos : 0 < N i := lt_of_lt_of_le zero_lt_one (hN i)
      have hPpos : 0 < ∏ r ∈ T, N r := Finset.prod_pos (fun r _ => lt_of_lt_of_le zero_lt_one (hN r))
      have hS1 : ∀ n ∈ (∏ r ∈ insert i T, β r).coeff.support,
          (∏ r ∈ insert i T, N r) / 2 ^ (insert i T).card ≤ (n : ℝ) ∧
          (n : ℝ) ≤ 2 ^ (insert i T).card * (∏ r ∈ insert i T, N r) := by
        intro n hn
        rw [hmul] at hn
        obtain ⟨a, ha, b, hb, rfl⟩ :=
          Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hn)
        obtain ⟨ha1, ha2⟩ := hsupp i a ha
        obtain ⟨hb1, hb2⟩ := ihSupp b hb
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_mul]
        constructor
        · calc N i * (∏ r ∈ T, N r) / 2 ^ (T.card + 1)
              = (N i / 2) * ((∏ r ∈ T, N r) / 2 ^ T.card) := by rw [pow_succ]; ring
            _ ≤ (a : ℝ) * (b : ℝ) := mul_le_mul ha1 hb1 (by positivity) (Nat.cast_nonneg a)
        · calc (a : ℝ) * (b : ℝ)
              ≤ (2 * N i) * (2 ^ T.card * (∏ r ∈ T, N r)) :=
                mul_le_mul ha2 hb2 (Nat.cast_nonneg b) (by positivity)
            _ = 2 ^ (T.card + 1) * (N i * ∏ r ∈ T, N r) := by rw [pow_succ]; ring
      have hZ : (∏ r ∈ insert i T, β r).coeff 0 = 0 := by
        rw [hmul, coeff_mul_eq_dconv _ _ hi0 ih0]
        simp [DConv']
      refine ⟨hS1, hZ, ?_⟩
      intro n hn
      rw [hmul, coeff_mul_eq_dconv _ _ hi0 ih0, Finset.card_insert_of_notMem hi]
      unfold DConv'
      have hn0 : n ≠ 0 := by omega
      calc ‖∑ d ∈ n.divisors, (β i).coeff d * (∏ r ∈ T, β r).coeff (n / d)‖
          ≤ ∑ d ∈ n.divisors, ‖(β i).coeff d‖ * ‖(∏ r ∈ T, β r).coeff (n / d)‖ := by
            refine (norm_sum_le _ _).trans_eq ?_
            exact Finset.sum_congr rfl fun d _ => norm_mul _ _
        _ ≤ ∑ _d ∈ n.divisors,
              (n.divisors.card : ℝ) ^ T.card *
                (if last ∈ insert i T then 1 + Real.log (n : ℝ) else 1) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
            have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
            have hd_le : (d : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_dvd (by omega) hd_dvd)
            have hq_le : ((n / d : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.div_le_self n d)
            have hq_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd_dvd
            have hdiv_le : ((n / d).divisors.card : ℝ) ≤ n.divisors.card := by
              exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0 hq_dvd)
            have hlog_d : 1 + Real.log (d : ℝ) ≤ 1 + Real.log (n : ℝ) := by
              have := Real.log_le_log (Nat.cast_pos.mpr hd_pos) hd_le
              linarith
            have hlog_q : 1 + Real.log ((n / d : ℕ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
              have := Real.log_le_log (Nat.cast_pos.mpr hq_pos) hq_le
              linarith
            have h1 := hnorm i d hd_pos
            have h2 := ihNorm (n / d) hq_pos
            have h1nn : 0 ≤ (if i = last then 1 + Real.log (d : ℝ) else 1) := by
              split_ifs
              · linarith [Real.log_nonneg (Nat.one_le_cast.mpr hd_pos)]
              · norm_num
            have hprod_le :
                ‖(β i).coeff d‖ * ‖(∏ r ∈ T, β r).coeff (n / d)‖ ≤
                  (if i = last then 1 + Real.log (d : ℝ) else 1) *
                    ((n / d).divisors.card : ℝ) ^ T.card *
                      (if last ∈ T then 1 + Real.log ((n / d : ℕ) : ℝ) else 1) := by
              rw [mul_assoc]
              exact mul_le_mul h1 h2 (norm_nonneg _) h1nn
            refine hprod_le.trans ?_
            have hpow_le : ((n / d).divisors.card : ℝ) ^ T.card ≤ (n.divisors.card : ℝ) ^ T.card :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le T.card
            have hpow_nn : (0 : ℝ) ≤ (n.divisors.card : ℝ) ^ T.card :=
              pow_nonneg (Nat.cast_nonneg _) T.card
            by_cases hil : i = last
            · subst hil
              rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
                  ite_eq_right_iff.mpr (fun h => absurd h hi), mul_one,
                  ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_insert_self i T) h), mul_comm]
              exact mul_le_mul hpow_le hlog_d
                (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hd_pos)]) hpow_nn
            · have hmem_iff : last ∈ insert i T ↔ last ∈ T := by
                rw [Finset.mem_insert]
                exact or_iff_right (Ne.symm hil)
              rw [ite_eq_right_iff.mpr (fun h => absurd h hil), one_mul, if_congr hmem_iff rfl rfl]
              by_cases hlt : last ∈ T
              · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h),
                    ite_eq_left_iff.mpr (fun h => absurd hlt h)]
                exact mul_le_mul hpow_le hlog_q
                  (by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hq_pos)]) hpow_nn
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt),
                    ite_eq_right_iff.mpr (fun h => absurd h hlt), mul_one, mul_one]
                exact hpow_le
        _ = (n.divisors.card : ℝ) ^ (T.card + 1) *
              (if last ∈ insert i T then 1 + Real.log (n : ℝ) else 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, pow_succ]
            ring
  obtain ⟨h1, h2, h3⟩ := hstrong S
  have hScard : S.card ≤ 10 := by
    calc S.card ≤ Fintype.card (Fin m) := Finset.card_le_univ S
      _ = m := Fintype.card_fin m
      _ ≤ 10 := hm
  have hPpos : 0 < ∏ i ∈ S, N i := Finset.prod_pos (fun i _ => lt_of_lt_of_le zero_lt_one (hN i))
  have hpow2 : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ 10 := pow_le_pow_right₀ one_le_two hScard
  refine ⟨?_, h2, ?_⟩
  · intro n hn
    obtain ⟨a, b⟩ := h1 n hn
    exact ⟨(div_le_div_of_nonneg_left hPpos.le (by positivity) hpow2).trans a,
      b.trans (mul_le_mul_of_nonneg_right hpow2 hPpos.le)⟩
  · intro n hn
    have hdiv1 : (1 : ℝ) ≤ n.divisors.card := by
      have : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
      exact_mod_cast Finset.one_le_card.mpr ⟨1, this⟩
    have hlog1 : 1 ≤ 1 + Real.log (n : ℝ) := by
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr hn)]
    have hite : (if last ∈ S then 1 + Real.log (n : ℝ) else 1) ≤ 1 + Real.log (n : ℝ) := by
      split_ifs <;> linarith
    calc ‖(∏ i ∈ S, β i).coeff n‖
        ≤ (n.divisors.card : ℝ) ^ S.card * (if last ∈ S then 1 + Real.log (n : ℝ) else 1) := h3 n hn
      _ ≤ (n.divisors.card : ℝ) ^ 10 * (1 + Real.log (n : ℝ)) := by
          exact mul_le_mul (pow_le_pow_right₀ hdiv1 hScard) hite (by split_ifs <;> linarith)
            (pow_nonneg (Nat.cast_nonneg _) 10)
      _ = 1 * (n.divisors.card : ℝ) ^ 10 * (1 + Real.log (n : ℝ)) ^ 1 := by ring

lemma hb_slot_supp_and_norm (j : ℕ) (hj1 : 1 ≤ j) (Θ U : ℝ)
    (hΘ1 : 1 < Θ) (hΘ2 : Θ ≤ 2) (Ni : Fin (2 * j) → ℝ) (hNi1 : ∀ i, 1 ≤ Ni i) :
    let η : ℝ → ℝ := fun u =>
      if 0 < u then
        Real.smoothTransition (Real.log u / Real.log Θ + 1) -
          Real.smoothTransition (Real.log u / Real.log Θ)
      else 0
    let μU : ArithmeticFunction ℝ :=
      PrimeGap186.arithmeticFunctionLowCutoff U
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let f : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
      if i.val < j then μU
      else if i.val + 1 = 2 * j then ArithmeticFunction.log
      else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let β : Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun i =>
      ∑ n ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊,
        MonoidAlgebra.single n
          (((η ((n : ℝ) / Ni i) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f i n) : ℝ) : ℂ)
    (∀ i n, n ∈ (β i).coeff.support → Ni i / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Ni i) ∧
    (∀ i n, 1 ≤ n →
      ‖(β i).coeff n‖ ≤ if i = ⟨2 * j - 1, by omega⟩ then 1 + Real.log (n : ℝ) else 1) := by
  classical
  intro η μU f β
  obtain ⟨_, _, hgeom⟩ := PrimeGap186.heathBrown_geometric_profiles_uniform
  obtain ⟨_, hηsupp, hηrange, _, _⟩ := hgeom Θ hΘ1 hΘ2
  change Function.support η = Set.Ioo Θ⁻¹ Θ at hηsupp
  change ∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1 at hηrange
  have hcoeff : ∀ i n, (β i).coeff n = if n ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊ then
      (((η ((n : ℝ) / Ni i) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f i n) : ℝ) : ℂ) else 0 := by
    intro i n
    dsimp only [β]
    rw [MonoidAlgebra.coeff_sum]
    simp only [MonoidAlgebra.coeff_single, ← Finsupp.indicator_eq_sum_single,
      Finsupp.indicator_apply, dite_eq_ite]
  constructor
  · intro i n hn
    have hne : (β i).coeff n ≠ 0 := Finsupp.mem_support_iff.mp hn
    rw [hcoeff] at hne
    by_cases hmem : n ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊
    · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)] at hne
      have hηne : η ((n : ℝ) / Ni i) ≠ 0 := by intro h0; apply hne; simp [h0]
      have hioo : (n : ℝ) / Ni i ∈ Set.Ioo Θ⁻¹ Θ := by
        rw [← hηsupp]; exact Function.mem_support.mpr hηne
      have hNipos : 0 < Ni i := zero_lt_one.trans_le (hNi1 i)
      have hinv : (1 / 2 : ℝ) ≤ Θ⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) hΘ2
      constructor
      · have := (le_div_iff₀ hNipos).mp (hinv.trans hioo.1.le); linarith
      · have := (div_le_iff₀ hNipos).mp (hioo.2.le.trans hΘ2); linarith
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem)] at hne
      exact absurd rfl hne
  · intro i n hn
    rw [hcoeff]
    have hlognn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
    by_cases hmem : n ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊
    · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h), rpow_neg_zero_eq_one, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hη1 : |η ((n : ℝ) / Ni i)| ≤ 1 := by
        rw [abs_of_nonneg (hηrange _).1]; exact (hηrange _).2
      by_cases hi_eq : i = ⟨2 * j - 1, by omega⟩
      · rw [ite_eq_left_iff.mpr (fun h => absurd hi_eq h)]
        have hival : i.val = 2 * j - 1 := congrArg Fin.val hi_eq
        have hnotlt : ¬ (i.val < j) := by omega
        have hplus : i.val + 1 = 2 * j := by omega
        have hf_eq : f i n = Real.log (n : ℝ) := by
          simp only [f, hnotlt, ite_false, hplus, ite_true, ArithmeticFunction.log_apply]
        rw [hf_eq, abs_of_nonneg hlognn]
        nlinarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi_eq)]
        have hne_last : i.val + 1 ≠ 2 * j := by
          intro h; apply hi_eq; ext; dsimp only; omega
        have hf1 : |f i n| ≤ 1 := by
          dsimp only [f]
          by_cases hlt : i.val < j
          · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
            dsimp only [μU, PrimeGap186.arithmeticFunctionLowCutoff]
            change |if (n : ℝ) ≤ U then (ArithmeticFunction.moebius n : ℝ) else 0| ≤ 1
            by_cases hnU : (n : ℝ) ≤ U
            · rw [ite_eq_left_iff.mpr (fun h => absurd hnU h)]
              by_cases hsq : Squarefree n
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
                push_cast
                rw [abs_pow, abs_neg, abs_one, one_pow]
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
                simp
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hnU)]
              simp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt),
                ite_eq_right_iff.mpr (fun h => absurd h hne_last)]
            simp [ArithmeticFunction.zeta_apply, show n ≠ 0 by omega]
        calc |η ((n : ℝ) / Ni i)| * |f i n| ≤ 1 * 1 := mul_le_mul hη1 hf1 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem), norm_zero]
      split_ifs <;> linarith

lemma hb_slot_isSmooth (D : ℕ) (Cder : ℕ → ℝ)
    (hprof : ∀ Θ : ℝ, 1 < Θ → Θ ≤ 2 → ∀ N : ℝ, 1 ≤ N → ∀ C : ℝ, 2 ≤ C → ∀ b : Bool,
      let η : ℝ → ℝ := fun u =>
        if 0 < u then
          Real.smoothTransition (Real.log u / Real.log Θ + 1) -
            Real.smoothTransition (Real.log u / Real.log Θ)
        else 0
      let ψ : ℝ → ℂ := fun u =>
        ((η u * (if b then Real.log (N * u) else 1) : ℝ) : ℂ)
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ ∧
        Function.support ψ ⊆ Set.Icc (1 / C) C ∧
        (∑ n ∈ Finset.Icc 1 ⌊Θ * N⌋₊,
          MonoidAlgebra.single n
            (((η ((n : ℝ) / N) *
              (if b then ArithmeticFunction.log n
                else (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n)) : ℝ) : ℂ)).coeff =
          PrimeGap186.positiveCompactProfileSequence ψ C N 0 ∧
        ∀ (r : ℕ) (u : ℝ),
          ‖iteratedDeriv r ψ u‖ ≤
            Cder r * (1 + Real.log N) / (Θ - 1) ^ r)
    (hCder : ∀ r, 0 < Cder r)
    {x N : ℝ} (hx : Real.exp 6 ≤ x) (hN : x ^ (1 / 6 : ℝ) ≤ N) (b : Bool) :
    let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
    let η : ℝ → ℝ := fun u =>
      if 0 < u then
        Real.smoothTransition (Real.log u / Real.log Θ + 1) -
          Real.smoothTransition (Real.log u / Real.log Θ)
      else 0
    let u : MonoidAlgebra ℂ ℕ :=
      ∑ n ∈ Finset.Icc 1 ⌊Θ * N⌋₊,
        MonoidAlgebra.single n
          (((η ((n : ℝ) / N) * Real.rpow (n : ℝ) (-(0 : ℝ)) *
            (if b then ArithmeticFunction.log n
              else (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n)) : ℝ) : ℂ)
    IsSmooth' (1 / 2 ^ 10) (2 ^ 10)
      (fun r => Cder r * 2 * 6 ^ (r * D)) (fun r => r * D + 1)
      (fun n => u.coeff n) N := by
  intro Θ η u
  have hxpos : 0 < x := (Real.exp_pos 6).trans_le hx
  have hlogx6 : (6 : ℝ) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 6) hx
  have hlogx1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hN1 : 1 ≤ N := (Real.one_le_rpow hx1 (by norm_num)).trans hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  have hlogN_ge : (1 / 6 : ℝ) * Real.log x ≤ Real.log N := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hN
    rwa [Real.log_rpow hxpos] at h1
  have hlogN1 : 1 ≤ Real.log N := by linarith
  have hlogx_le : Real.log x ≤ 6 * Real.log N := by linarith
  have hΘ1 : 1 < Θ := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos hlogx_pos _)
  have hΘ2 : Θ ≤ 2 := by
    have : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogx1 (neg_nonpos.mpr (Nat.cast_nonneg D))
    dsimp only [Θ]; linarith
  obtain ⟨hcd, hsupp, hceq, hder⟩ := hprof Θ hΘ1 hΘ2 N hN1 (2 ^ 10) (by norm_num) b
  let ψ : ℝ → ℂ := fun t => ((η t * (if b then Real.log (N * t) else 1) : ℝ) : ℂ)
  change ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) ψ at hcd
  change Function.support ψ ⊆ Set.Icc (1 / 2 ^ 10) (2 ^ 10) at hsupp
  change _ = PrimeGap186.positiveCompactProfileSequence ψ (2 ^ 10) N 0 at hceq
  change ∀ (r : ℕ) (t : ℝ), ‖iteratedDeriv r ψ t‖ ≤ Cder r * (1 + Real.log N) / (Θ - 1) ^ r at hder
  refine ⟨ψ, hcd, ?_, ?_, ?_⟩
  · intro t ht
    exact hsupp (Function.mem_support.mpr ht)
  · intro r t
    have hCder_r : 0 < Cder r := hCder r
    have hΘsub : Θ - 1 = (Real.log x) ^ (-(D : ℝ)) := by dsimp only [Θ]; ring
    have hpow_inv : ((Θ - 1) ^ r)⁻¹ = (Real.log x) ^ (r * D) := by
      rw [hΘsub, ← Real.rpow_natCast ((Real.log x) ^ (-(D : ℝ))) r,
          ← Real.rpow_mul hlogx_pos.le, ← Real.rpow_neg hlogx_pos.le]
      have : -(-(D : ℝ) * (r : ℝ)) = ((r * D : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have hbase := hder r t
    rw [div_eq_mul_inv, hpow_inv] at hbase
    refine hbase.trans ?_
    have hpow_le : (Real.log x) ^ (r * D) ≤ (6 * Real.log N) ^ (r * D) :=
      pow_le_pow_left₀ hlogx_pos.le hlogx_le _
    rw [mul_pow] at hpow_le
    have h1log : 1 + Real.log N ≤ 2 * Real.log N := by linarith
    calc Cder r * (1 + Real.log N) * (Real.log x) ^ (r * D)
        ≤ Cder r * (2 * Real.log N) * (6 ^ (r * D) * (Real.log N) ^ (r * D)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left h1log hCder_r.le
          · exact hpow_le
          · positivity
          · positivity
      _ = Cder r * 2 * 6 ^ (r * D) * (Real.log N) ^ (r * D + 1) := by
          rw [pow_succ]; ring
  · intro n
    have hueq : u = ∑ k ∈ Finset.Icc 1 ⌊Θ * N⌋₊,
        MonoidAlgebra.single k
          (((η ((k : ℝ) / N) *
            (if b then ArithmeticFunction.log k
              else (ArithmeticFunction.zeta : ArithmeticFunction ℝ) k)) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rpow_neg_zero_eq_one, mul_one]
    rw [hueq, hceq]
    unfold PrimeGap186.positiveCompactProfileSequence
    rw [← Finsupp.indicator_eq_sum_single]
    change (Finsupp.indicator (Finset.Icc 1 ⌊0 + 2 ^ 10 * N⌋₊)
      (fun k _ => ψ (((k : ℝ) - 0) / N))) n = ψ ((n : ℝ) / N)
    rw [Finsupp.indicator_apply]
    simp only [sub_zero, zero_add]
    by_cases hn : n ∈ Finset.Icc 1 ⌊2 ^ 10 * N⌋₊
    · rw [dite_eq_left_iff.mpr (fun h => absurd hn h)]
    · rw [dite_eq_right_iff.mpr (fun h => absurd h hn)]
      symm
      by_contra hne
      have hmem := hsupp (Function.mem_support.mpr hne)
      rw [Set.mem_Icc] at hmem
      have hpos : (0 : ℝ) < (n : ℝ) / N := lt_of_lt_of_le (by positivity) hmem.1
      have hn1 : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp at hpos
      have hn_le : (n : ℝ) ≤ 2 ^ 10 * N := (div_le_iff₀ hNpos).mp hmem.2
      exact hn (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor hn_le⟩)

lemma finsupp_filter_eq_self_of_support_le (F : ℕ →₀ ℂ) (R₀ : ℕ)
    (h : ∀ n ∈ F.support, n ≤ R₀) :
    F.filter (fun n : ℕ => 0 ≤ n ∧ n ≤ R₀) = F := by
  ext n
  by_cases hn : n ∈ F.support
  · exact Finsupp.filter_apply_pos (fun m : ℕ => 0 ≤ m ∧ m ≤ R₀) F ⟨Nat.zero_le n, h n hn⟩
  · have h0 : F n = 0 := Finsupp.notMem_support_iff.mp hn
    by_cases hp : 0 ≤ n ∧ n ≤ R₀
    · rw [Finsupp.filter_apply_pos (fun m : ℕ => 0 ≤ m ∧ m ≤ R₀) F hp, h0]
    · rw [Finsupp.filter_apply_neg (fun m : ℕ => 0 ≤ m ∧ m ≤ R₀) F hp, h0]

lemma fullDiscrepancy_filter_norm_le_two_sum (F : ℕ →₀ ℂ) (q r a : ℕ) (hq : 1 ≤ q) :
    ‖PrimeGap186.fullDiscrepancy (F.filter (fun n => Nat.Coprime n r)) q a‖ ≤
      2 * ∑ n ∈ F.support, ‖F n‖ := by
  classical
  let Fr := F.filter (fun n => Nat.Coprime n r)
  have hFr_supp : Fr.support = F.support.filter (fun n => Nat.Coprime n r) :=
    Finsupp.support_filter (fun n => Nat.Coprime n r) F
  have hFr_sub : Fr.support ⊆ F.support := by
    rw [hFr_supp]; exact Finset.filter_subset _ _
  have hqφ : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hFr_norm : ∀ n ∈ Fr.support, ‖Fr n‖ = ‖F n‖ := by
    intro n hn
    have hn' : n ∈ F.support.filter (fun m => Nat.Coprime m r) := hFr_supp ▸ hn
    have hrn : Nat.Coprime n r := (Finset.mem_filter.mp hn').2
    dsimp only [Fr]
    rw [Finsupp.filter_apply_pos (fun m => Nat.Coprime m r) F hrn]
  unfold PrimeGap186.fullDiscrepancy PrimeGap186.progressionMass PrimeGap186.reducedMass
  have h1 : ‖∑ n ∈ Fr.support, if n % q = a % q then Fr n else 0‖ ≤ ∑ n ∈ F.support, ‖F n‖ := by
    calc ‖∑ n ∈ Fr.support, if n % q = a % q then Fr n else 0‖
        ≤ ∑ n ∈ Fr.support, ‖if n % q = a % q then Fr n else 0‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Fr.support, ‖F n‖ := by
          refine Finset.sum_le_sum fun n hn => ?_
          by_cases hm : n % q = a % q
          · rw [ite_eq_left_iff.mpr (fun h => absurd hm h), hFr_norm n hn]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), norm_zero]
            exact norm_nonneg _
      _ ≤ ∑ n ∈ F.support, ‖F n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hFr_sub (fun _ _ _ => norm_nonneg _)
  have h2 : ‖(∑ n ∈ Fr.support, if Nat.Coprime n q then Fr n else 0) / (q.totient : ℂ)‖ ≤
      ∑ n ∈ F.support, ‖F n‖ := by
    rw [norm_div, Complex.norm_natCast]
    calc ‖∑ n ∈ Fr.support, if Nat.Coprime n q then Fr n else 0‖ / (q.totient : ℝ)
        ≤ ‖∑ n ∈ Fr.support, if Nat.Coprime n q then Fr n else 0‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hqφ
      _ = ‖∑ n ∈ Fr.support, if Nat.Coprime n q then Fr n else 0‖ := div_one _
      _ ≤ ∑ n ∈ Fr.support, ‖if Nat.Coprime n q then Fr n else 0‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Fr.support, ‖F n‖ := by
          refine Finset.sum_le_sum fun n hn => ?_
          by_cases hm : Nat.Coprime n q
          · rw [ite_eq_left_iff.mpr (fun h => absurd hm h), hFr_norm n hn]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), norm_zero]
            exact norm_nonneg _
      _ ≤ ∑ n ∈ F.support, ‖F n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hFr_sub (fun _ _ _ => norm_nonneg _)
  calc ‖(∑ n ∈ Fr.support, if n % q = a % q then Fr n else 0) -
          (∑ n ∈ Fr.support, if Nat.Coprime n q then Fr n else 0) / (q.totient : ℂ)‖
      ≤ ‖∑ n ∈ Fr.support, if n % q = a % q then Fr n else 0‖ +
        ‖(∑ n ∈ Fr.support, if Nat.Coprime n q then Fr n else 0) / (q.totient : ℂ)‖ := norm_sub_le _ _
    _ ≤ (∑ n ∈ F.support, ‖F n‖) + (∑ n ∈ F.support, ‖F n‖) := add_le_add h1 h2
    _ = 2 * ∑ n ∈ F.support, ‖F n‖ := by ring

lemma hb_sw_small_x_bound (F : ℕ →₀ ℂ) (P X B Cval : ℝ) (q r a : ℕ)
    (hP1 : 1 ≤ P) (hX : Real.exp 1 ≤ X) (hB : 0 < B)
    (hPX : P ≤ 2 ^ 11 * X) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hF0 : F 0 = 0)
    (hFsupp : ∀ n ∈ F.support, (n : ℝ) ≤ 2 ^ 10 * P)
    (hFcoeff : IsCoeff' 1 10 1 (fun n => F n))
    (hCval : 2 * (2 ^ 10) * ((2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X))) *
      (1 + Real.log (2 ^ 11 * X)) ^ B ≤ Cval)
    (hCval_nn : 0 ≤ Cval) :
    ‖PrimeGap186.fullDiscrepancy (F.filter (fun n => Nat.Coprime n r)) q a‖ ≤
      Cval * ((q * r).divisors.card : ℝ) ^ 2 * P / (1 + Real.log P) ^ B := by
  have hPpos : 0 < P := zero_lt_one.trans_le hP1
  have hX1 : (1 : ℝ) ≤ X := (Real.one_le_exp (by norm_num)).trans hX
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hlogP_nn : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hdiv_ge1 : (1 : ℝ) ≤ ((q * r).divisors.card : ℝ) ^ 2 := by
    have hqr : 0 < q * r := Nat.mul_pos (by omega) (by omega)
    have h1 : 1 ∈ (q * r).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hqr.ne'⟩
    have hc : (1 : ℝ) ≤ (q * r).divisors.card := by exact_mod_cast Finset.one_le_card.mpr ⟨1, h1⟩
    exact one_le_pow₀ hc
  have hsupp_sub : F.support ⊆ Finset.Icc 1 ⌊2 ^ 10 * P⌋₊ := by
    intro n hn
    have hn0 : n ≠ 0 := by intro h0; subst h0; exact Finsupp.mem_support_iff.mp hn hF0
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor (hFsupp n hn)⟩
  have hcard_F : (F.support.card : ℝ) ≤ 2 ^ 10 * P := by
    have h1 : F.support.card ≤ ⌊2 ^ 10 * P⌋₊ := by
      calc F.support.card ≤ (Finset.Icc 1 ⌊2 ^ 10 * P⌋₊).card := Finset.card_le_card hsupp_sub
        _ = ⌊2 ^ 10 * P⌋₊ := by simp
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
  have hterm_le : ∀ n ∈ F.support,
      ‖F n‖ ≤ (2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hsupp_sub hn)).1
    have hn_le : (n : ℝ) ≤ 2 ^ 21 * X := by
      calc (n : ℝ) ≤ 2 ^ 10 * P := hFsupp n hn
        _ ≤ 2 ^ 10 * (2 ^ 11 * X) := mul_le_mul_of_nonneg_left hPX (by positivity)
        _ = 2 ^ 21 * X := by ring
    have hdiv_n : (n.divisors.card : ℝ) ≤ n := by
      have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega),
          Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
      have hc := Finset.card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact_mod_cast hc
    have hlog_n : 1 + Real.log (n : ℝ) ≤ 1 + Real.log (2 ^ 21 * X) := by
      have := Real.log_le_log (Nat.cast_pos.mpr hn1) hn_le
      linarith
    calc ‖F n‖ ≤ 1 * (n.divisors.card : ℝ) ^ 10 * (1 + Real.log (n : ℝ)) ^ 1 := hFcoeff n hn1
      _ = (n.divisors.card : ℝ) ^ 10 * (1 + Real.log (n : ℝ)) := by ring
      _ ≤ (2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X)) := by
          apply mul_le_mul
          · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv_n.trans hn_le) 10
          · exact hlog_n
          · linarith [Real.log_nonneg (Nat.one_le_cast.mpr hn1)]
          · positivity
  have hlog21_nn : 0 ≤ Real.log (2 ^ 21 * X) := Real.log_nonneg (by linarith)
  have hsum_F : ∑ n ∈ F.support, ‖F n‖ ≤
      (2 ^ 10 * P) * ((2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X))) := by
    calc ∑ n ∈ F.support, ‖F n‖
        ≤ ∑ _n ∈ F.support, (2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X)) :=
          Finset.sum_le_sum hterm_le
      _ = (F.support.card : ℝ) * ((2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ 10 * P) * ((2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X))) :=
          mul_le_mul_of_nonneg_right hcard_F (by positivity)
  have hlogP_bound : (1 + Real.log P) ^ B ≤ (1 + Real.log (2 ^ 11 * X)) ^ B := by
    apply Real.rpow_le_rpow (by linarith)
    have := Real.log_le_log hPpos hPX
    linarith
    exact hB.le
  have hden_pos : 0 < (1 + Real.log P) ^ B := Real.rpow_pos_of_pos (by linarith) _
  refine (fullDiscrepancy_filter_norm_le_two_sum F q r a hq).trans ?_
  rw [le_div_iff₀ hden_pos]
  calc (2 * ∑ n ∈ F.support, ‖F n‖) * (1 + Real.log P) ^ B
      ≤ (2 * ((2 ^ 10 * P) * ((2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X))))) *
          (1 + Real.log (2 ^ 11 * X)) ^ B := by
        apply mul_le_mul
        · linarith
        · exact hlogP_bound
        · exact hden_pos.le
        · positivity
    _ = (2 * (2 ^ 10) * ((2 ^ 21 * X) ^ 10 * (1 + Real.log (2 ^ 21 * X))) *
          (1 + Real.log (2 ^ 11 * X)) ^ B) * 1 * P := by ring
    _ ≤ Cval * ((q * r).divisors.card : ℝ) ^ 2 * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCval hdiv_ge1 zero_le_one hCval_nn) hPpos.le

lemma hb_sw_large_x_rescale (v C d P x B Cval : ℝ)
    (hC : 0 < C) (hd : 0 ≤ d) (hP1 : 1 ≤ P) (hlogx1 : 1 ≤ Real.log x)
    (hxpos : 0 < x) (hPx2 : P ≤ x ^ (2 : ℝ)) (hB : 0 < B)
    (hv : v ≤ C * d * P / (Real.log x) ^ B) (hCval : C * 3 ^ B ≤ Cval) :
    v ≤ Cval * d * P / (1 + Real.log P) ^ B := by
  have hPpos : 0 < P := zero_lt_one.trans_le hP1
  have hlogP_nn : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hlogP_pos : 0 < 1 + Real.log P := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogP_le : 1 + Real.log P ≤ 3 * Real.log x := by
    have h1 : Real.log P ≤ 2 * Real.log x := by
      have := Real.log_le_log hPpos hPx2
      rwa [Real.log_rpow hxpos] at this
    linarith
  have hpow_le : (1 + Real.log P) ^ B ≤ 3 ^ B * (Real.log x) ^ B := by
    calc (1 + Real.log P) ^ B ≤ (3 * Real.log x) ^ B :=
          Real.rpow_le_rpow hlogP_pos.le hlogP_le hB.le
      _ = 3 ^ B * (Real.log x) ^ B := Real.mul_rpow (by norm_num) hlogx_pos.le
  have hden_pos : 0 < (1 + Real.log P) ^ B := Real.rpow_pos_of_pos hlogP_pos _
  have hdenx_pos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hlogx_pos _
  have hinv_le : 1 / (Real.log x) ^ B ≤ 3 ^ B / (1 + Real.log P) ^ B := by
    rw [div_le_div_iff₀ hdenx_pos hden_pos, one_mul]
    exact hpow_le
  have hfac_nn : 0 ≤ C * d * P := mul_nonneg (mul_nonneg hC.le hd) hPpos.le
  calc v ≤ C * d * P / (Real.log x) ^ B := hv
    _ = C * d * P * (1 / (Real.log x) ^ B) := by ring
    _ ≤ C * d * P * (3 ^ B / (1 + Real.log P) ^ B) := mul_le_mul_of_nonneg_left hinv_le hfac_nn
    _ = (C * 3 ^ B) * d * P / (1 + Real.log P) ^ B := by ring
    _ ≤ Cval * d * P / (1 + Real.log P) ^ B :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCval hd) hPpos.le)
          hden_pos.le

lemma hb_sw_prod_congr (j : ℕ) (Θ U : ℝ) (η : ℝ → ℝ) (Ni : Fin (2 * j) → ℝ)
    (S : Finset (Fin (2 * j))) :
    let e : Fin S.card ≃ S := S.equivFin.symm
    let μU : ArithmeticFunction ℝ :=
      PrimeGap186.arithmeticFunctionLowCutoff U
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let f : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
      if i.val < j then μU
      else if i.val + 1 = 2 * j then ArithmeticFunction.log
      else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let β : Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun i =>
      ∑ n ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊,
        MonoidAlgebra.single n
          (((η ((n : ℝ) / Ni i) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f i n) : ℝ) : ℂ)
    let role : Fin S.card → Fin 4 := fun idx =>
      if (e idx).1.val < j then 0
      else if (e idx).1.val + 1 = 2 * j then 3
      else 2
    (∏ idx : Fin S.card,
      ∑ n ∈ Finset.Icc (max 1 1) ⌊Θ * Ni (e idx).1⌋₊,
        MonoidAlgebra.single n
          ((η ((n : ℝ) / Ni (e idx).1) * Real.rpow (n : ℝ) (-(0 : ℝ)) *
            (if role idx = 0 then μU n
            else if role idx = 1 then |μU n|
            else if role idx = 2 then
              (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n
            else ArithmeticFunction.log n) : ℝ) : ℂ)) = ∏ i ∈ S, β i := by
  intro e μU f β role
  rw [← Finset.prod_coe_sort S β]
  refine Fintype.prod_equiv e _ _ fun idx => ?_
  dsimp only [β, f]
  rw [max_self]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 2
  by_cases h1 : (e idx).1.val < j
  · have hr0 : role idx = 0 := by simp only [role, h1, ite_true]
    simp only [hr0, h1, ite_true]
  · by_cases h2 : (e idx).1.val + 1 = 2 * j
    · have hr3 : role idx = 3 := by simp only [role, h1, h2, ite_false, ite_true]
      simp only [hr3, h1, h2, ite_false, ite_true, Fin.reduceEq]
    · have hr2 : role idx = 2 := by simp only [role, h1, h2, ite_false]
      simp only [hr2, h1, h2, ite_false, ite_true, Fin.reduceEq]

lemma hb_subprod_hasSW (j D : ℕ) (hj1 : 1 ≤ j) (hj5 : j ≤ 5) (hD : 1 ≤ D) :
    ∃ swConst : ℝ → ℝ,
      ∀ {x U : ℝ}, Real.exp (2 * 10 ^ 13 : ℝ) ≤ x →
        let Θ : ℝ := 1 + (Real.log x) ^ (-(D : ℝ))
        let η : ℝ → ℝ := fun u =>
          if 0 < u then
            Real.smoothTransition (Real.log u / Real.log Θ + 1) -
              Real.smoothTransition (Real.log u / Real.log Θ)
          else 0
        let μU : ArithmeticFunction ℝ :=
          PrimeGap186.arithmeticFunctionLowCutoff U
            (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
        let f : Fin (2 * j) → ArithmeticFunction ℝ := fun i =>
          if i.val < j then μU
          else if i.val + 1 = 2 * j then ArithmeticFunction.log
          else (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
        ∀ ν : Fin (2 * j) → ℕ,
          let Ni : Fin (2 * j) → ℝ := fun i => Θ ^ ν i
          let β : Fin (2 * j) → MonoidAlgebra ℂ ℕ := fun i =>
            ∑ n ∈ Finset.Icc 1 ⌊Θ * Ni i⌋₊,
              MonoidAlgebra.single n
                (((η ((n : ℝ) / Ni i) * Real.rpow (n : ℝ) (-(0 : ℝ)) * f i n) : ℝ) : ℂ)
          ∀ S : Finset (Fin (2 * j)), S.Nonempty →
            let P : ℝ := ∏ i ∈ S, Ni i
            x ^ (1 / 3 : ℝ) ≤ P → P ≤ 2 ^ 11 * x →
            HasSW' swConst (fun _ => 2) (fun n => (∏ i ∈ S, β i).coeff n) P := by
  classical
  have hsw_ex := fun (B : ℝ) (hB : 0 < B) =>
    PrimeGap186.heathBrown_localized_products_fixedPower_siegelWalfisz
      10 (by norm_num) (1 / 3) 2 (by norm_num) (by norm_num)
      (D : ℝ) (by positivity) B hB
  let Csw (B : ℝ) : ℝ := if hB : 0 < B then (hsw_ex B hB).choose else 1
  let Xsw (B : ℝ) : ℝ := if hB : 0 < B then (hsw_ex B hB).choose_spec.choose else Real.exp 1
  let swConst (B : ℝ) : ℝ :=
    max (Csw B * 3 ^ B)
      (2 * (2 ^ 10) * ((2 ^ 21 * Xsw B) ^ 10 * (1 + Real.log (2 ^ 21 * Xsw B))) *
        (1 + Real.log (2 ^ 11 * Xsw B)) ^ B)
  refine ⟨swConst, ?_⟩
  intro x U hx Θ η μU f ν Ni β S hSne P hPlo hPhi
  have hxpos : 0 < x := (Real.exp_pos _).trans_le hx
  have hlogx : (2 * 10 ^ 13 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos (2 * 10 ^ 13 : ℝ)) hx
    rwa [Real.log_exp] at h1
  have hlogx1 : (1 : ℝ) ≤ Real.log x := le_trans (by norm_num) hlogx
  have hΘ1 : 1 < Θ := lt_add_of_pos_right 1 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hlogx1) _)
  have hΘ2 : Θ ≤ 2 := by
    have h1 : (Real.log x) ^ (-(D : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogx1 (neg_nonpos.mpr (Nat.cast_nonneg D))
    have h2 : (1 : ℝ) + (Real.log x) ^ (-(D : ℝ)) ≤ 1 + 1 := add_le_add le_rfl h1
    exact h2.trans (by norm_num)
  have hNi1 : ∀ i, 1 ≤ Ni i := fun i => one_le_pow₀ hΘ1.le
  have hP1 : 1 ≤ P := prod_ge_one S Ni (fun i _ => hNi1 i)
  have h211_le_x : (2 : ℝ) ^ 11 ≤ x := by
    have h1 : (2 : ℝ) ^ 11 ≤ Real.exp 11 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
      calc (2 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h2e 11
        _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
    exact h1.trans ((Real.exp_le_exp.mpr (by norm_num)).trans hx)
  have hPx2 : P ≤ x ^ (2 : ℝ) := by
    calc P ≤ 2 ^ 11 * x := hPhi
      _ ≤ x * x := mul_le_mul_of_nonneg_right h211_le_x hxpos.le
      _ = x ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
  obtain ⟨hslot_supp, hslot_norm⟩ := hb_slot_supp_and_norm j hj1 Θ U hΘ1 hΘ2 Ni hNi1
  obtain ⟨hFsupp, hF0, hFcoeff⟩ :=
    hb_prod_support_and_coeff (by omega : 2 * j ≤ 10) β Ni ⟨2 * j - 1, by omega⟩
      hNi1 hslot_supp hslot_norm S
  intro B hB q hq r hr a haq
  rw [sw_lhs_eq_fullDiscrepancy]
  have hCsw_eq : Csw B = (hsw_ex B hB).choose := by
    dsimp only [Csw]; split_ifs with h
    · rfl
    · exact absurd hB h
  have hXsw_eq : Xsw B = (hsw_ex B hB).choose_spec.choose := by
    dsimp only [Xsw]; split_ifs with h
    · rfl
    · exact absurd hB h
  have hCsw_pos : 0 < Csw B := by
    rw [hCsw_eq]; exact (hsw_ex B hB).choose_spec.choose_spec.1
  have hXsw_ge : Real.exp 1 ≤ Xsw B := by
    rw [hXsw_eq]; exact (hsw_ex B hB).choose_spec.choose_spec.2.1
  by_cases hxsw : Xsw B ≤ x
  · have hspec := (hsw_ex B hB).choose_spec.choose_spec.2.2 x (hXsw_eq ▸ hxsw)
    let k := S.card
    have hk0 : 0 < k := Finset.card_pos.mpr hSne
    have hk10 : k ≤ 10 := by
      calc S.card ≤ Fintype.card (Fin (2 * j)) := Finset.card_le_univ S
        _ = 2 * j := Fintype.card_fin _
        _ ≤ 10 := by omega
    let e : Fin k ≃ S := S.equivFin.symm
    let Nk : Fin k → ℝ := fun idx => Ni (e idx).1
    let role : Fin k → Fin 4 := fun idx =>
      if (e idx).1.val < j then 0
      else if (e idx).1.val + 1 = 2 * j then 3
      else 2
    have hprod_N : ∏ idx : Fin k, Nk idx = P := by
      dsimp only [Nk, P]
      rw [← Finset.prod_coe_sort S Ni]
      exact Fintype.prod_equiv e _ _ (fun _ => rfl)
    have hR_le : ∀ idx : Fin k, (⌊Θ * Nk idx⌋₊ : ℝ) ≤ 2 * Nk idx := fun idx =>
      (Nat.floor_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hΘ2 (zero_lt_one.trans_le (hNi1 _)).le)
    have hmain := (hspec k hk0 hk10 Nk (fun _ => U) (fun _ => (0 : ℝ))
      (fun idx => hNi1 _) (by rwa [hprod_N]) (by rwa [hprod_N])
      (fun _ => ⟨le_rfl, by norm_num⟩) role (fun _ => 1) (fun idx => ⌊Θ * Nk idx⌋₊)
      hR_le 0 ⌊2 ^ 10 * P⌋₊).2.2 q r a (by omega) (by omega) haq
    have hβ_eq := hb_sw_prod_congr j Θ U η Ni S
    have hfilt_eq : (∏ i ∈ S, β i).coeff.filter (fun n : ℕ => 0 ≤ n ∧ n ≤ ⌊2 ^ 10 * P⌋₊) =
        (∏ i ∈ S, β i).coeff :=
      finsupp_filter_eq_self_of_support_le (∏ i ∈ S, β i).coeff ⌊2 ^ 10 * P⌋₊
        (fun n hn => Nat.le_floor (hFsupp n hn).2)
    rw [hβ_eq, hfilt_eq, hprod_N, ← hCsw_eq] at hmain
    exact hb_sw_large_x_rescale
      ‖PrimeGap186.fullDiscrepancy ((∏ i ∈ S, β i).coeff.filter (fun n => Nat.Coprime n r)) q a‖
      (Csw B) (((q * r).divisors.card : ℝ) ^ 2) P x B (swConst B)
      hCsw_pos (pow_nonneg (Nat.cast_nonneg _) 2) hP1 hlogx1 hxpos hPx2 hB hmain (le_max_left _ _)
  · have hxsw_lt : x < Xsw B := lt_of_not_ge hxsw
    have hPX : P ≤ 2 ^ 11 * Xsw B :=
      hPhi.trans (mul_le_mul_of_nonneg_left hxsw_lt.le (by positivity))
    exact hb_sw_small_x_bound (∏ i ∈ S, β i).coeff P (Xsw B) B (swConst B) q r a
      hP1 hXsw_ge hB hPX hq hr hF0 (fun n hn => (hFsupp n hn).2) hFcoeff
      (le_max_right _ _)
      (le_trans (mul_nonneg hCsw_pos.le (Real.rpow_nonneg (by norm_num) B)) (le_max_left _ _))

end Bgp212HarmanAux
