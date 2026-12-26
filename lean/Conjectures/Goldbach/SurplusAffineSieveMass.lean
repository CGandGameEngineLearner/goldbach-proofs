import Mathlib
import Conjectures.Goldbach.BlueRoughFifthUpperMass
import Conjectures.Goldbach.ReflectedContinuousDistribution

/- Use the full sifted-set bound from FifthRootUpper and the scales
   of CentralSelberg. Only the first coordinate can be a small exception.
   The fixed Euler product is positive by GoldbachReflectedContinuous. -/

open Finset Filter OAI.Problem337 CentralSelberg FifthRootUpper
open GoldbachReflectedShiftMain (twinConstant)

theorem Conjectures.Goldbach.SurplusAffineSieveMass : (by
  classical
  exact
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    br P (fun n => if ∀ r ∈ n.primeFactors, N < r^3 then 1 else 0) ≤ K₀) := by
  classical
  have htwin : 0 < twinConstant := GoldbachReflectedContinuous.twinConstant_pos
  have hl := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨B, hB⟩ := eventually_atTop.mp (CentralSelberg.scales.and hl)
  refine ⟨4114 / (2 * twinConstant), by positivity, max B 4, ?_⟩
  intro N hn he L σ M lo X br P
  have hn₄ : 4 ≤ N := (le_max_right _ _).trans hn
  have hn₀ : 0 < N := by omega
  obtain ⟨⟨y,hy,hlog,herr⟩,hL⟩ := hB N ((le_max_left _ _).trans hn)
  change 1 ≤ Real.log (N:ℝ) at hL
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hcut := FifthRootUpper.cutoff hy hL herr
  have hy3 : y^3 ≤ N :=
    (Nat.pow_le_pow_right (by omega : 0 < y) (by decide : 3 ≤ 5)).trans hcut
  let rough := fun m : ℕ => ∀ r ∈ m.primeFactors, N < r^3
  let T := X.filter fun x => x.Prime ∧ rough (N-x)
  have hsum : (∑ x ∈ X, P x * (if rough (N-x) then (1:ℝ) else 0)) = (T.card:ℝ) := by
    calc
      _ = ∑ _x ∈ T, (1 : ℝ) := by
        conv_rhs => rw [show T = X.filter (fun x => x.Prime ∧ rough (N-x)) from rfl, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : x.Prime <;> simp [P,h]
      _ = _ := by simp
  have hsmall (r : ℕ) (hr : r.Prime) (hd : r ∣ primorial y) : r ≤ y := by
    have hh := Nat.mem_primeFactors.mpr ⟨hr,hd,primorial_ne_zero _⟩
    rw [primeFactors_primorial] at hh
    exact (Nat.mem_primesLE.mp hh).1
  have hsub : T ⊆ PrimePairSieve.siftedPairs N (primorial y) ∪ Finset.Icc 1 y := by
    intro x hx
    obtain ⟨hx,hp,hrough⟩ := Finset.mem_filter.mp hx
    have hxn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    refine Finset.mem_union.mpr ?_
    by_cases hxy : x ≤ y
    · exact Or.inr (Finset.mem_Icc.mpr ⟨hp.one_le,hxy⟩)
    left
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le,by omega⟩,?_⟩
    refine Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr
      (fun hd => hxy (hsmall x hp hd))).symm ?_
    refine Nat.coprime_of_dvd ?_
    intro r hr hd hdx
    have hf : r ∈ (N-x).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr, hdx, by omega⟩
    exact (hrough r hf).not_ge ((Nat.pow_le_pow_left (hsmall r hr hd) 3).trans hy3)
  have hcard : (T.card:ℝ) ≤ (PrimePairSieve.siftedPairs N (primorial y)).card + 2*(y:ℝ) := by
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Icc] at hh
    exact_mod_cast (show T.card ≤ (PrimePairSieve.siftedPairs N (primorial y)).card + 2*y by omega)
  have he' := even_iff_two_dvd.mp he
  have hs := FifthRootUpper.sifted N (primorial y) (y^8) he' (squarefree_primorial _)
    (Nat.one_le_pow _ _ (by omega))
  have hmain := FifthRootUpper.main_term N y hn₀ he' hy hlog
  have hx := mul_le_mul_of_nonneg_right
    (hcard.trans (add_le_add_left hs (2*(y:ℝ)))) (sq_nonneg (Real.log (N:ℝ)))
  have hb := mul_le_mul_of_nonneg_left (singular_one_le N) (Nat.cast_nonneg (α:=ℝ) N)
  have hbound : (T.card:ℝ) * L^2 ≤ 4114 * singular N * N := by
    change (T.card:ℝ) * (Real.log (N:ℝ))^2 ≤ _
    nlinarith only [hx,hmain,hb,herr]
  have hσ : σ = 2 * twinConstant * singular N := by
    rw [← FifthRootUpper.correction_eq]
    rfl
  have hsg : 0 < singular N := zero_lt_one.trans_le (singular_one_le N)
  have hM : 0 < M := by
    unfold M
    rw [hσ]
    positivity
  change (∑ x ∈ X, P x * (if rough (N-x) then (1:ℝ) else 0)) / M ≤ _
  rw [hsum, div_le_iff₀ hM]
  calc
    _ ≤ 4114 * singular N * N / L^2 := (le_div_iff₀ (by positivity)).mpr hbound
    _ = _ := by
      unfold M
      rw [hσ]
      field_simp
