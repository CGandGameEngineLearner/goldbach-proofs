import Conjectures.Cuts.Refute1d818f86e9cef0553f91c067

/-! Transfer the verified even-residue progression obstruction from the closed
dyadic interval to the left-open interval in this task. The negative slices
and their closed-interval consequence are due to bz7777777 (PR #4621). -/

namespace HalfOpenMinorEnergy
noncomputable section

open Finset

private theorem closed_bound_of_open (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ x ≥ T,
      (∑ n ∈ (Ioc x (2*x)).filter Even, g n) ≤ ε*(x:ℝ)^2*Real.sqrt x) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∃ T : ℕ, 0 < C ∧ ∀ x ≥ T,
      (∑ n ∈ (Icc x (2*x)).filter Even, g n) ≤ C*(x:ℝ)^(18/7+e) := by
  obtain ⟨T, hT⟩ := h 1 zero_lt_one
  intro e he
  refine ⟨2, T+3, by norm_num, ?_⟩
  intro x hx
  let A := (Ioc x (2*x)).filter Even
  let B := (Ioc (x-1) (2*(x-1))).filter Even
  have cover : (Icc x (2*x)).filter Even ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hI,hev⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hI
    by_cases hnx : n=x
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,hev⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hhi⟩,hev⟩)
  have hU : (∑ n ∈ A ∪ B, g n) ≤ (∑ n ∈ A, g n) + ∑ n ∈ B, g n := by
    have hid := sum_union_inter (s₁ := A) (s₂ := B) (f := g)
    linarith [sum_nonneg (s := A ∩ B) (fun n _ => hg n)]
  have hA : (∑ n ∈ A, g n) ≤ (x:ℝ)^2*Real.sqrt x := by
    simpa only [one_mul] using hT x (by omega)
  have hB : (∑ n ∈ B, g n) ≤ (x:ℝ)^2*Real.sqrt x := by
    have hle : (((x-1:ℕ):ℝ)) ≤ (x:ℝ) := by exact_mod_cast Nat.sub_le x 1
    apply (hT (x-1) (by omega)).trans
    simp only [one_mul]
    gcongr
  have h1 : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hpow : (x:ℝ)^2 * Real.sqrt x ≤ (x:ℝ)^(18/7+e) := by
    calc
      _ = (x:ℝ)^((2:ℝ)+1/2) := by
        rw [Real.rpow_add (by linarith : 0 < (x:ℝ)), ← Real.sqrt_eq_rpow]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hS := sum_le_sum_of_subset_of_nonneg (f := g) cover (fun n _ _ => hg n)
  linarith

private def rawArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ (Nat.log 2 (n+2))^2 ∧ a ≤ q ∧ a.Coprime q ∧
    |t-(a:ℝ)/(q:ℝ)| ≤ ((Nat.log 2 (n+2):ℕ):ℝ)^2 / ((q:ℝ)*(n:ℝ))}

private def rawIntegrand (n : ℕ) (t : ℝ) : ℂ :=
  (∑ k ∈ Finset.range (n+1), (if k.Prime then ((Real.log (k:ℝ):ℝ):ℂ) else 0) *
    Complex.exp (((2*Real.pi*(k:ℝ)*t:ℝ):ℂ)*Complex.I))^2 *
    Complex.exp (((2*Real.pi*(-(n:ℝ))*t:ℝ):ℂ)*Complex.I)

private def rawMinor (n : ℕ) : ℝ :=
  (∫ t in (0:ℝ)..1, (rawArcs n)ᶜ.indicator (rawIntegrand n) t).re

private lemma minor_eq (n : ℕ) : rawMinor n = GoldbachDyadicCoefficient.minor n := by
  have ha : GoldbachMajorArc.arcs n = rawArcs n := by
    simp only [GoldbachMajorArc.arcs, GoldbachMajorArc.cutoff, rawArcs, Nat.cast_pow]
  have hw (k : ℕ) : ((GoldbachMajorArc.primeWeight k:ℝ):ℂ) =
      (if k.Prime then ((Real.log (k:ℝ):ℝ):ℂ) else 0) := by
    by_cases h : k.Prime <;> simp [GoldbachMajorArc.primeWeight,h]
  have phase (a t : ℝ) : GoldbachMajorArc.phase (a*t) =
      Complex.exp (((2*Real.pi*a*t:ℝ):ℂ)*Complex.I) := by
    simp only [GoldbachMajorArc.phase, mul_assoc]
  have hf : GoldbachMajorArc.integrand n = rawIntegrand n := by
    funext t
    simp only [GoldbachMajorArc.integrand, GoldbachMajorArc.primeSum, rawIntegrand, hw, phase]
  rw [GoldbachDyadicCoefficient.minor, ha, hf]
  rfl

end
end HalfOpenMinorEnergy

open Finset HalfOpenMinorEnergy

theorem Conjectures.Cuts.Refute491e5f51b89131d90638336e : ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ∑ x6 ∈ Finset.Ioc x4 ((2 : ℕ) * x4) with Even x6, Max.max (0 : ℝ) (-(∫ (x7 : ℝ) in (0 : ℝ)..(1 : ℝ), {x8 : ℝ | ∃ (x9 : ℕ) (x10 : ℕ), (1 : ℕ) ≤ x9 ∧ x9 ≤ Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ) ∧ x10 ≤ x9 ∧ x10.Coprime x9 ∧ |x8 - ↑x10 / ↑x9| ≤ ↑(Nat.log (2 : ℕ) (x6 + (2 : ℕ))) ^ (2 : ℕ) / (↑x9 * ↑x6)}ᶜ.indicator (fun (x8 : ℝ) => (∑ x9 ∈ Finset.range (x6 + (1 : ℕ)), (if Nat.Prime x9 then ↑(Real.log ↑x9) else (0 : ℂ)) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x9 * x8) * Complex.I)) ^ (2 : ℕ) * Complex.exp (↑((2 : ℝ) * Real.pi * -↑x6 * x8) * Complex.I)) x7).re) ^ (2 : ℕ) ≤ x1 * ↑x4 ^ (2 : ℕ) * √↑x4) := by
  intro assumed
  have hRaw : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ x ≥ T,
      (∑ n ∈ (Ioc x (2*x)).filter Even, (max 0 (-rawMinor n))^2) ≤
        ε*(x:ℝ)^2*Real.sqrt x := assumed
  have hNorm : ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ x ≥ T,
      (∑ n ∈ (Ioc x (2*x)).filter Even,
        (max 0 (-GoldbachDyadicCoefficient.minor n))^2) ≤ ε*(x:ℝ)^2*Real.sqrt x := by
    simpa only [minor_eq] using hRaw
  exact Conjectures.Cuts.Refute1d818f86e9cef0553f91c067
    (closed_bound_of_open (fun n => (max 0 (-GoldbachDyadicCoefficient.minor n))^2)
      (fun _ => sq_nonneg _) hNorm)
