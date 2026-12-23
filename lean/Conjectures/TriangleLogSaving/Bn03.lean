import Mathlib
import Conjectures.TriangleLogSaving.Bn03.Growth
import Conjectures.TriangleLogSaving.Bn03.Scale

/-!
# Comparing zero orders up to height N

The common zeros give a logarithmic derivative bound on the smaller window.
A finite sieve and band-limited tests recover individual coefficients from
interval integrals in this window. Their mean square on each block controls
variation by the gap between nonzero coefficients and zero. All constants
are chosen before the height and the generating set.
-/

open VariationBI WindowBN

theorem Conjectures.TriangleLogSaving.Bn03 : (open scoped Classical in
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let L := fun (P : ℕ → Bool) (n : ℕ) =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let delta := fun P n => L P n - (ArithmeticFunction.vonMangoldt n : ℝ)
let TV := fun P (N : ℕ) => ∑ n ∈ Finset.Icc 1 N, |delta P n|
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
∀ θ C : ℝ, 0 < θ → θ < 1/4 → 0 < C → ∃ B : ℝ, 0 < B ∧
  ∀ (N : ℕ) (P : ℕ → Bool), 2 ≤ N → regular P θ C →
  (∀ s : ℂ, θ < s.re → |s.im| ≤ (N:ℝ) → eqOrd P s) →
  TV P N ≤ B * Real.sqrt N) := by
  intro d A J F Z L δ TV regular eqOrd θ C hθ hθ' hC
  let σ : ℝ := (θ+1/4)/2
  have hs : θ < σ := by unfold σ; linarith
  have hs' : σ < 1/4 := by unfold σ; linarith
  have hpos := hθ.trans hs
  have hs4 : σ ≤ 4 := by linarith
  obtain ⟨K,hK,N₀,hgrowth⟩ := uniformGrowth θ C σ hθ hθ' hC hs hs'
  obtain ⟨c,hc,n₀,hsel⟩ := selector
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨A',ha,hab⟩ := absorb hs' (34*(4*c)^2 / Real.log 2) K (by positivity) hK
  obtain ⟨B,hB,hscale⟩ := sum_scales (N₀+4*n₀) A' ha
  refine ⟨B,hB,?_⟩
  intro N P _ hreg hord
  obtain ⟨_,_,hacc,hF⟩ := hreg
  apply hscale N P
  intro X hcut hXN
  have hx : 0 < X := by omega
  obtain ⟨D,hd,hsum,he⟩ := hgrowth N P (by omega) hacc hF hord
  have hmx : 9/10*(X:ℝ) ≤ 9/10*(N:ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hXN) (by norm_num)
  have hh := height_ge_one (Nat.cast_nonneg (α:=ℝ) X)
  have hm := mul_nonneg hK.le (zero_le_one.trans hh)
  have strip : StripData P D σ (K*height X) X := by
    refine ⟨?_, hsum, fun s h hi => he s h (hi.trans hmx)⟩
    intro s h1 h2 hi
    obtain ⟨hdi,hb⟩ := hd s h1 h2 (hi.trans hmx)
    exact ⟨hdi, hb.trans (mul_le_mul_of_nonneg_left
      (height_mono (abs_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) X])) hK.le)⟩
  refine (band_variation hx hc hpos hs4 strip ?_).trans (hab X hx)
  intro n hn
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hn
  exact hsel P D σ (K*height X) X hpos hs4 hm strip n (by omega) hhi
