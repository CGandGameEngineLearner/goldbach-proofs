import Mathlib

open MeasureTheory

set_option maxHeartbeats 1200000 in
theorem Conjectures.EdgePublic.FerroSmallCycleSquareMass : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)
∀ β : ℝ, 0 < β →

let Z := Fin 3 → ℤ
let modL := fun (l : ℕ) (x : Z) (i : Fin 3) => (x i : ZMod (l+3))
let same := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x y : X l) => ∃ j : ℕ, (σ^j) x = y
let rad := fun x : Z => Real.sqrt (∑ i, (x i:ℝ)^2)

∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
 (π : Ω → Equiv.Perm Z), (∀ x y, MeasurableSet {ω | π ω x = y}) →
 (∀ (B : Finset Z) (f : Z → Z), Filter.Tendsto (fun l => av l β 0
  (fun σ => if ∀ x ∈ B, σ (modL l x) = modL l (f x) then 1 else 0))
  Filter.atTop (nhds (μ {ω | ∀ x ∈ B, π ω x = f x}).toReal)) →
let H := {ω | ∀ j : ℕ, 0 < j → (π ω^j) 0 ≠ 0}
let Xn := fun (ω : Ω) (j : ℕ) => (π ω^j) 0

let infi := fun ω x => ∀ j : ℕ, 0 < j → (π ω^j) x ≠ x
let hit := fun ω x y => ∃ j : ℤ, (π ω^j) x = y
let box := fun R : ℕ => (Finset.univ : Finset (Fin 3 → Fin (R+1))).image
 (fun x i => ((x i).val:ℤ))
let occ := fun R ω x => (((box R).filter (hit ω x)).card:ℝ)

(∃ C : ℝ, 0 < C ∧ ∀ x : Z, ∀ n : ℕ, 1 ≤ n →
 (μ {ω | ¬ infi ω x ∧ ∀ j : ℕ, 0 < j → j < n → (π ω^j) x ≠ x}).toReal ≤ C/Real.sqrt n) →
∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
 (∫ ω, ∑ x ∈ box R, if ¬ infi ω x ∧ occ R ω x ≤ δ*(R:ℝ)^2
  then occ R ω x/(R:ℝ)^4 else 0 ∂μ) ≤ C*Real.sqrt δ)) := by
  classical
  intro X E V tip net len wt tot av β hβ Z modL same rad Ω inst μ prob π hπ hav H Xn infi hit box occ
  rintro ⟨C, hC, ht⟩
  refine ⟨16*C, by positivity, ?_⟩
  intro R hR δ hδ _
  have hpos : (0:ℝ) < R := by exact_mod_cast hR
  let N := ⌊δ * (R:ℝ)^2⌋₊
  let A := fun (x : Z) (n : ℕ) =>
    {ω | ¬ infi ω x ∧ ∀ j : ℕ, 0 < j → j < n+1 → (π ω^j) x ≠ x}
  let F := fun (x : Z) (n : ℕ) => (toMeasurable μ (A x n)).indicator (fun _ => (1:ℝ))
  have hi (x : Z) (n : ℕ) : Integrable (F x n) μ :=
    (integrable_const 1).indicator (measurableSet_toMeasurable _ _)
  have hn (x : Z) (n : ℕ) (ω : Ω) : 0 ≤ F x n ω := by
    simp only [F, Set.indicator]
    split <;> norm_num
  have horb (ω : Ω) (x : Z) (j : ℕ) (hj : 0 < j) (heq : (π ω ^ j) x = x) :
      ((box R).filter (hit ω x)).card ≤ j := by
    let p := MulAction.period (π ω) x
    have hd : p ∣ j := MulAction.pow_smul_eq_iff_period_dvd.mp heq
    have hp : 0 < p := Nat.pos_of_dvd_of_pos hd hj
    let u := fun k : ℕ => (π ω ^ k) x
    have hsub : (box R).filter (hit ω x) ⊆ (Finset.range p).image u := by
      intro y hy
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hy).2
      have h0 := Int.emod_nonneg k (show (p:ℤ) ≠ 0 by omega)
      have h1 := Int.emod_lt_of_pos k (show (0:ℤ) < p by omega)
      refine Finset.mem_image.mpr ⟨(k % p).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp [u]
      rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      exact MulAction.zpow_mod_period_smul (g := π ω) (a := x) k
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_range]; exact Nat.le_of_dvd hj hd))
  have hsum (x : Z) : (∫ ω, ∑ n ∈ Finset.range N, F x n ω ∂μ) ≤ 2*C*Real.sqrt N := by
    rw [integral_finsetSum _ (fun n _ => hi x n)]
    calc
      _ ≤ ∑ n ∈ Finset.range N, 2*C*(Real.sqrt ↑(n+1) - Real.sqrt ↑n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        dsimp only [F]
        rw [integral_indicator_const _ (measurableSet_toMeasurable _ _),
          smul_eq_mul, mul_one, measureReal_def, measure_toMeasurable]
        refine (ht x (n+1) (by omega)).trans ?_
        push_cast
        have h1 := Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
        have h0 := Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ) by positivity)
        apply (div_le_iff₀ (by positivity : 0 < Real.sqrt ((n:ℝ)+1))).mpr
        have h2 := mul_nonneg hC.le (sq_nonneg (Real.sqrt ((n:ℝ)+1) - Real.sqrt (n:ℝ)))
        nlinarith [congrArg (fun z : ℝ => C*z) h1, congrArg (fun z : ℝ => C*z) h0]
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun n : ℕ => Real.sqrt ↑n)]
        simp
  have hdom (ω : Ω) (x : Z) :
      (if ¬ infi ω x ∧ occ R ω x ≤ δ*(R:ℝ)^2 then occ R ω x/(R:ℝ)^4 else 0) ≤
      (∑ n ∈ Finset.range N, F x n ω) / (R:ℝ)^4 := by
    split
    · rename_i hx
      apply div_le_div_of_nonneg_right _ (by positivity)
      let k := ((box R).filter (hit ω x)).card
      have hk : k ≤ N := Nat.le_floor hx.2
      calc
        occ R ω x = ∑ _n ∈ Finset.range k, (1:ℝ) := by simp [k, occ]
        _ ≤ ∑ n ∈ Finset.range k, F x n ω := by
          refine Finset.sum_le_sum fun n hmem => ?_
          have hlt := Finset.mem_range.mp hmem
          have hw : ω ∈ A x n := by
            refine ⟨hx.1, fun j hj hlt' heq => ?_⟩
            have hle : k ≤ j := horb ω x j hj heq
            omega
          exact le_of_eq (Set.indicator_of_mem (subset_toMeasurable μ _ hw) (fun _ => (1:ℝ))).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun n _ _ => hn x n ω)
    · exact div_nonneg (Finset.sum_nonneg fun n _ => hn x n ω) (by positivity)
  have hgi (x : Z) : Integrable
      (fun ω => (∑ n ∈ Finset.range N, F x n ω)/(R:ℝ)^4) μ :=
    (integrable_finsetSum _ fun n _ => hi x n).div_const _
  have hc : ((box R).card:ℝ) ≤ (2*(R:ℝ))^3 := by
    have h : (box R).card ≤ (R+1)^3 := by
      unfold box
      refine Finset.card_image_le.trans ?_
      simp [Fintype.card_fun]
    have hh : (R:ℝ) + 1 ≤ 2*R := by
      have : (1:ℝ) ≤ R := by exact_mod_cast hR
      linarith
    exact le_trans (by exact_mod_cast h : ((box R).card:ℝ) ≤ ((R:ℝ)+1)^3)
      (pow_le_pow_left₀ (by positivity) hh 3)
  have hs : Real.sqrt N ≤ Real.sqrt δ * R := by
    have hN : (N:ℝ) ≤ δ*(R:ℝ)^2 := Nat.floor_le (by positivity)
    simpa only [Real.sqrt_mul hδ.le, Real.sqrt_sq hpos.le] using Real.sqrt_le_sqrt hN
  calc
    _ ≤ ∫ ω, ∑ x ∈ box R, (∑ n ∈ Finset.range N, F x n ω)/(R:ℝ)^4 ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
        (integrable_finsetSum _ fun x _ => hgi x)
        (Filter.Eventually.of_forall fun ω => Finset.sum_le_sum fun x _ => hdom ω x)
      refine Finset.sum_nonneg fun x _ => ?_
      dsimp only [occ]
      split <;> positivity
    _ ≤ ∑ _x ∈ box R, (2*C*Real.sqrt N)/(R:ℝ)^4 := by
      rw [integral_finsetSum _ (fun x _ => hgi x)]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [integral_div]
      exact div_le_div_of_nonneg_right (hsum x) (by positivity)
    _ ≤ (2*(R:ℝ))^3 * ((2*C*(Real.sqrt δ * R))/(R:ℝ)^4) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul hc (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by field_simp; ring
