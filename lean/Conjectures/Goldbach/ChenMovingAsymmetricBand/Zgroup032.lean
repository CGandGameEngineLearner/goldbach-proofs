import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.RhShortIntervalLarge
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Main

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Selberg
section
/- Extracted from Conjectures.Goldbach.WindowPowerException by zhu-chen,
   Apache-2.0. Only the character variance proof is retained, to avoid
   overlapping declaration names in unrelated Goldbach imports. -/
namespace ChenMoving.Interval
namespace WindowGrhSpectral
open Finset MeasureTheory
open scoped Classical
noncomputable section
/-- A unit-window multiplicity bound controls the Poisson row at every scale up to one. -/
theorem poisson_packing {ι : Type*} (S : Finset ι) (γ w : ι → ℝ)
    (hw : ∀ j ∈ S, 0 ≤ w j) {M : ℝ} (hM : 0 ≤ M)
    (localMass : ∀ c : ℝ, ∑ j ∈ S.filter (fun j => |γ j-c| ≤ 1), w j ≤ M)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (t : ℝ) :
    ∑ j ∈ S, w j * (4 / (4 + (a*(t-γ j))^2)) ≤ 32*M/a := by
  classical
  let b (j : ι) := ⌊|γ j-t|⌋₊
  let K := S.sup b + 1
  let f (k : ℕ) : ℝ := 1/(1+a*k)
  have dec (k : ℕ) : 0 ≤ f k - f (k+1) := by
    apply sub_nonneg.mpr
    dsimp [f]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have telesc (n : ℕ) : ∑ k ∈ range n, (f k-f (k+1)) = f 0-f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  have inside {j : ι} {k : ℕ} (hj : b j = k) :
      (k : ℝ) ≤ |γ j-t| ∧ |γ j-t| < k+1 := by
    subst k
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have layer (k : ℕ) :
      ∑ j ∈ S.filter (fun j => b j = k), w j ≤ 2*M := by
    let L := S.filter (fun j => |γ j-(t-k)| ≤ 1)
    let R := S.filter (fun j => |γ j-(t+k)| ≤ 1)
    have sub : S.filter (fun j => b j = k) ⊆ L ∪ R := by
      intro j hj
      obtain ⟨hj,hb⟩ := mem_filter.mp hj
      obtain ⟨lo,hi⟩ := inside hb
      by_cases dir : 0 ≤ γ j-t
      · rw [abs_of_nonneg dir] at lo hi
        exact mem_union_right _ (mem_filter.mpr ⟨hj,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
      · rw [abs_of_neg (lt_of_not_ge dir)] at lo hi
        exact mem_union_left _ (mem_filter.mpr ⟨hj,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
    have un (j) (hj : j ∈ L ∪ R) : j ∈ S := by
      rcases mem_union.mp hj with h|h <;> exact (mem_filter.mp h).1
    calc
      _ ≤ ∑ j ∈ L ∪ R, w j := sum_le_sum_of_subset_of_nonneg sub (fun j hj _ => hw _ (un j hj))
      _ ≤ (∑ j ∈ L, w j) + ∑ j ∈ R, w j := by
        have h0 : 0 ≤ ∑ j ∈ L ∩ R, w j := sum_nonneg (fun j hj => hw _ (mem_filter.mp ((mem_inter.mp hj).1)).1)
        have he : (∑ j ∈ L ∪ R, w j) + (∑ j ∈ L ∩ R, w j) = (∑ j ∈ L, w j) + ∑ j ∈ R, w j := sum_union_inter
        linarith only [he,h0]
      _ ≤ 2*M := by linarith only [localMass (t-k),localMass (t+k)]
  have point {j : ι} {k : ℕ} (hb : b j=k) :
      4/(4+(a*(t-γ j))^2) ≤ 16/a*(f k-f (k+1)) := by
    obtain ⟨lo,_⟩ := inside hb
    let v := a*|γ j-t|
    have hv : 0 ≤ v := mul_nonneg ha.le (abs_nonneg _)
    have hsq : (a*(t-γ j))^2 = v^2 := by
      dsimp [v]; rw [mul_pow,mul_pow,sq_abs]; ring
    have u : a*k ≤ v := mul_le_mul_of_nonneg_left lo ha.le
    have ku : 0 ≤ a*k := by positivity
    have h₁ : 0 < 1+a*k := by positivity
    have h₂ : 0 < 1+a*((k:ℝ)+1) := by positivity
    have hprod : (1+a*k)*(1+a*((k:ℝ)+1)) ≤ (1+v)*(2+v) := by
      apply mul_le_mul (by linarith) (by nlinarith only [u,ha1]) h₂.le (by linarith)
    rw [hsq]
    have eq : 16/a*(f k-f (k+1))=16/((1+a*k)*(1+a*((k:ℝ)+1))) := by
      dsimp [f]
      push_cast
      field_simp [ha.ne', h₁.ne', h₂.ne'] <;> ring
    rw [eq,div_le_div_iff₀ (by positivity) (mul_pos h₁ h₂)]
    nlinarith only [hprod,sq_nonneg (v-1)]
  have hm : ∀ j ∈ S, b j ∈ range K := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (le_sup hj))
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ k ∈ range K, (2*M)*(16/a*(f k-f (k+1))) := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ j ∈ S.filter (fun j => b j=k), w j*(16/a*(f k-f (k+1))) := by
          apply sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left (point (mem_filter.mp hj).2) (hw _ (mem_filter.mp hj).1)
        _ = (∑ j ∈ S.filter (fun j => b j=k), w j)*(16/a*(f k-f (k+1))) := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (layer k) (mul_nonneg (by positivity) (dec k))
    _ = (2*M*(16/a))*(f 0-f K) := by simp_rw [← mul_assoc]; rw [← mul_sum,telesc]
    _ ≤ 32*M/a := by
      have hp : 0 ≤ f K := by dsimp [f]; positivity
      have hle : f 0-f K ≤ 1 := by simpa [f] using hp
      calc _ ≤ (2*M*(16/a))*1 := mul_le_mul_of_nonneg_left hle (by positivity)
           _ = _ := by ring

open GoldbachShortInterval GoldbachDensityProgression
/-- The increment multiplier decays at high ordinate and remains bounded at the central zero. -/
theorem increment_weight_kernel {δ : ℝ} (hp : 0<δ) (h1 : δ≤1) {ρ : ℂ}
    (hρ : ρ.re=1/2) :
    ‖zeroIncrementWeight δ ρ‖^2 ≤ 4*δ^2*(4/(4+(δ*(0-ρ.im))^2)) := by
  have hδ := zeroIncrementWeight_norm_le_delta hp.le hρ
  have hr : ρ ≠ 0 := by intro h; simp [h] at hρ
  have hn : ‖(((1+δ:ℝ):ℂ)^ρ)-1‖ ≤ 3 := by
    have h := norm_sub_le (((1+δ:ℝ):ℂ)^ρ) (1:ℂ)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<1+δ),hρ,← Real.sqrt_eq_rpow,norm_one] at h
    linarith [Real.sq_sqrt (by linarith : 0≤1+δ),sq_nonneg (Real.sqrt (1+δ)-2)]
  have hγ : ‖zeroIncrementWeight δ ρ‖*|ρ.im| ≤ 3 := calc
    _ ≤ ‖zeroIncrementWeight δ ρ‖*‖ρ‖ := by gcongr; exact Complex.abs_im_le_norm _
    _ = ‖(((1+δ:ℝ):ℂ)^ρ)-1‖ := by rw [zeroIncrementWeight,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hr)]
    _ ≤ _ := hn
  have hA := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  have hB := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hγ 2
  rw [mul_pow,sq_abs] at hB
  rw [mul_div_assoc',le_div_iff₀ (by positivity)]
  nlinarith only [hA,mul_le_mul_of_nonneg_left hB (sq_nonneg δ),sq_nonneg δ]

noncomputable def zeroCopies {q : ℕ} (χ : DirichletCharacter ℂ q) [NeZero q]
    (S : Finset ℂ) : Finset ((_:ℂ) × ℕ) :=
  S.sigma (fun ρ => range (analyticOrderNatAt χ.LFunction ρ))

theorem sum_zeroCopies {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℂ)
    {A : Type*} [AddCommMonoid A] (f : ℂ → A) :
    (∑ i ∈ zeroCopies χ S, f i.1) = ∑ ρ ∈ S, analyticOrderNatAt χ.LFunction ρ • f ρ := by
  simp [zeroCopies,Finset.sum_sigma]

/-- Multiplicity is retained at each zero, including a possible central zero. -/
theorem copies_unit_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (grh : ∀ z : ℂ, 0<z.re → z.re<1 → χ.LFunction z=0 → z.re=1/2)
    (S : Finset ℂ) {T : ℝ} (hT : 0≤T)
    (hS : ∀ ρ ∈ S, 0<ρ.re ∧ ρ.re<1 ∧ χ.LFunction ρ=0 ∧ |ρ.im|≤T) (t : ℝ) :
    (∑ i ∈ (zeroCopies χ S).filter (fun i => |i.1.im-t|≤1), (1:ℝ)) ≤
      (10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)) := by
  let B := S.filter (fun ρ => |ρ.im-t|≤1)
  have same : (zeroCopies χ S).filter (fun i => |i.1.im-t|≤1) = zeroCopies χ B := by
    ext i
    simp only [zeroCopies,Finset.mem_sigma,Finset.mem_filter,B]
    tauto
  rw [same,sum_zeroCopies χ B (fun _ => (1:ℝ))]
  simp only [nsmul_eq_mul,mul_one]
  have M0 : 0 ≤ (10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)) := by
    apply mul_nonneg (by positivity)
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast q.pos_of_neZero) (by linarith)
  rcases B.eq_empty_or_nonempty with hb | ⟨z,hz⟩
  · simpa [hb] using M0
  have c := primitive_character_window_count χ hp t B grh (fun ρ hρ => by
    obtain ⟨inS,dist⟩ := mem_filter.mp hρ
    obtain ⟨a,b,c,_⟩ := hS _ inS
    exact ⟨a,b,c,dist⟩)
  apply c.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hq : (0:ℝ)<q := Nat.cast_pos.mpr q.pos_of_neZero
  apply Real.log_le_log (by positivity)
  apply mul_le_mul_of_nonneg_left _ hq.le
  obtain ⟨ins,dist⟩ := mem_filter.mp hz
  have hdist : |t| ≤ |t-z.im|+|z.im| := by simpa using abs_add_le (t-z.im) z.im
  rw [abs_sub_comm] at dist
  linarith [(hS _ ins).2.2.2]

/-- Finite-truncation Selberg energy for any primitive Dirichlet character.
This concerns the actual zeros with their analytic multiplicities. -/
theorem primitive_increment_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (grh : ∀ z : ℂ, 0<z.re → z.re<1 → χ.LFunction z=0 → z.re=1/2)
    (S : Finset ℂ) {x δ T : ℝ} (hx : 1≤x) (hδ : 0<δ) (hδ1 : δ≤1) (hT : 0≤T)
    (hS : ∀ ρ ∈ S, 0<ρ.re ∧ ρ.re<1 ∧ χ.LFunction ρ=0 ∧ |ρ.im|≤T) :
    (∫ y : ℝ in 1..x, ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
      (zeroIncrementWeight δ ρ * (y:ℂ)^ρ)‖^2) ≤
      4096*x^2*δ*((10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)))^2 := by
  let U := zeroCopies χ S
  let M := (10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T))
  let γ (i : (_:ℂ) × ℕ) := i.1.im
  let a (i : (_:ℂ) × ℕ) := zeroIncrementWeight δ i.1
  have line (i) (hi : i∈U) : i.1.re = 1/2 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hS _ (mem_sigma.mp hi).1
    exact grh _ h₁ h₂ h₃
  have hM : 0 ≤ M := by
    dsimp [M]
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q.pos_of_neZero) (by linarith))
  have dens (c : ℝ) := copies_unit_bound χ hp grh S hT hS c
  have pack {d : ℝ} (hd : 0<d) (hd1 : d≤1) (t : ℝ) :
      ∑ i ∈ U, 4/(4+(d*(t-γ i))^2) ≤ 32*M/d := by
    simpa only [one_mul] using poisson_packing U γ (fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
      hM dens hd hd1 t
  have row (i : (_:ℂ) × ℕ) : ∑ j ∈ U, 4/(4+(γ i-γ j)^2) ≤ 32*M := by
    simpa only [one_mul,div_one] using pack (d:=1) zero_lt_one le_rfl (γ i)
  have co : ∑ i ∈ U, ‖a i‖^2 ≤ 4*δ^2*(32*M/δ) := calc
    _ ≤ ∑ i ∈ U, 4*δ^2*(4/(4+(δ*(0-γ i))^2)) :=
      sum_le_sum (fun i hi => increment_weight_kernel hδ hδ1 (line i hi))
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (pack hδ hδ1 0) (by positivity)
  have hP := critical_line_physical_energy_le U a (fun i => i.1) line hx
  have conv (y : ℝ) : ∑ i ∈ U, a i*(y:ℂ)^i.1 =
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ)*(zeroIncrementWeight δ ρ*(y:ℂ)^ρ) := by
    simpa only [U,a,nsmul_eq_mul] using sum_zeroCopies χ S (fun z => zeroIncrementWeight δ z*(y:ℂ)^z)
  simp_rw [conv] at hP
  apply hP.trans
  calc
    _ ≤ x^2*(∑ i ∈ U, ‖a i‖^2*(32*M)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (row i) (sq_nonneg _))
    _ = x^2*((∑ i ∈ U, ‖a i‖^2)*(32*M)) := by rw [sum_mul]
    _ ≤ x^2*((4*δ^2*(32*M/δ))*(32*M)) := by gcongr
    _ = _ := by dsimp only [M]; field_simp [hδ.ne']; ring

end
end WindowGrhSpectral

/-! Uses the accepted GmSmoothedExplicitFormula of the Goldbach project with its exact triangular cutoff. -/
namespace WindowGrhSpectral
open Finset MeasureTheory GoldbachShortInterval GoldbachDensityProgression
open scoped Classical
noncomputable section
theorem primitive_tapered_energy {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (grh : ∀ z : ℂ, 0<z.re → z.re<1 → χ.LFunction z=0 → z.re=1/2)
    (S : Finset ℂ) (v : ℂ → ℂ) {B : ℝ} (hB : 0≤B) (hv : ∀ z∈S, ‖v z‖ ≤ B)
    {x δ T : ℝ} (hx : 1≤x) (hδ : 0<δ) (hδ1 : δ≤1) (hT : 0≤T)
    (hS : ∀ ρ ∈ S, 0<ρ.re ∧ ρ.re<1 ∧ χ.LFunction ρ=0 ∧ |ρ.im|≤T) :
    (∫ y : ℝ in 1..x, ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
      (v ρ * zeroIncrementWeight δ ρ * (y:ℂ)^ρ)‖^2) ≤
      4096*B^2*x^2*δ*((10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)))^2 := by
  let U := zeroCopies χ S
  let M := (10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T))
  let γ (i : (_:ℂ) × ℕ) := i.1.im
  let a (i : (_:ℂ) × ℕ) := v i.1 * zeroIncrementWeight δ i.1
  have line (i) (hi : i∈U) : i.1.re = 1/2 := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hS _ (mem_sigma.mp hi).1
    exact grh _ h₁ h₂ h₃
  have hM : 0 ≤ M := by
    dsimp [M]
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q.pos_of_neZero) (by linarith))
  have dens (c : ℝ) := copies_unit_bound χ hp grh S hT hS c
  have pack {d : ℝ} (hd : 0<d) (hd1 : d≤1) (t : ℝ) :
      ∑ i ∈ U, 4/(4+(d*(t-γ i))^2) ≤ 32*M/d := by
    simpa only [one_mul] using poisson_packing U γ (fun _ => (1:ℝ)) (fun _ _ => zero_le_one)
      hM dens hd hd1 t
  have row (i : (_:ℂ) × ℕ) : ∑ j ∈ U, 4/(4+(γ i-γ j)^2) ≤ 32*M := by
    simpa only [one_mul,div_one] using pack (d:=1) zero_lt_one le_rfl (γ i)
  have co : ∑ i ∈ U, ‖a i‖^2 ≤ (B^2*(4*δ^2))*(32*M/δ) := calc
    _ ≤ ∑ i ∈ U, (B^2*(4*δ^2))*(4/(4+(δ*(0-γ i))^2)) := by
      apply sum_le_sum
      intro i hi
      dsimp only [a]
      rw [norm_mul,mul_pow,mul_assoc]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hv _ (mem_sigma.mp hi).1) 2)
        (increment_weight_kernel hδ hδ1 (line i hi)) (sq_nonneg _) (sq_nonneg _)
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (pack hδ hδ1 0) (by positivity)
  have hP := critical_line_physical_energy_le U a (fun i => i.1) line hx
  have conv (y : ℝ) : ∑ i ∈ U, a i*(y:ℂ)^i.1 =
        ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ)*(v ρ*zeroIncrementWeight δ ρ*(y:ℂ)^ρ) := by
    simpa only [U,a,nsmul_eq_mul] using sum_zeroCopies χ S (fun z => v z*zeroIncrementWeight δ z*(y:ℂ)^z)
  simp_rw [conv] at hP
  apply hP.trans
  calc
    _ ≤ x^2*(∑ i ∈ U, ‖a i‖^2*(32*M)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
      exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (row i) (sq_nonneg _))
    _ = x^2*((∑ i ∈ U, ‖a i‖^2)*(32*M)) := by rw [sum_mul]
    _ ≤ x^2*(((B^2*(4*δ^2))*(32*M/δ))*(32*M)) := by gcongr
    _ = _ := by dsimp only [M]; field_simp [hδ.ne']; ring

noncomputable def cutoff (η u : ℝ) : ℝ :=
  if u ≤ -η then 1 else if u ≤ 0 then 1-(u+η)^2/(2*η^2)
  else if u<η then (η-u)^2/(2*η^2) else 0

noncomputable def taperedPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (η y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊Real.exp η*y⌋₊,
    ((ArithmeticFunction.vonMangoldt n * cutoff η (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod q)

noncomputable def multiplier (η : ℝ) (s : ℂ) : ℂ :=
  ((Complex.exp (((η/2:ℝ):ℂ)*s)-Complex.exp (((-(η/2):ℝ):ℂ)*s))/((η:ℂ)*s))^2

noncomputable def truncation (q : ℕ) (η T y : ℝ) : ℝ :=
  32*Real.sqrt y*Real.exp (η/2)*(Real.log ((q:ℝ)*T)+6)/(η^2*T^2) +
  16*(Real.log ((q:ℝ)*y/η)+4)^2

theorem multiplier_bound {η : ℝ} (he : 0<η) {z : ℂ} (hz : z.re=1/2) :
    ‖multiplier η z‖ ≤ Real.exp (η/2) := by
  have nz : z ≠ 0 := by rintro rfl; norm_num at hz
  obtain ⟨eqn,bound⟩ := Conjectures.Goldbach.GmSmoothingKernelMellin η z he nz
  unfold multiplier
  rw [← eqn]
  have h := bound.trans (min_le_left ..)
  simpa only [hz,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_one_div] using h

theorem truncation_mono {q : ℕ} (hq : 2≤q) {η T y Y : ℝ} (he : 0<η) (he1 : η≤1/2)
    (hT : 2≤T) (hy : 2≤y) (h : y≤Y) : truncation q η T y ≤ truncation q η T Y := by
  have qr : (2:ℝ)≤q := by exact_mod_cast hq
  have q0 : (0:ℝ)<q := by linarith
  have l1 : 0≤Real.log ((q:ℝ)*T) := Real.log_nonneg (by nlinarith [mul_nonneg (by linarith : 0≤(q:ℝ)-2) (by linarith : 0≤T-2)])
  have ly : 0≤Real.log ((q:ℝ)*y/η) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ he).mpr
    nlinarith [mul_nonneg (by linarith : 0≤(q:ℝ)-2) (by linarith : 0≤y-2)]
  unfold truncation
  gcongr
  all_goals first | positivity | linarith | apply Real.log_le_log (by positivity); gcongr

theorem tapered_character_increment
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : 2≤q)
    {η T δ x : ℝ} (he : 0<η) (he1 : η≤1/2) (hT : 2≤T) (hd : 0<δ) (hd1 : δ≤1) (hx : 2≤x) :
    ∃ S : Finset ℂ,
      (∀ ρ, ρ∈S ↔ 0<ρ.re ∧ ρ.re<1 ∧ |ρ.im|≤T ∧ χ.LFunction ρ=0) ∧
      (∀ y ∈ Set.Icc 2 x,
        ‖(taperedPsi χ η ((1+δ)*y)-taperedPsi χ η y) +
          ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
            (multiplier η ρ * zeroIncrementWeight δ ρ * (y:ℂ)^ρ)‖ ≤ 2*truncation q η T (2*x)) ∧
      (∫ y : ℝ in 1..x, ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) *
          (multiplier η ρ * zeroIncrementWeight δ ρ * (y:ℂ)^ρ)‖^2) ≤
        4096*(Real.exp (η/2))^2*x^2*δ*((10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)))^2 := by
  classical
  let P (S : Finset ℂ) (y : ℝ) := ∑ ρ ∈ S,
    (analyticOrderNatAt χ.LFunction ρ : ℂ)*(y:ℂ)^ρ*multiplier η ρ/ρ
  have form (y : ℝ) (y2 : 2≤y) : ∃ Z : Finset ℂ,
      (∀ ρ, ρ∈Z ↔ 0<ρ.re ∧ ρ.re<1 ∧ |ρ.im|≤T ∧ χ.LFunction ρ=0) ∧
      ‖taperedPsi χ η y+P Z y‖ ≤ truncation q η T y :=
    Conjectures.Goldbach.GmSmoothedExplicitFormula grh q χ hq hp y η T y2 he he1 hT
  obtain ⟨S,memS,_⟩ := form 2 le_rfl
  have regular (y : ℝ) (y2 : 2≤y) : ‖taperedPsi χ η y+P S y‖ ≤ truncation q η T y := by
    obtain ⟨Z,mZ,bound⟩ := form y y2
    rwa [show Z=S from Finset.ext (fun ρ => (mZ ρ).trans (memS ρ).symm)] at bound
  have sr (ρ) (hρ : ρ∈S) : ρ.re=1/2 := by
    obtain ⟨a,b,_,c⟩ := (memS ρ).mp hρ
    exact line q χ ρ a b c
  refine ⟨S,memS,?_,?_⟩
  · intro y hy
    have y0 : 0<y := by linarith [hy.1]
    have dy0 : 0≤δ*y := mul_nonneg hd.le y0.le
    have dy2 : 2≤(1+δ)*y := by linarith only [hy.1,dy0]
    have dyX : (1+δ)*y≤2*x := (mul_le_mul_of_nonneg_right (by linarith : 1+δ≤2) y0.le).trans (by linarith [hy.2])
    have hpow (ρ : ℂ) : ((((1+δ)*y:ℝ):ℂ)^ρ) = (((1+δ:ℝ):ℂ)^ρ)*((y:ℂ)^ρ) := by
      simpa only [Complex.ofReal_mul] using Complex.mul_cpow_ofReal_nonneg (by linarith : 0≤1+δ) y0.le ρ
    have hpairs : (P S ((1+δ)*y)-P S y) = ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ:ℂ) *
        (multiplier η ρ * zeroIncrementWeight δ ρ * (y:ℂ)^ρ) := by
      dsimp only [P]; rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro ρ _
      rw [hpow,zeroIncrementWeight]; ring
    rw [←hpairs,show taperedPsi χ η ((1+δ)*y)-taperedPsi χ η y + (P S ((1+δ)*y)-P S y) =
        (taperedPsi χ η ((1+δ)*y)+P S ((1+δ)*y))-(taperedPsi χ η y+P S y) by abel]
    apply (norm_sub_le ..).trans
    linarith only [regular _ dy2,regular _ hy.1,truncation_mono hq he he1 hT dy2 dyX,
      truncation_mono hq he he1 hT hy.1 (by linarith [hy.2] : y≤2*x)]
  · apply primitive_tapered_energy χ hp (line q χ) S (multiplier η) (Real.exp_pos _).le
      (fun z hz => multiplier_bound he (sr z hz)) (by linarith) hd hd1 (by linarith)
    intro ρ hr
    obtain ⟨a,b,c,d⟩ := (memS ρ).mp hr
    exact ⟨a,b,d,c⟩

open ArithmeticFunction
noncomputable def sharpPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, (vonMangoldt n:ℂ)*χ (n:ZMod q)

theorem cutoff_between {η : ℝ} (hp : 0<η) (u : ℝ) :
    0 ≤ cutoff η u ∧ cutoff η u ≤ 1 := by
  unfold cutoff
  split_ifs with h₁ h₂ h₃
  · norm_num
  · push Not at h₁
    have hA := pow_le_pow_left₀ (by linarith : 0≤u+η) (by linarith : u+η≤η) 2
    have hp2 : 0<2*η^2 := by positivity
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hp2).mpr
      nlinarith
    · exact sub_le_self _ (by positivity)
  · push Not at h₂
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity : 0 < 2*η^2)).mpr
      have hA := pow_le_pow_left₀ (by linarith : 0≤η-u) (by linarith : η-u≤η) 2
      nlinarith
  · norm_num

/-- If the taper transition is shorter than one integer, its cost is one log. -/
theorem taper_to_sharp {q : ℕ} (χ : DirichletCharacter ℂ q) {η y : ℝ}
    (he : 0<η) (hy : 2≤y) (thin : Real.exp η*y - Real.exp (-η)*y < 1) :
    ‖sharpPsi χ y - taperedPsi χ η y‖ ≤ Real.log (Real.exp η*y) := by
  classical
  let A := Icc 1 ⌊Real.exp η*y⌋₊
  let w (n : ℕ) : ℝ := if (n:ℝ)≤y then 1 else 0
  let f (n : ℕ) : ℂ := ((vonMangoldt n * (w n-cutoff η (Real.log ((n:ℝ)/y))):ℝ):ℂ)*χ (n:ZMod q)
  have y0 : 0<y := by linarith
  have e1 : 1≤Real.exp η := Real.one_le_exp he.le
  have ye : y≤Real.exp η*y := le_mul_of_one_le_left y0.le e1
  have base : sharpPsi χ y = ∑ n ∈ A, ((vonMangoldt n*w n:ℝ):ℂ)*χ (n:ZMod q) := by
    dsimp [sharpPsi,w]
    symm
    calc
      _ = ∑ n ∈ A.filter (fun n : ℕ => (n:ℝ)≤y), (vonMangoldt n:ℂ)*χ (n:ZMod q) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n _
        split_ifs <;> simp_all
      _ = _ := by
        congr 1
        ext n
        simp only [A,mem_filter,mem_Icc]
        have hfloor := Nat.floor_mono ye
        rw [←Nat.le_floor_iff y0.le]
        omega
  have err : sharpPsi χ y - taperedPsi χ η y = ∑ n ∈ A, f n := by
    rw [base]; unfold taperedPsi
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    dsimp [f]; push_cast; ring
  let B := A.filter (fun n : ℕ => Real.exp (-η)*y < n)
  have outside (n : ℕ) (hn : n∈A) (hb : n∉B) : f n=0 := by
    have n0 : 0<(n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
    have lo : (n:ℝ)≤Real.exp (-η)*y := by
      by_contra! h
      exact hb (mem_filter.mpr ⟨hn,h⟩)
    have nY : (n:ℝ)≤y := lo.trans (mul_le_of_le_one_left y0.le (Real.exp_le_one_iff.mpr (by linarith)))
    have lg : Real.log ((n:ℝ)/y) ≤ -η := (Real.log_le_iff_le_exp (div_pos n0 y0)).mpr ((div_le_iff₀ y0).mpr lo)
    simp [f,w,cutoff,lg,nY]
  have unique {a b : ℕ} (ha : a∈B) (hb : b∈B) : a=b := by
    suffices ∀ a∈B, ∀ b∈B, a≤b from le_antisymm (this a ha b hb) (this b hb a ha)
    intro a ha b hb
    obtain ⟨ha,alo⟩ := mem_filter.mp ha
    obtain ⟨hb,blo⟩ := mem_filter.mp hb
    have aup := (Nat.le_floor_iff (by positivity : 0≤Real.exp η*y)).mp (mem_Icc.mp ha).2
    have bhe : (a:ℝ)<(b:ℝ)+1 := by linarith only [aup,blo,thin]
    exact Nat.le_of_lt_succ (by exact_mod_cast bhe)
  have logpos : 0≤Real.log (Real.exp η*y) := Real.log_nonneg (by linarith)
  rw [err,←sum_subset (s₁:=B) (s₂:=A) (filter_subset ..) (fun n ha hb => outside n ha hb)]
  rcases B.eq_empty_or_nonempty with hb | ⟨k,hk⟩
  · simpa [hb] using logpos
  have bs : B={k} := by
    ext n
    simp only [mem_singleton]
    exact ⟨fun h => unique h hk, fun h => h ▸ hk⟩
  rw [bs,sum_singleton]
  have χle : ‖χ (k:ZMod q)‖≤1 := χ.norm_le_one _
  obtain ⟨g0,g1⟩ := cutoff_between he (Real.log ((k:ℝ)/y))
  have dif : |w k-cutoff η (Real.log ((k:ℝ)/y))|≤1 := by
    dsimp [w]; split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  have kup := (Nat.le_floor_iff (by positivity : 0≤Real.exp η*y)).mp (mem_Icc.mp (mem_filter.mp hk).1).2
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hk).1).1
  calc
    ‖f k‖ = vonMangoldt k * (|w k-cutoff η (Real.log ((k:ℝ)/y))| * ‖χ (k:ZMod q)‖) := by
      dsimp [f]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (vonMangoldt_nonneg (n:=k)),mul_assoc]
    _ ≤ vonMangoldt k*1 := mul_le_mul_of_nonneg_left
      (by simpa using mul_le_mul dif χle (norm_nonneg _) zero_le_one) (vonMangoldt_nonneg (n:=k))
    _ ≤ _ := by rw [mul_one]; exact vonMangoldt_le_log.trans (Real.log_le_log kp kup)

/-- With polynomial-scale tapering, both endpoints have a transition shorter than one integer. -/
theorem taper_width {η x y : ℝ} (he : 0<η) (he1 : η≤1/2) (hy : 0≤y)
    (hyx : y≤2*x) (small : 6*η*x < 1) :
    Real.exp η*y - Real.exp (-η)*y < 1 := by
  have hu : Real.exp η ≤ 1+2*η := by
    apply (Real.exp_bound_div_one_sub_of_interval he.le (by linarith)).trans
    apply (div_le_iff₀ (by linarith : 0<1-η)).2
    nlinarith only [mul_nonneg he.le (by linarith : 0≤1-2*η)]
  have hdiff : Real.exp η-Real.exp (-η) ≤ 3*η := by linarith only [hu,Real.one_sub_le_exp_neg η]
  rw [← sub_mul]
  exact ((mul_le_mul_of_nonneg_right hdiff hy).trans
    ((mul_le_mul_of_nonneg_left hyx (by positivity : 0≤3*η)).trans_eq (by ring))).trans_lt small

theorem sharpPsi_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Measurable (sharpPsi χ) := by
  let f (k : ℕ) := ∑ n ∈ Icc 1 k, (vonMangoldt n:ℂ)*χ (n:ZMod q)
  exact (measurable_of_countable f).comp measurable_id.nat_floor

/-- An L² comparison with a finite explicit-formula polynomial and a uniform remainder. -/
theorem compare_moment (F P : ℝ → ℂ) (hF : Measurable F) (hP : Continuous P) {x U B : ℝ} (hx : 2≤x)
    (pt : ∀ y ∈ Set.Icc 2 x, ‖F y + P y‖ ≤ U)
    (energy : (∫ y : ℝ in 1..x, ‖P y‖^2) ≤ B) :
    (∫ y : ℝ in 2..x, ‖F y‖^2) ≤ 2*B + 2*(x-2)*U^2 := by
  have p2 : Continuous (fun y => ‖P y‖^2) := hP.norm.pow 2
  have bound (y) (hy : y ∈ Set.Icc 2 x) : ‖F y‖^2 ≤ 2*‖P y‖^2+2*U^2 := by
    have h0 : ‖F y‖ ≤ ‖F y+P y‖+‖P y‖ := by simpa using norm_sub_le (F y + P y) (P y)
    have hle : ‖F y‖ ≤ U+‖P y‖ := by linarith only [h0,pt y hy]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hle 2,sq_nonneg (‖P y‖-U)]
  have pI : IntervalIntegrable (fun y => 2*‖P y‖^2) volume 2 x := (p2.const_mul 2).intervalIntegrable 2 x
  have cI : IntervalIntegrable (fun _ : ℝ => 2*U^2) volume 2 x := intervalIntegrable_const
  have gI := pI.add cI
  have fI : IntervalIntegrable (fun y => ‖F y‖^2) volume 2 x := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).2
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 gI).mono' (hF.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact bound y ⟨hy.1.le,hy.2⟩
  have enlarge : (∫ y in 2..x, ‖P y‖^2) ≤ ∫ y in 1..x, ‖P y‖^2 := intervalIntegral.integral_mono_interval
    (by norm_num) hx le_rfl (Filter.Eventually.of_forall fun y => sq_nonneg ‖P y‖) (p2.intervalIntegrable 1 x)
  calc
    _ ≤ ∫ y in 2..x, (2*‖P y‖^2+2*U^2) := intervalIntegral.integral_mono_on hx fI gI bound
    _ = 2*(∫ y in 2..x, ‖P y‖^2)+ (x-2)*(2*U^2) := by
      rw [intervalIntegral.integral_add pI cI,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ _ := by linarith only [energy,enlarge]

/-- A genuine sharp, rather than tapered, Dirichlet-character Selberg integral. -/
theorem primitive_sharp_moment
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : 2≤q)
    {η T δ x : ℝ} (he : 0<η) (he1 : η≤1/2) (hT : 2≤T) (hd : 0<δ) (hd1 : δ≤1) (hx : 2≤x)
    (small : 6*η*x < 1) :
    (∫ y : ℝ in 2..x, ‖sharpPsi χ ((1+δ)*y)-sharpPsi χ y‖^2) ≤
      8192*(Real.exp (η/2))^2*x^2*δ*((10/Real.log (23/22))*Real.log ((q:ℝ)*(3+T)))^2 +
        2*(x-2)*(2*truncation q η T (2*x)+2*Real.log (Real.exp η*(2*x)))^2 := by
  obtain ⟨S,hS,bias,energy⟩ := tapered_character_increment grh line χ hp hq he he1 hT hd hd1 hx
  let P (y : ℝ) := ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ:ℂ)*
      (multiplier η ρ*zeroIncrementWeight δ ρ*(y:ℂ)^ρ)
  have pC : Continuous P := by
    apply continuous_finsetSum
    intro ρ hρ
    obtain ⟨a,b,_,c⟩ := (hS ρ).mp hρ
    exact continuous_const.mul (continuous_const.mul (Complex.continuous_ofReal_cpow_const (by
      rw [line q χ ρ a b c]; norm_num)))
  have sharp (y : ℝ) (y2 : 2≤y) (yX : y≤2*x) :
      ‖sharpPsi χ y-taperedPsi χ η y‖ ≤ Real.log (Real.exp η*(2*x)) := by
    apply (taper_to_sharp χ he y2 (taper_width he he1 (by linarith) yX small)).trans
    apply Real.log_le_log (mul_pos (Real.exp_pos _) (by linarith))
    exact mul_le_mul_of_nonneg_left yX (Real.exp_pos _).le
  have pt (y : ℝ) (hy : y∈Set.Icc 2 x) :
      ‖(sharpPsi χ ((1+δ)*y)-sharpPsi χ y)+P y‖ ≤ 2*truncation q η T (2*x)+2*Real.log (Real.exp η*(2*x)) := by
    let z := (1+δ)*y
    have y0 : 0≤y := by linarith [hy.1]
    have z2 : 2≤z := by dsimp [z]; nlinarith only [hy.1,mul_nonneg hd.le y0]
    have zx : z≤2*x := (mul_le_mul_of_nonneg_right (by linarith : 1+δ≤2) y0).trans (by linarith [hy.2])
    let A := sharpPsi χ z-taperedPsi χ η z
    let B := (taperedPsi χ η z-taperedPsi χ η y)+P y
    let C := sharpPsi χ y-taperedPsi χ η y
    have eq : (sharpPsi χ z-sharpPsi χ y)+P y = A+B-C := by dsimp [A,B,C]; abel
    change ‖(sharpPsi χ z-sharpPsi χ y)+P y‖ ≤ _
    rw [eq]
    have a : ‖A‖ ≤ _ := sharp z z2 zx
    have b : ‖B‖ ≤ _ := bias y hy
    have c : ‖C‖ ≤ _ := sharp y hy.1 (by linarith [hy.2])
    linarith only [norm_sub_le (A+B) C,norm_add_le A B,a,b,c]
  have h := compare_moment (fun y => sharpPsi χ ((1+δ)*y)-sharpPsi χ y) P
    (((sharpPsi_measurable χ).comp (measurable_const.mul measurable_id)).sub (sharpPsi_measurable χ)) pC hx pt energy
  exact h.trans_eq (by ring)

end
end WindowGrhSpectral

/-! The Poisson-row summation and limiting argument here are adapted from the
accepted RhShortIntervalLarge module. The width and the physical cutoff are
independent here; the remainder of the limiting explicit formula stays explicit. -/
namespace WindowGrhPrincipal
open GoldbachShortInterval Finset MeasureTheory Set Filter Chebyshev Complex
open scoped Topology Interval Classical
noncomputable section
private theorem integral_le_of_ae_limit_majorant {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f l : α → ℝ) (g : ℕ → α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : Integrable f μ) (hf₀ : ∀ᵐ y ∂μ, 0 ≤ f y)
    (hg : ∀ n, Integrable (g n) μ) (hg₀ : ∀ n, ∀ᵐ y ∂μ, 0 ≤ g n y)
    (hbound : ∀ n, ∫ y, g n y ∂μ ≤ B)
    (hlim : ∀ᵐ y ∂μ, Tendsto (fun n => g n y) atTop (𝓝 (l y)) ∧ f y ≤ l y) :
    ∫ y, f y ∂μ ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ofReal_integral_eq_lintegral_ofReal hf hf₀]
  calc
    _ ≤ ∫⁻ y, liminf (fun n => ENNReal.ofReal (g n y)) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hlim] with y hy
      rw [(ENNReal.tendsto_ofReal hy.1).liminf_eq]
      exact ENNReal.ofReal_le_ofReal hy.2
    _ ≤ liminf (fun n => ∫⁻ y, ENNReal.ofReal (g n y) ∂μ) atTop :=
      lintegral_liminf_le' fun n => ENNReal.continuous_ofReal.aemeasurable.comp_aemeasurable
        (hg n).aemeasurable
    _ ≤ _ := by
      apply liminf_le_of_frequently_le'
      apply Frequently.of_forall
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (hg₀ n)]
      exact ENNReal.ofReal_le_ofReal (hbound n)

private theorem increment_spectral_sum {ι : Type*} (S : Finset ι) (γ : ι → ℝ) {δ : ℝ}
    (hd : 0 < δ) (hu : δ ≤ 1/10000000000000)
    (hrow : ∀ U : ℝ, 10^13 ≤ U → ∀ t : ℝ, |t| ≤ U →
      ∑ i ∈ S, zeroPoissonKernel (t-γ i) ≤ Real.log U) :
    (∑ i ∈ S, (zeroIncrementMajorant δ (γ i))^2 * ∑ j ∈ S, zeroPoissonKernel (γ i-γ j)) ≤
      2.22*δ*(Real.log (2.0001/δ))^2 := by
  let T := 2.0001/δ
  let w := fun i => ∑ j ∈ S, zeroPoissonKernel (γ i - γ j)
  let P := fun k : ℕ => ((2:ℝ)^(k+1)*T/3) * (Real.log ((2:ℝ)^(k+1)*T))^2
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₂ : 2*10^13 ≤ T := (le_div_iff₀ hd).2 (by linarith)
  have hP (k : ℕ) : (∑ i ∈ S.filter (fun i => |γ i| ≤ (2:ℝ)^(k+1)*T), w i) ≤ P k := by
    apply poisson_weighted_count_from_rows S γ hrow
    exact hT₂.trans (le_mul_of_one_le_left hT.le (one_le_pow₀ (by norm_num)))
  have hser : Summable (fun k : ℕ => (1/4 : ℝ)^k*P k) := by
    have eqn : (fun k : ℕ => (1/4 : ℝ)^k*P k) = layerMajorant T := by
      funext k
      simp only [P,layerMajorant,mul_assoc]
    rw [eqn]
    exact layerMajorant_summable hT (spectral_log_lower hd hu)
  apply (spectral_increment_majorant_le_cumulative S γ w hd hT
    (by dsimp [T]; field_simp) (fun i _ => sum_nonneg fun j _ => zeroPoissonKernel_nonneg _) P hP hser).trans
  simpa only [P,layerMajorant,mul_assoc,T] using spectral_layer_total hd hu



theorem zeta_variable_energy (hRH : RiemannHypothesis) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0)
    {x η δ : ℝ} (hx : 1 ≤ x) (hd : 0<δ) (hu : δ≤1/10000000000000) (hη : 0<η) (hη' : η ≤ 1/1000) :
    (∫ y : ℝ in 1..x, ‖smoothedZeroPolynomial S δ η y‖^2) ≤
      2.23 * δ * (Real.log (2.0001/δ))^2 * x^2 := by
  let C := zetaZeroCopies S
  let a (i : (_:ℂ) × ℕ) := zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1
  let w (i : (_:ℂ) × ℕ) := ∑ j ∈ C, zeroPoissonKernel (i.1.im-j.1.im)
  let A (i : (_:ℂ) × ℕ) := zeroIncrementMajorant δ i.1.im
  have hr (ρ : ℂ) (hρ : ρ ∈ S) : ρ.re = 1/2 := by
    obtain ⟨hpos,h1,hz⟩ := hS ρ hρ
    apply hRH ρ hz
    · rintro ⟨n,hn⟩
      have he := congrArg Complex.re hn
      norm_num [Complex.mul_re] at he
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    · intro h; simp [h] at h1
  have hrC (i) (hi : i∈C) : i.1.re=1/2 := hr i.1 (Finset.mem_sigma.mp hi).1
  have heq (y : ℝ) : smoothedZeroPolynomial S δ η y = ∑ i ∈ C, a i * (y:ℂ)^i.1 := by
    change _ = ∑ i ∈ zetaZeroCopies S, (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y:ℂ)^ρ) i.1
    rw [sum_zetaZeroCopies S (fun ρ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (y:ℂ)^ρ)]
    simp only [nsmul_eq_mul,smoothedZeroPolynomial]
  change 0 < δ at hd
  have hφ := critical_line_physical_energy_le C a (fun i => i.1) hrC (by linarith : 1≤x)
  simp_rw [← heq] at hφ
  have hW (i) : 0 ≤ w i := sum_nonneg fun j _ => zeroPoissonKernel_nonneg _
  have ha (i) (hi : i∈C) : ‖a i‖^2 ≤ 1.001^2 * A i^2 := by
    have h1 := zeroIncrementWeight_norm_le hd.le (by norm_num at hu ⊢; exact hu) (hrC i hi)
    have h2 := critical_smoothingFactor_norm hη hη' (hrC i hi)
    have hm := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    change ‖zeroIncrementWeight δ i.1 * perronSmoothingFactor η i.1‖^2 ≤ _
    rw [norm_mul, ← mul_pow, mul_comm (1.001:ℝ)]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm 2
  have hs := increment_spectral_sum C (fun i => i.1.im) hd hu
    (fun _ hU _ ht => riemannZeta_copies_poisson_row hRH S hS hU ht)
  change (∑ i ∈ C, A i^2*w i) ≤ _ at hs
  have hb : (∑ i ∈ C, ‖a i‖^2*w i) ≤ 1.001^2*(2.22*δ*(Real.log (2.0001/δ))^2) := calc
    _ ≤ ∑ i ∈ C, 1.001^2 * (A i^2*w i) := sum_le_sum fun i hi => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha i hi) (hW i)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  change _ ≤ x^2*(∑ i ∈ C, ‖a i‖^2*w i) at hφ
  apply hφ.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg x)).trans ?_)
  nlinarith only [mul_nonneg (mul_nonneg hd.le (sq_nonneg (Real.log (2.0001/δ)))) (sq_nonneg x)]



theorem psi_moment_transfer {x d : ℝ} (hd : 0<d) (hx : 1100000000000000000 ≤ x)
    (P : ℕ → ℝ → ℂ) (L : ℝ → ℂ) (hcont : ∀ n, Continuous (P n))
    (hpoly : ∀ n, (∫ y : ℝ in 1..x, ‖P n y‖^2) ≤
      2.23 * d * (Real.log (2.0001/d))^2 * x^2)
    (hlocal : ∀ᵐ y ∂volume.restrict (Icc (x/100) x),
      Tendsto (fun n => P n y) atTop (𝓝 (L y)) ∧
      ‖((psi ((1+d)*y)-psi y-d*y : ℝ) : ℂ) + L y‖ ≤ 0.5*(Real.log x)^2) :
    (∫ y : ℝ in x/100..x, (psi ((1+d)*y)-psi y-d*y)^2) ≤
      2.35*d*(Real.log (2.0001/d))^2*x^2 + 6*x*(Real.log x)^4 := by
  let e := 0.5*(Real.log x)^2
  let t := x/100
  let m := volume.restrict (Ioc t x)
  let E (y : ℝ) := psi ((1+d)*y)-psi y-d*y
  let G (n : ℕ) (y : ℝ) := 1.05*‖P n y‖^2+21*e^2
  let major (y : ℝ) := 1.05*‖L y‖^2+21*e^2
  let A := d*(Real.log (2.0001/d))^2*x^2
  have hx₀ : 0 ≤ x := by linarith
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith
  have htx : t ≤ x := by dsimp [t]; linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hI (n : ℕ) : Continuous (G n) := by dsimp [G]; fun_prop (disch := exact hcont _)
  have hdom (n : ℕ) : (∫ y : ℝ in t..x, ‖P n y‖^2) ≤ 2.23*A := by
    apply (intervalIntegral.integral_mono_interval ht₁ htx le_rfl
      (Eventually.of_forall fun _ => sq_nonneg _) ((hcont n).norm.pow 2 |>.intervalIntegrable 1 x)).trans
    simpa only [A,mul_assoc] using hpoly n
  have hpen : 21*e^2*x ≤ 6*x*(Real.log x)^4 := by
    dsimp only [e]
    nlinarith only [mul_nonneg hx₀ (pow_nonneg (sq_nonneg (Real.log x)) 2)]
  have hbound (n : ℕ) : ∫ y, G n y ∂m ≤ 2.35*A+6*x*(Real.log x)^4 := by
    change (∫ y in Ioc t x, G n y) ≤ _
    rw [← intervalIntegral.integral_of_le htx]
    have hi : IntervalIntegrable (fun y : ℝ => 1.05*‖P n y‖^2) volume t x :=
      (((hcont n).norm.pow 2).const_mul (1.05:ℝ)).intervalIntegrable t x
    have hc : IntervalIntegrable (fun _ : ℝ => 21*e^2) volume t x := intervalIntegrable_const
    dsimp only [G]
    rw [intervalIntegral.integral_add hi hc,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have ht₀ : 0 ≤ t := by linarith
    nlinarith only [hdom n,hpen,mul_nonneg (sq_nonneg e) ht₀,hA]
  have hlim : ∀ᵐ y ∂m, Tendsto (fun n => G n y) atTop (𝓝 (major y)) ∧ E y ^ 2 ≤ major y := by
    rw [← restrict_Ioc_eq_restrict_Icc] at hlocal
    filter_upwards [hlocal] with y hy
    refine ⟨((hy.1.norm.pow 2).const_mul (1.05:ℝ)).add_const _,?_⟩
    have htri : |E y| ≤ ‖L y‖+e := calc
      |E y| = ‖((E y : ℝ) : ℂ)‖ := by simp
      _ = ‖(((E y : ℝ) : ℂ) + L y) - L y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖((E y : ℝ) : ℂ) + L y‖+‖L y‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [show ‖((E y : ℝ) : ℂ)+L y‖ ≤ e from hy.2]
    have hs := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hs
    dsimp only [major]
    nlinarith only [hs,sq_nonneg (‖L y‖-20*e)]
  have hFatou := integral_le_of_ae_limit_majorant (fun y => E y^2) major G
    (B := 2.35*A+6*x*(Real.log x)^4) (by positivity) (psi_increment_sq_intervalIntegrable d t x).1
    (Eventually.of_forall fun _ => sq_nonneg _) (fun n => ((hI n).intervalIntegrable t x).1)
    (fun _ => Eventually.of_forall fun _ => by dsimp [G]; positivity) hbound hlim
  change (∫ y in t..x, E y^2) ≤ _
  rw [intervalIntegral.integral_of_le htx]
  apply hFatou.trans_eq
  dsimp only [A]
  ring



theorem principal_sharp_moment (hRH : RiemannHypothesis) {x δ : ℝ}
    (hx : 1100000000000000000≤x) (hd : 0<δ) (hu : δ≤1/10000000000000) :
    (∫ y : ℝ in x/100..x, (Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y-δ*y)^2) ≤
      2.35*δ*(Real.log (2.0001/δ))^2*x^2+6*x*(Real.log x)^4 := by
  obtain ⟨u,v,hul,hvl,hu₀,hv,hsafe,hH⟩ := exists_smoothed_contour_heights hRH
  let S := fun n => smoothedZeroCut (u n) (v n)
  let η := 1/(4*x)
  have hx₀ : 0 < x := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1/1000 := by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hδ : 0 ≤ δ := hd.le
  have hlocal := smoothedZeroPolynomial_ae_input hRH hx hδ (by linarith)
    hul hvl hu₀ hv hsafe zeta_logDeriv_left_bound
    (fun y hy => (hH hη hδ (show 1 ≤ y by linarith [hy.1])).1)
    (fun y hy => (hH hη hδ (show 1 ≤ y by linarith [hy.1])).2)
  apply psi_moment_transfer hd hx
    (fun n => smoothedZeroPolynomial (S n) δ η) (smoothedZeroLimit η δ)
  · exact fun n => smoothedZeroPolynomial_continuous (S n) δ η
      (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
  · intro n
    apply zeta_variable_energy hRH (S n) _ (by linarith) hd hu hη hη'
    intro ρ hρ
    obtain ⟨hr,_,_,hz⟩ := mem_smoothedZeroCut.mp hρ
    exact ⟨by linarith,by linarith,hz⟩
  · exact hlocal

end
end WindowGrhPrincipal

namespace WindowGrhFixed
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
/-- An exact averaging device converts relative-window variance to fixed-length variance.
The extra integration removes the dependence of the relative width on the window start. -/
theorem fixed_from_relative (F : ℝ → ℂ) (hm : Measurable F) {K X h B : ℝ}
    (hK : ∀ y, ‖F y‖ ≤ K) (hX : 0<X) (hh : 0<h) (hsmall : h≤X) (hB : 0≤B)
    (rel : ∀ d ∈ Icc (h/(4*X)) (3*h/X),
      (∫ y : ℝ in X..3*X, ‖F ((1+d)*y)-F y‖^2) ≤ B) :
    (∫ y : ℝ in X..2*X, ‖F (y+h)-F y‖^2) ≤ 36*B := by
  let D (y d : ℝ) := ‖F ((1+d)*y)-F y‖^2
  let A (y s : ℝ) := ‖F (y+s)-F y‖^2
  let l := h/(4*X)
  let u := 3*h/X
  have lu : l≤u := by dsimp [l,u]; field_simp; linarith
  have dm : Measurable (Function.uncurry D) :=
    ((hm.comp ((measurable_const.add measurable_snd).mul measurable_fst)).sub (hm.comp measurable_fst)).norm.pow_const 2
  have am : Measurable (Function.uncurry A) :=
    ((hm.comp (measurable_fst.add measurable_snd)).sub (hm.comp measurable_fst)).norm.pow_const 2
  have simple (a b : ℝ) : ‖F a-F b‖^2 ≤ (2*K)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith only [norm_sub_le (F a) (F b),hK a,hK b]
  have intD (y c e : ℝ) : IntervalIntegrable (D y) volume c e := by
    apply IntervalIntegrable.mono_fun' (g:=fun _ : ℝ => (2*K)^2) intervalIntegrable_const
    · exact (dm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => by change ‖‖F ((1+t)*y)-F y‖^2‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple ((1+t)*y) y)
  have intA (y c e : ℝ) : IntervalIntegrable (A y) volume c e := by
    apply IntervalIntegrable.mono_fun' (g:=fun _ : ℝ => (2*K)^2) intervalIntegrable_const
    · exact (am.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => by change ‖‖F (y+t)-F y‖^2‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple (y+t) y)
  have scaled (y a b : ℝ) (yp : 0<y) :
      (∫ s in a..b, A y s) = y*(∫ d in a/y..b/y, D y d) := by
    rw [← smul_eq_mul,← intervalIntegral.integral_comp_div (D y) yp.ne']
    apply intervalIntegral.integral_congr
    intro s _
    simp only [A,D,show (1+s/y)*y=y+s by field_simp]
  let J (y : ℝ) := ∫ d in l..u, D y d
  have row (y a b : ℝ) (yp : 0<y) (y3 : y≤3*X) (ab : a≤b) (al : l≤a/y) (bu : b/y≤u) :
      (∫ s in a..b, A y s) ≤ 3*X*J y := by
    rw [scaled y a b yp]
    have en : (∫ d in a/y..b/y, D y d) ≤ J y := intervalIntegral.integral_mono_interval al
      (div_le_div_of_nonneg_right ab yp.le) bu (Eventually.of_forall fun d => sq_nonneg _) (intD y l u)
    have posJ : 0≤J y := intervalIntegral.integral_nonneg lu (fun _ _ => sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left en yp.le).trans (mul_le_mul_of_nonneg_right y3 posJ)
  have point (y : ℝ) (hy : y∈Icc X (2*X)) :
      h*A y h ≤ 6*X*(J y+J (y+h)) := by
    have yp := hX.trans_le hy.1
    have zp : 0<y+h := add_pos yp hh
    have y3 : y≤3*X := by linarith [hy.2]
    have z3 : y+h≤3*X := by linarith [hy.2]
    have one (y s : ℝ) : A y h ≤ 2*(A y s + A (y+h) (s-h)) := by
      have eq : F (y+h)-F y = (F (y+s)-F y)-(F (y+h+(s-h))-F (y+h)) := by
        rw [show y+h+(s-h)=y+s by ring]; abel
      have hn : ‖F (y+h)-F y‖ ≤ ‖F (y+s)-F y‖+‖F (y+h+(s-h))-F (y+h)‖ := by
        calc _ = ‖(F (y+s)-F y)-(F (y+h+(s-h))-F (y+h))‖ := congrArg norm eq
             _ ≤ _ := norm_sub_le ..
      dsimp only [A]; nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,
        sq_nonneg (‖F (y+s)-F y‖-‖F (y+h+(s-h))-F (y+h)‖)]
    have ia := intA y (2*h) (3*h)
    have ib : IntervalIntegrable (fun s => A (y+h) (s-h)) volume (2*h) (3*h) := by
      simpa only [sub_eq_add_neg,neg_neg,add_assoc,neg_add_cancel,add_zero] using
        (intA (y+h) (2*h+(-h)) (3*h+(-h))).comp_add_right (-h)
    have hb := intervalIntegral.integral_mono_on (by linarith : 2*h≤3*h)
      (intervalIntegrable_const (a:=2*h) (b:=3*h) (c:=A y h) (μ:=volume))
      ((ia.add ib).const_mul 2) (fun s _ => one y s)
    have i2 : (∫ s in 2*h..3*h, A (y+h) (s-h)) = ∫ s in h..2*h, A (y+h) s := by
      simp only [sub_eq_add_neg, intervalIntegral.integral_comp_add_right,
        show 2*h+-h=h by ring,show 3*h+-h=2*h by ring]
    change (∫ _s : ℝ in 2*h..3*h, A y h) ≤ ∫ s : ℝ in 2*h..3*h, 2*(A y s + A (y+h) (s-h)) at hb
    rw [intervalIntegral.integral_const,smul_eq_mul,show 3*h-2*h=h by ring,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ia ib,i2] at hb
    have low (v : ℝ) (vp : 0<v) (v3 : v≤3*X) : l≤h/v := by
      dsimp [l]; apply div_le_div_of_nonneg_left hh.le vp; linarith
    have hi (v : ℝ) (vX : X≤v) : 3*h/v≤u := div_le_div_of_nonneg_left (by positivity) hX vX
    have bound1 := row y (2*h) (3*h) yp y3 (by linarith) ((low y yp y3).trans (by gcongr; linarith)) (hi y hy.1)
    have bound2 := row (y+h) h (2*h) zp z3 (by linarith) (low _ zp z3)
      ((show 2*h/(y+h)≤3*h/(y+h) by gcongr; linarith).trans (hi _ (by linarith [hy.1])))
    linarith only [hb,bound1,bound2]
  have dBound (s e : ℝ) : IntegrableOn (Function.uncurry D) (uIoc s e ×ˢ uIoc l u) := by
    have meas : volume (uIoc s e ×ˢ uIoc l u) ≠ ⊤ := by
      apply ne_of_lt
      exact (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)).trans_lt
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    apply (integrableOn_const (C:=(2*K)^2) meas).mono' dm.aestronglyMeasurable
    exact Eventually.of_forall (fun p => by
      change ‖‖F ((1+p.2)*p.1)-F p.1‖^2‖ ≤ (2*K)^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact simple _ _)
  have jpos (y : ℝ) : 0 ≤ J y := intervalIntegral.integral_nonneg lu (fun _ _ => sq_nonneg _)
  have jupper (y : ℝ) : J y ≤ (u-l)*(2*K)^2 := by
    have h := intervalIntegral.integral_mono_on lu (intD y l u)
      (intervalIntegrable_const (a:=l) (b:=u) (c:=(2*K)^2) (μ:=volume)) (fun d _ => simple ((1+d)*y) y)
    simpa only [J,D, intervalIntegral.integral_const,smul_eq_mul] using h
  have jM : Measurable J := by
    have eq : J = fun y => ∫ d in Ioc l u, D y d := by
      funext y
      exact intervalIntegral.integral_of_le lu
    rw [eq]
    exact dm.stronglyMeasurable.integral_prod_right' |>.measurable
  have intJ (a b : ℝ) : IntervalIntegrable J volume a b := by
    apply IntervalIntegrable.mono_fun' (g:=fun _ => (u-l)*(2*K)^2) intervalIntegrable_const jM.aestronglyMeasurable
    exact Eventually.of_forall (fun y => by change ‖J y‖ ≤ _; rw [Real.norm_eq_abs,abs_of_nonneg (jpos _)]; exact jupper y)
  have full : (∫ y in X..3*X, J y) ≤ (u-l)*B := by
    change (∫ y in X..3*X, ∫ d in l..u, D y d) ≤ _
    rw [intervalIntegral_intervalIntegral_swap (dBound X (3*X))]
    have ifu : IntervalIntegrable (fun d => ∫ y in X..3*X, D y d) volume l u := by
      apply intervalIntegrable_iff.2
      rw [uIoc_of_le lu]
      have x3 : X≤3*X := by linarith
      have ded : Integrable (Function.uncurry D)
          ((volume.restrict (Ioc X (3*X))).prod (volume.restrict (Ioc l u))) := by
        rw [Measure.prod_restrict,← Measure.volume_eq_prod]
        simpa only [uIoc_of_le x3,uIoc_of_le lu,IntegrableOn] using dBound X (3*X)
      simp_rw [intervalIntegral.integral_of_le x3]
      exact ded.integral_prod_right
    have h := intervalIntegral.integral_mono_on lu ifu
      (intervalIntegrable_const (a:=l) (b:=u) (c:=B) (μ:=volume)) rel
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
  have ix : X≤2*X := by linarith
  have js : (∫ y in X..2*X, J y) ≤ (u-l)*B :=
    (intervalIntegral.integral_mono_interval le_rfl ix (by linarith : 2*X≤3*X)
      (Eventually.of_forall jpos) (intJ X (3*X))).trans full
  have jt : (∫ y in X..2*X, J (y+h)) ≤ (u-l)*B := by
    rw [intervalIntegral.integral_comp_add_right]
    exact (intervalIntegral.integral_mono_interval (by linarith : X≤X+h)
      (by linarith) (by linarith : 2*X+h≤3*X) (Eventually.of_forall jpos) (intJ X (3*X))).trans full
  have iA : IntervalIntegrable (fun y => A y h) volume X (2*X) :=
    IntervalIntegrable.mono_fun' (g:=fun _ => (2*K)^2) intervalIntegrable_const
      (am.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Eventually.of_forall fun y => by
        change ‖‖F (y+h)-F y‖^2‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact simple _ _)
  have ij := intJ X (2*X)
  have jtI : IntervalIntegrable (fun y => J (y+h)) volume X (2*X) := by
    simpa only [add_sub_cancel_right] using (intJ (X+h) (2*X+h)).comp_add_right h
  have finalbound := intervalIntegral.integral_mono_on ix (iA.const_mul h) ((ij.add jtI).const_mul (6*X)) point
  change (∫ y in X..2*X, h*A y h) ≤ ∫ y in X..2*X, 6*X*(J y + J (y+h)) at finalbound
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_add ij jtI] at finalbound
  have wid : u-l ≤ 3*h/X := by dsimp [u,l]; exact sub_le_self _ (by positivity)
  have lim := mul_le_mul_of_nonneg_right wid hB
  have h12 : 0≤6*X := by positivity
  have both := mul_le_mul_of_nonneg_left (add_le_add js jt) h12
  have last := mul_le_mul_of_nonneg_left lim (by positivity : 0≤12*X)
  change (∫ y in X..2*X, A y h) ≤ _
  apply le_of_mul_le_mul_left (a:=h)
  · have val : 12*X*(3*h/X*B)=h*(36*B) := by field_simp; ring
    linarith only [finalbound,both,last,val]
  · exact hh

end
end WindowGrhFixed

namespace WindowGrhBound
open MeasureTheory Finset WindowGrhSpectral
open scoped Classical Interval
noncomputable section
def logScale (x : ℝ) := Real.log (16*x)+4
def spectralConst : ℝ := 20000000+1000000*(10/Real.log (23/22))^2

/-- A uniform sharp mean square with no truncation or smoothing parameter left to select. -/
theorem nonprincipal_uniform
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : 2≤q)
    {x δ : ℝ} (hx : 2≤x) (qx : (q:ℝ)≤x) (hd : 0<δ) (hd1 : δ≤1) :
    (∫ y : ℝ in 2..x, ‖sharpPsi χ ((1+δ)*y)-sharpPsi χ y‖^2) ≤
      spectralConst*(δ*x^2+x)*(logScale x)^4 := by
  let Z := 16*x
  let η := 1/Z
  let T := Z^2
  let L := logScale x
  let M := 10/Real.log (23/22)
  have z32 : 32≤Z := by dsimp [Z]; linarith
  have zp : 0<Z := by linarith
  have x0 : 0<x := by linarith
  have qr : (2:ℝ)≤q := by exact_mod_cast hq
  have q0 : (0:ℝ)<q := by linarith
  have qz : (q:ℝ)≤Z := by dsimp [Z]; linarith
  have xz : 2*x≤Z := by dsimp [Z]; linarith
  have T0 : 2≤T := by dsimp [T]; nlinarith [sq_nonneg (Z-2)]
  have ep : 0<η := one_div_pos.mpr zp
  have eh : η≤1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have eS : 6*η*x<1 := by dsimp [η,Z]; field_simp; linarith
  have L4 : 4≤L := by
    change 4≤Real.log Z+4
    linarith only [Real.log_nonneg (by linarith : 1≤Z)]
  have logZ : Real.log Z≤L := by change Real.log Z≤Real.log Z+4; linarith
  have logq {a : ℝ} {k : ℕ} (a0 : 0<a) (ak : a≤Z^k) : Real.log a≤k*L := by
    apply (Real.log_le_log a0 ak).trans
    rw [Real.log_pow]; gcongr
  have zsq : Z≤Z^2 := by nlinarith only [mul_nonneg zp.le (by linarith : 0≤Z-1)]
  have zz : 3+T≤Z^3 := by dsimp [T]; nlinarith [mul_nonneg (by linarith : 0≤Z-2) (sq_nonneg Z)]
  have h1 : Real.log ((q:ℝ)*(3+T)) ≤ 4*L := by
    have v := logq (k:=4) (a:=(q:ℝ)*(3+T)) (by positivity) ((mul_le_mul qz zz (by linarith) zp.le).trans_eq (by ring))
    simpa using v
  have h2 : Real.log ((q:ℝ)*T)≤3*L := by
    have res := logq (k:=3) (a:=(q:ℝ)*T) (by positivity) ((mul_le_mul_of_nonneg_right qz (sq_nonneg Z)).trans_eq (by ring))
    simpa using res
  have h3 : Real.log ((q:ℝ)*(2*x)/η)≤3*L := by
    have hmul := mul_le_mul qz xz (by linarith) zp.le
    have res := logq (k:=3) (a:=(q:ℝ)*(2*x)/η) (by positivity) (by
      dsimp [η]; simp only [one_div,div_inv_eq_mul]; exact (mul_le_mul_of_nonneg_right hmul zp.le).trans_eq (by ring))
    simpa using res
  have hE : Real.exp (η/2)≤2 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
    apply (div_le_iff₀ (by linarith : 0<1-η/2)).mpr
    linarith
  have lg0 : 0≤Real.log ((q:ℝ)*T) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have lg3 : 0≤Real.log ((q:ℝ)*(2*x)/η) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ ep).2
    nlinarith only [mul_nonneg (by linarith : 0≤(q:ℝ)-1) x0.le,eh,hx]
  have lg1 : 0≤Real.log ((q:ℝ)*(3+T)) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have sqY : Real.sqrt (2*x) ≤ Z^2 := by
    exact ((Real.sqrt_le_self_iff.mpr (Or.inr (by linarith : 1≤2*x))).trans xz).trans zsq
  have tbound : truncation q η T (2*x) ≤ 1000*L^2 := by
    have denom : η^2*T^2=Z^2 := by dsimp [η,T]; field_simp <;> ring
    have hh : 32*Real.sqrt (2*x)*Real.exp (η/2)*(Real.log ((q:ℝ)*T)+6)/(η^2*T^2) ≤ 64*(3*L+6) := by
      rw [denom]; apply (div_le_iff₀ (sq_pos_of_pos zp)).mpr
      calc _ ≤ 32*Z^2*2*(3*L+6) := by gcongr
           _ = _ := by ring
    have hs := pow_le_pow_left₀ (by linarith : 0≤Real.log ((q:ℝ)*(2*x)/η)+4)
      (show Real.log ((q:ℝ)*(2*x)/η)+4≤3*L+4 by linarith) 2
    unfold truncation
    nlinarith only [hh,hs,sq_nonneg (L-2),L4,mul_nonneg (by linarith : 0≤L) (by linarith : 0≤L-4)]
  have hlog : Real.log (Real.exp η*(2*x))≤2*L := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
    have := (Real.log_le_log (by positivity : 0<2*x) xz).trans logZ
    linarith
  have tp : 0≤truncation q η T (2*x) := by unfold truncation; positivity
  have lo : 0≤Real.log (Real.exp η*(2*x)) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp ep.le) (by linarith))
  have powB := pow_le_pow_left₀ (by positivity : 0≤2*truncation q η T (2*x)+2*Real.log (Real.exp η*(2*x)))
    (show 2*truncation q η T (2*x)+2*Real.log (Real.exp η*(2*x)) ≤ 3000*L^2 by
      nlinarith only [tbound,hlog,sq_nonneg (L-2),L4]) 2
  have e2 := pow_le_pow_left₀ (Real.exp_pos (η/2)).le hE 2
  have m0 : 0≤M := by dsimp [M]; positivity
  have ml := pow_le_pow_left₀ (mul_nonneg m0 lg1) (mul_le_mul_of_nonneg_left h1 m0) 2
  have hm := primitive_sharp_moment grh line χ hp hq ep eh T0 hd hd1 hx eS
  apply hm.trans
  change 8192*Real.exp (η/2)^2*x^2*δ*(M*Real.log ((q:ℝ)*(3+T)))^2+_ ≤ _
  have lx : L^2 ≤ L^4 := by
    have h := one_le_pow₀ (by linarith : 1≤L) (n:=2)
    nlinarith only [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr h)]
  calc
    _ ≤ 8192*2^2*x^2*δ*(M*(4*L))^2 + 2*x*(3000*L^2)^2 := by gcongr <;> linarith
    _ = 524288*M^2*(δ*x^2)*L^2 + 18000000*x*L^4 := by ring
    _ ≤ 524288*M^2*(δ*x^2)*L^4 + 18000000*x*L^4 := by gcongr
    _ ≤ _ := by
      change _ ≤ (20000000+1000000*M^2)*(δ*x^2+x)*L^4
      nlinarith only [mul_nonneg (sq_nonneg M) (mul_nonneg hd.le (mul_nonneg (sq_nonneg x) (pow_nonneg (by linarith : 0≤L) 4))),
        mul_nonneg (sq_nonneg M) (mul_nonneg x0.le (pow_nonneg (by linarith : 0≤L) 4)),
        mul_nonneg hd.le (mul_nonneg (sq_nonneg x) (pow_nonneg (by linarith : 0≤L) 4)),mul_nonneg x0.le (pow_nonneg (by linarith : 0≤L) 4)]

end
end WindowGrhBound

namespace WindowGrhClasses
open MeasureTheory Finset ArithmeticFunction WindowGrhSpectral WindowGrhBound
open scoped Classical Interval
noncomputable section
def centered {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  sharpPsi χ y - if χ=1 then (y:ℂ) else 0
theorem sharp_range {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) :
    sharpPsi χ y = ∑ n ∈ range (⌊y⌋₊+1), χ (n:ZMod q)*(vonMangoldt n:ℂ) := by
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, mul_zero, zero_add]
  have eq : Icc 1 ⌊y⌋₊ = Ioc 0 ⌊y⌋₊ := by ext n; simp only [mem_Ioc,mem_Icc]; omega
  simp only [sharpPsi,eq,mul_comm]
theorem principal_one (χ : DirichletCharacter ℂ 1) (y : ℝ) :
    centered χ y = ((Chebyshev.psi y-y:ℝ):ℂ) := by
  have one : χ=1 := Subsingleton.elim _ _
  have vals (n : ℕ) : χ (n : ZMod 1) = 1 := by
    rw [show (n:ZMod 1)=1 from Subsingleton.elim _ _, map_one]
  rw [centered,if_pos one,sharp_range,Chebyshev.psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero]
  simp [vals]
theorem raise_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {y : ℝ} (hy : 1≤y) :
    ‖centered χ y-centered χ.primitiveCharacter y‖ ≤ Real.log q/Real.log 2*Real.log y := by
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hf : 0<⌊y⌋₊ := (Nat.one_le_floor_iff _).mpr hy
  have a := GoldbachDensityProgression.changeLevel_twisted_sum_sub_le χ.conductor_dvd_level hq
    χ.primitiveCharacter ⌊y⌋₊ hf
  rw [χ.changeLevel_primitiveCharacter, ← sharp_range χ y, ← sharp_range χ.primitiveCharacter y] at a
  have hone : χ=1 ↔ χ.primitiveCharacter=1 := by
    simpa only [χ.changeLevel_primitiveCharacter] using
      (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ.primitiveCharacter) χ.conductor_dvd_level)
  have e : centered χ y-centered χ.primitiveCharacter y = sharpPsi χ y-sharpPsi χ.primitiveCharacter y := by
    simp only [centered,hone]; abel
  rw [e]
  exact a.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast hf) (Nat.floor_le (by linarith)))
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (Real.log_nonneg (by norm_num))))
theorem centered_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) : Measurable (centered χ) := by
  unfold centered
  split <;> first | exact (sharpPsi_measurable χ).sub Complex.continuous_ofReal.measurable | exact (sharpPsi_measurable χ).sub measurable_const

theorem centered_bound {q : ℕ} (χ : DirichletCharacter ℂ q) {y R : ℝ} (hy : |y|≤R) :
    ‖centered χ y‖ ≤ Chebyshev.psi R+R := by
  have H : ‖sharpPsi χ y‖ ≤ Chebyshev.psi y := by
    rw [sharp_range,Chebyshev.psi_eq_sum_Icc,Nat.range_succ_eq_Icc_zero]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [norm_mul,Complex.norm_of_nonneg vonMangoldt_nonneg]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)
  have M : ‖(if χ=1 then (y:ℂ) else 0)‖≤R := by
    split <;> simp_all [Complex.norm_real,Real.norm_eq_abs, (abs_nonneg y).trans hy]
  exact (norm_sub_le _ _).trans (add_le_add (H.trans (Chebyshev.psi_mono ((le_abs_self y).trans hy))) M)

def inc {q : ℕ} (χ : DirichletCharacter ℂ q) (d y : ℝ) : ℂ := centered χ ((1+d)*y)-centered χ y
theorem inc_measurable {q : ℕ} (χ : DirichletCharacter ℂ q) (d : ℝ) :
    Measurable (inc χ d) :=
  ((centered_measurable χ).comp (measurable_const.mul measurable_id)).sub (centered_measurable χ)

theorem inc_integrable {q : ℕ} (χ : DirichletCharacter ℂ q) (d a b : ℝ) :
    IntervalIntegrable (fun y => ‖inc χ d y‖^2) volume a b := by
  let T := (|a|+|b|)*(1+|1+d|)
  let C := Chebyshev.psi T+T
  have hm := ((inc_measurable χ d).norm.pow_const 2).aestronglyMeasurable (μ:=volume.restrict (Set.uIoc a b))
  apply intervalIntegrable_iff.mpr
  apply (integrableOn_const (show volume (Set.uIoc a b)≠⊤ from measure_Ioc_lt_top.ne) (C:= (2*C)^2)).mono' hm
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  have yr : |y|≤|a|+|b| := by
    rcases Set.mem_uIoc.mp hy with h|h <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self a,le_abs_self b,neg_abs_le a,neg_abs_le b]
  have t₁ : |y|≤T := by dsimp [T]; nlinarith [mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (abs_nonneg (1+d))]
  have t₂ : |(1+d)*y|≤T := by
    rw [abs_mul]; dsimp [T]; nlinarith [mul_le_mul_of_nonneg_left yr (abs_nonneg (1+d)),abs_nonneg a,abs_nonneg b]
  have H : ‖inc χ d y‖ ≤ 2*C :=
    (norm_sub_le _ _).trans (by dsimp [C]; linarith only [centered_bound χ t₁,centered_bound χ t₂])
  change ‖(‖inc χ d y‖^2:ℝ)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) H 2
theorem level_one_uniform (rh : RiemannHypothesis) (χ : DirichletCharacter ℂ 1)
    {x d : ℝ} (hx : 1100000000000000000≤x) (hd : 0<d)
    (dlo : 1/(4*x)≤d) (du : d≤1/10000000000000) :
    (∫ y : ℝ in x/100..x, ‖inc χ d y‖^2) ≤ spectralConst*(d*x^2+x)*(logScale x)^4 := by
  have ep (y : ℝ) : ‖inc χ d y‖^2 = (Chebyshev.psi ((1+d)*y)-Chebyshev.psi y-d*y)^2 := by
    unfold inc
    rw [principal_one,principal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    congr 1; ring
  simp_rw [ep]
  refine (WindowGrhPrincipal.principal_sharp_moment rh hx hd du).trans ?_
  have xp : 0<x := by linarith
  have lx : 0≤Real.log x := Real.log_nonneg (by linarith)
  have l16 : Real.log x ≤ Real.log (16*x) := Real.log_le_log xp (by linarith)
  have ll : 1≤logScale x := by dsimp [logScale]; linarith
  have lu : Real.log x≤logScale x := by dsimp [logScale]; linarith
  have dmin : 1 ≤ 4*x*d := by
    convert (div_le_iff₀ (show 0<4*x by positivity)).mp dlo using 1 <;> ring
  have lb : 0≤Real.log (2.0001/d) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have lb' : Real.log (2.0001/d)≤logScale x := by
    apply (Real.log_le_log (by positivity : 0<2.0001/d) ((div_le_iff₀ hd).mpr (by linarith only [dmin] : (2.0001:ℝ)≤16*x*d))).trans
    dsimp [logScale]; linarith
  have s2 := pow_le_pow_left₀ lb lb' 2
  have s4 := pow_le_pow_left₀ lx lu 4
  have s24 : (logScale x)^2 ≤ (logScale x)^4 := pow_le_pow_right₀ ll (by norm_num : 2≤4)
  have C : 6 ≤ spectralConst := by unfold spectralConst; nlinarith [sq_nonneg (10/Real.log (23/22))]
  have u := mul_le_mul_of_nonneg_left (s2.trans s24) (show 0≤2.35*d*x^2 by positivity)
  have v := mul_le_mul_of_nonneg_left s4 (show 0≤6*x by positivity)
  have c := mul_le_mul_of_nonneg_right C (show 0≤(d*x^2+x)*(logScale x)^4 by positivity)
  nlinarith only [u,v,c,mul_nonneg (by positivity : 0≤d*x^2) (by positivity : 0≤(logScale x)^4)]
theorem primitive_uniform (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {x d : ℝ} (hx : 1100000000000000000≤x) (qx : (q:ℝ)≤x) (hd : 0<d)
    (dlo : 1/(4*x)≤d) (du : d≤1/10000000000000) :
    (∫ y : ℝ in x/100..x, ‖inc χ d y‖^2) ≤ spectralConst*(d*x^2+x)*(logScale x)^4 := by
  by_cases eq : q=1
  · subst q; exact level_one_uniform rh χ hx hd dlo du
  have hq : 2≤q := by have := NeZero.ne q; omega
  have hn : χ≠1 := by
    intro e
    have h := DirichletCharacter.eq_one_iff_conductor_eq_one.mp e
    change χ.conductor=q at hp
    omega
  have E := nonprincipal_uniform grh line χ hp hq (by linarith : 2≤x) qx hd (by linarith)
  have Ep (y : ℝ) : inc χ d y=sharpPsi χ ((1+d)*y)-sharpPsi χ y := by simp [inc,centered,hn]
  simp_rw [← Ep] at E
  exact (intervalIntegral.integral_mono_interval (by linarith : 2≤x/100) (by linarith : x/100≤x)
    le_rfl (Filter.Eventually.of_forall fun y => sq_nonneg ‖inc χ d y‖) (inc_integrable χ d 2 x)).trans E
def classConst : ℝ := 2*spectralConst + 8*(1/Real.log 2)^2

/-- Relative short-interval variance for every character of every allowed level,
including the correction for omitted prime powers at an induced level. -/
theorem character_uniform (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x d : ℝ} (hx : 1100000000000000000≤x) (qx : (q:ℝ)≤x) (hd : 0<d)
    (dlo : 1/(4*x)≤d) (du : d≤1/10000000000000) :
    (∫ y : ℝ in x/100..x, ‖inc χ d y‖^2) ≤ classConst*(d*x^2+x)*(logScale x)^4 := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have qpos : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have qone : 1≤(q:ℝ) := by exact_mod_cast qpos
  have xp : 0<x := by linarith
  have hq : (χ.conductor:ℝ)≤(q:ℝ) := by exact_mod_cast Nat.le_of_dvd qpos χ.conductor_dvd_level
  have E := primitive_uniform rh grh line χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hx (hq.trans qx) hd dlo du
  let U := (1/Real.log 2)*(logScale x)^2
  have c2 : 0≤1/Real.log 2 := by positivity
  have l : 0≤logScale x := by dsimp [logScale]; linarith [Real.log_nonneg (show 1≤16*x by linarith)]
  have u0 : 0≤U := mul_nonneg c2 (sq_nonneg _)
  have lg (z : ℝ) (hz : 1≤z) (zu : z≤2*x) : Real.log z≤logScale x := by
    have t := Real.log_le_log (by linarith : 0<z) (show z≤16*x by linarith)
    dsimp [logScale]; linarith
  have point (z : ℝ) (hz : 1≤z) (zu : z≤2*x) : ‖centered χ z-centered χ.primitiveCharacter z‖≤U := by
    apply (raise_error χ hz).trans
    have h := mul_le_mul (lg _ qone (by linarith)) (lg z hz zu) (Real.log_nonneg hz) l
    dsimp [U]
    calc
      _ = (1/Real.log 2)*(Real.log q*Real.log z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [pow_two] using h) c2
  let p := χ.primitiveCharacter
  have bound (y) (hy : y ∈ Set.Icc (x/100) x) : ‖inc χ d y‖^2≤2*‖inc p d y‖^2+8*U^2 := by
    let z := (1+d)*y
    have ypos : 1≤y := by linarith [hy.1]
    have a := point y ypos (by linarith [hy.2])
    have b := point z (by dsimp [z]; nlinarith) (by dsimp [z]; nlinarith [hy.2,mul_le_mul_of_nonneg_right (show d≤1 by linarith) (by linarith : 0≤y)])
    have eq : inc χ d y = (centered χ z-centered p z)+inc p d y-(centered χ y-centered p y) := by unfold inc; dsimp [z]; abel
    have t : ‖inc χ d y‖≤‖inc p d y‖+2*U := by
      rw [eq]; calc
        _ ≤ ‖centered χ z-centered p z+inc p d y‖+‖centered χ y-centered p y‖ := norm_sub_le _ _
        _ ≤ _ := by linarith only [norm_add_le (centered χ z-centered p z) (inc p d y),a,b]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) t 2,sq_nonneg (‖inc p d y‖-2*U)]
  have i := (inc_integrable p d (x/100) x).const_mul 2
  have j : IntervalIntegrable (fun _ : ℝ => 8*U^2) volume (x/100) x := intervalIntegrable_const
  calc
    _ ≤ ∫ y in x/100..x, (2*‖inc p d y‖^2+8*U^2) :=
      intervalIntegral.integral_mono_on (by linarith) (inc_integrable χ d _ _) (i.add j) bound
    _ = 2*(∫ y in x/100..x, ‖inc p d y‖^2)+(x-x/100)*(8*U^2) := by
      rw [intervalIntegral.integral_add i j,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ _ := by
      change (∫ y in x/100..x, ‖inc p d y‖^2)≤_ at E
      dsimp [U,classConst]
      nlinarith only [E,mul_nonneg ((mul_nonneg hd.le (sq_nonneg x))) (mul_nonneg (sq_nonneg (1/Real.log 2)) (by positivity : 0≤(logScale x)^4)),
        mul_nonneg xp.le (mul_nonneg (sq_nonneg (1/Real.log 2)) (by positivity : 0≤(logScale x)^4))]

end
end WindowGrhClasses

namespace WindowGrhArithmetic
open Finset MeasureTheory WindowGrhClasses WindowGrhBound
open scoped Classical Interval
noncomputable section
def fixedInc {q : ℕ} (χ : DirichletCharacter ℂ q) (h y : ℝ) := centered χ (y+h)-centered χ y
theorem fixed_variance (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X h : ℝ} (hx : 1100000000000000000≤X) (qx : (q:ℝ)≤3*X)
    (hh : 1≤h) (hs : 3*h/X≤1/10000000000000) :
    (∫ y : ℝ in X..2*X, ‖fixedInc χ h y‖^2) ≤ 1080*classConst*X*h*(logScale (3*X))^4 := by
  have xp : 0<X := by linarith
  have hp : 0<h := by linarith
  have hs' := (div_le_iff₀ xp).mp hs
  let R := 10*X
  let F := (Set.Icc (-R) R).indicator (centered χ)
  have fm : Measurable F := (centered_measurable χ).indicator measurableSet_Icc
  have eq (z : ℝ) (hz : |z|≤R) : F z=centered χ z := Set.indicator_of_mem (abs_le.mp hz) _
  have bd (z : ℝ) : ‖F z‖≤Chebyshev.psi R+R := by
    by_cases hz : |z|≤R
    · rw [eq z hz]; exact centered_bound χ hz
    · have zz : z∉Set.Icc (-R) R := fun h => hz (abs_le.mpr h)
      simp only [F,Set.indicator_of_notMem zz,norm_zero]
      dsimp [R]; linarith [Chebyshev.psi_nonneg (10*X)]
  have c : 0≤classConst := by unfold classConst spectralConst; positivity
  have l : 0≤(logScale (3*X))^4 := by positivity
  let B := 30*classConst*X*h*(logScale (3*X))^4
  have rel (d : ℝ) (hd : d ∈ Set.Icc (h/(4*X)) (3*h/X)) :
      (∫ y : ℝ in X..3*X, ‖F ((1+d)*y)-F y‖^2) ≤ B := by
    have dpos : 0<d := (div_pos hp (by positivity)).trans_le hd.1
    have du := hd.2.trans hs
    have minD : 1/(4*(3*X))≤d := by
      apply le_trans _ hd.1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hh xp.le]
    have E := character_uniform rh grh line χ (by linarith : 1100000000000000000≤3*X) qx dpos minD du
    have mon := intervalIntegral.integral_mono_interval (by linarith : 3*X/100≤X)
      (by linarith : X≤3*X) le_rfl (Filter.Eventually.of_forall fun y => sq_nonneg ‖inc χ d y‖)
      (inc_integrable χ d (3*X/100) (3*X))
    have deq : (∫ y : ℝ in X..3*X, ‖F ((1+d)*y)-F y‖^2) = ∫ y in X..3*X, ‖inc χ d y‖^2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      have yy := hy.1
      have yu := hy.2
      have ub : (1+d)*y≤R := by dsimp [R]; nlinarith [mul_le_mul_of_nonneg_right (show d≤1 by linarith) (show 0≤y by linarith)]
      change ‖F ((1+d)*y)-F y‖^2 = ‖inc χ d y‖^2
      rw [eq y (by rw [abs_of_pos (by linarith)]; dsimp [R]; linarith),
        eq ((1+d)*y) (by rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]; exact ub)]
      rfl
    rw [deq]
    apply (mon.trans E).trans
    have dx := (le_div_iff₀ xp).mp hd.2
    have hprod : d*(3*X)^2+3*X≤30*X*h := by
      nlinarith [mul_le_mul_of_nonneg_right dx xp.le,mul_le_mul_of_nonneg_right hh xp.le]
    dsimp [B]
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod c) l using 1 <;> ring
  have M := WindowGrhFixed.fixed_from_relative F fm bd xp hp (by linarith) (show 0≤B by dsimp [B]; positivity) rel
  have feq : (∫ y : ℝ in X..2*X, ‖fixedInc χ h y‖^2) = ∫ y in X..2*X, ‖F (y+h)-F y‖^2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have yy := hy.1
    have yu := hy.2
    change ‖fixedInc χ h y‖^2 = ‖F (y+h)-F y‖^2
    rw [eq y (by rw [abs_of_pos (by linarith)]; dsimp [R]; linarith),
      eq (y+h) (by rw [abs_of_pos (by linarith)]; dsimp [R]; linarith)]
    rfl
  rw [feq]
  apply M.trans_eq
  dsimp [B]; ring
open WindowGrhSpectral in
theorem integer_inc_cell {q : ℕ} (χ : DirichletCharacter ℂ q) (h n : ℕ)
    {y : ℝ} (hy : y ∈ Set.Ico (n:ℝ) (n+1)) : fixedInc χ h y=fixedInc χ h n := by
  have hf := Nat.floor_eq_on_Ico n y hy
  have pos : 0≤y := (Nat.cast_nonneg n).trans hy.1
  have f2 : ⌊y+(h:ℝ)⌋₊ = n+h := by rw [Nat.floor_add_natCast pos,hf]
  have f3 : ⌊(n:ℝ)+(h:ℝ)⌋₊=n+h := by rw [← Nat.cast_add,Nat.floor_natCast]
  unfold fixedInc centered sharpPsi
  rw [hf,f2,f3,Nat.floor_natCast]
  by_cases e : χ=1 <;> simp only [e,if_true,if_false,Complex.ofReal_add] <;> abel

theorem integral_integer_cells {q : ℕ} (χ : DirichletCharacter ℂ q) (h m n : ℕ) (mn : m≤n) :
    (∑ k ∈ Ico m n, ‖fixedInc χ h k‖^2) = ∫ y in (m:ℝ)..n, ‖fixedInc χ h y‖^2 := by
  let f := fun y : ℝ => ‖fixedInc χ h y‖^2
  have ordered (k : ℕ) : (k:ℝ)≤(↑(k+1):ℝ) := by exact_mod_cast Nat.le_succ k
  have eq (k : ℕ) : (Set.Ioo (k:ℝ) (↑(k+1):ℝ)).EqOn f (fun _ => f k) := by
    intro y hy
    have mem : y∈Set.Ico (k:ℝ) (k+1) := by exact ⟨hy.1.le,by simpa using hy.2⟩
    dsimp only [f]; rw [integer_inc_cell χ h k mem]
  have I (k : ℕ) : IntervalIntegrable f volume (k:ℝ) (↑(k+1):ℝ) := by
    apply (intervalIntegrable_congr_uIoo (f:=f) (g:=fun _ => f k) ?_).mpr intervalIntegrable_const
    rw [Set.uIoo_of_le (ordered k)]
    exact eq k
  have cell (k : ℕ) : f k = ∫ y in (k:ℝ)..(↑(k+1):ℝ), f y := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (ordered k) (eq k),intervalIntegral.integral_const]
    simp
  change (∑ k ∈ Ico m n, f k) = _
  rw [sum_congr rfl (fun k (_ : k∈Ico m n) => cell k)]
  exact intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=fun k : ℕ => (k:ℝ)) mn (fun k _ => I k)

theorem discrete_variance (rh : RiemannHypothesis)
    (grh : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1/2<s.re → (χ≠1 ∨ s≠1) → χ.LFunction s≠0)
    (line : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X h : ℕ} (hx : 1100000000000000000≤X) (qx : q≤3*X) (hh : 1≤h)
    (hs : 3*(h:ℝ)/X≤1/10000000000000) :
    (∑ y ∈ Ico X (2*X), ‖fixedInc χ h y‖^2) ≤ 1080*classConst*X*h*(logScale (3*X))^4 := by
  rw [integral_integer_cells χ h X (2*X) (by omega)]
  push_cast
  exact fixed_variance rh grh line χ (by exact_mod_cast hx) (by exact_mod_cast qx) (by exact_mod_cast hh) hs

end
end WindowGrhArithmetic

end ChenMoving.Interval
end
