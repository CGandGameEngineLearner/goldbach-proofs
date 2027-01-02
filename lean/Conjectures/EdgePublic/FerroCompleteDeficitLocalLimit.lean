import Mathlib
import Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit.CharFuncLLT

open Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

private lemma first_conjunct {β : ℕ → ℝ} (hβ_pos : ∀ l, 0 < β l)
    (hu0 : Filter.Tendsto (fun l => β l / R l ^ 2) Filter.atTop (nhds 0))
    (hRu : Filter.Tendsto (fun l => R l * (β l / R l ^ 2) ^ ((35 : ℝ) / 4)) Filter.atTop Filter.atTop) :
    ∃ p₀ : ℕ → ℕ → ℝ,
      (∀ l k, 0 < p₀ l k) ∧ (∀ l, HasSum (p₀ l) 1) ∧
      (∀ (l : ℕ) (z : ℝ), 0 < z → z < 1 →
        (∑' k : ℕ, p₀ l k * z ^ k) =
        ∏ x : TorX l, if x = 0 then 1 else
          (1 - Real.exp (-β l * en l x)) / (1 - z * Real.exp (-β l * en l x))) ∧
      ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ N : ℕ, ∀ l ≥ N, ∀ k : ℕ,
        (k : ℝ) ≤ C * (β l / R l ^ 2) ^ (-(5 : ℝ) / 2) →
        |(if 2 * k ≤ V (torus l) then pr l (β l) k else 0) / p₀ l k - 1| ≤ ε := by
  refine ⟨fun l k => p0 l (β l) k, fun l k => p0_pos (hβ_pos l) k,
    fun l => hasSum_p0_one (hβ_pos l),
    fun l z hz0 hz1 => tsum_p0_genFun (hβ_pos l) hz0 hz1, ?_⟩
  intro C ε hC hε
  obtain ⟨N1, hN1⟩ := pr_div_p0_uniform_o_sqrt_u hβ_pos hu0 hRu hC hε
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hu0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max N1 N2, fun l hl k hk => ?_⟩
  have h1 := hN1 l ((le_max_left _ _).trans hl) k hk
  have hu1 : β l / R l ^ 2 ≤ 1 := hN2 l ((le_max_right _ _).trans hl)
  have hu_pos : 0 < β l / R l ^ 2 := div_pos (hβ_pos l) (pow_pos (R_pos l) 2)
  have hu12 : (β l / R l ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hu_pos.le hu1 (by norm_num)
  simp only [h1.1, ↓reduceIte]
  exact h1.2.trans (by have := mul_le_mul_of_nonneg_left hu12 hε.le; rwa [mul_one] at this)

theorem Conjectures.EdgePublic.FerroCompleteDeficitLocalLimit : (by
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

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let fix := fun {l : ℕ} (p : ℕ) (σ : Equiv.Perm (X l)) =>
 (((Finset.univ.powersetCard p).filter (fun A : Finset (X l) => A.image σ = A)).card:ℝ)
let W := fun l t p => bg l t (fix p)-(if p = 0 then 0 else bg l t (fix (p-1)))
let pr := fun l t p => ((V l:ℝ)-2*p+1)*W l t p/Z l t

∀ β : ℕ → ℝ, (∀ l, 0 < β l) →
let u := fun l => β l/R l^2
Filter.Tendsto u Filter.atTop (nhds 0) →
 Filter.Tendsto (fun l => R l*u l^((35:ℝ)/4)) Filter.atTop Filter.atTop →
let en := fun l (x : X l) => ∑ i, (1-Real.cos (2*Real.pi*(x i).val/R l))
let m₀ := fun l => ∑ x : X l, if x=0 then 0 else
 (Real.exp (β l*en l x)-1)⁻¹
let pa := fun l (p : ℤ) => if 0 ≤ p ∧ 2*p.toNat ≤ V l then pr l (β l) p.toNat else 0
let ma := fun l => ∑ p ∈ Finset.range (V l/2+1), (p:ℝ)*pr l (β l) p
let K := Fin 3 → ℤ
let eps := fun k:K => 2*Real.pi^2*∑ i, (k i:ℝ)^2
let phi := fun v:ℝ => ∏' k:K, if k=0 then (1:ℂ) else
 Complex.exp (-Complex.I*((v/eps k:ℝ):ℂ))/(1-Complex.I*((v/eps k:ℝ):ℂ))
let f := fun z:ℝ => (2*Real.pi)⁻¹*∫ v:ℝ,
 (Complex.exp (-Complex.I*((v*z:ℝ):ℂ))*phi v).re
let xc := ∫ x:Fin 3 → ℝ, (Real.exp (2*Real.pi^2*∑ i, (x i)^2)-1)⁻¹
(∃ p₀ : ℕ → ℕ → ℝ,
 (∀ l k, 0 < p₀ l k) ∧ (∀ l, HasSum (p₀ l) 1) ∧
 (∀ (l : ℕ) (z : ℝ), 0 < z → z < 1 →
  (∑' k : ℕ, p₀ l k*z^k) =
  ∏ x : X l, if x=0 then 1 else
   (1-Real.exp (-β l*en l x))/(1-z*Real.exp (-β l*en l x))) ∧
 ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ N : ℕ, ∀ l ≥ N, ∀ k : ℕ,
 (k:ℝ) ≤ C*(u l)^(-(5:ℝ)/2) →
 |(if 2*k ≤ V l then pr l (β l) k else 0)/p₀ l k-1| ≤ ε) ∧
(∀ v:ℝ, HasProd (fun k:K => if k=0 then (1:ℂ) else
 Complex.exp (-Complex.I*((v/eps k:ℝ):ℂ))/(1-Complex.I*((v/eps k:ℝ):ℂ))) (phi v)) ∧
ContDiff ℝ ⊤ f ∧ (∃ C:ℝ, ∀ z, 0 ≤ f z ∧ f z ≤ C) ∧
MeasureTheory.Integrable f ∧ (∫ z:ℝ, f z)=1 ∧
Filter.Tendsto (fun l => m₀ l*(u l)^((3:ℝ)/2)) Filter.atTop (nhds xc) ∧
Filter.Tendsto (fun l => u l*(ma l-m₀ l)) Filter.atTop (nhds 0) ∧
∀ ε:ℝ, 0 < ε → ∃ L:ℕ, ∀ l ≥ L, ∀ p:ℤ,
 |(u l)⁻¹*pa l p-f (u l*((p:ℝ)-m₀ l))| < ε ∧
 |(u l)⁻¹*pa l p-f (u l*((p:ℝ)-ma l))| < ε)) := by
  exact fun β hβ_pos hu0 hRu =>
    ⟨first_conjunct hβ_pos hu0 hRu, hasProd_phi, contDiff_fLim,
      fLim_density_properties.1, fLim_density_properties.2.1, fLim_density_properties.2.2,
      tendsto_m0_mul_rpow hβ_pos hu0 (tendsto_beta_atTop hβ_pos hu0 hRu),
      tendsto_u_mul_ma_sub_m0 hβ_pos hu0 hRu,
      physical_local_limit hβ_pos hu0 hRu⟩
