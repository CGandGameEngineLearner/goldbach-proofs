import New.Congruences.BrumerStark.HilbertAdelicCusp
import New.Congruences.BrumerStark.HilbertStrongApproximation
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Holomorphy and cuspidality at every finite adelic frame

Strong approximation moves an arbitrary finite frame to its determinant-component
diagonal. The weight factor makes the function on that frame a rational slash
of the original ideal component.
-/

noncomputable section
open New New.CMType New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "GL₂" => GL (Fin 2)

omit [NumberField F] in
private theorem hilbert_mobius_tube (γ : GL₂ F) (hd : γ.det = 1) :
    Set.MapsTo (hilbertMobius (realEmb F) γ) (hilbertTube V) (hilbertTube V) := by
  intro z hz i
  let G := GeneralLinearGroup.map (realEmb F i) γ
  have hg : G.det = 1 := by simp [G, GeneralLinearGroup.map_det, hd]
  change 0 < (UpperHalfPlane.num G (z i) / UpperHalfPlane.denom G (z i)).im
  rw [UpperHalfPlane.moebius_im, hg, Units.val_one, one_mul]
  exact div_pos (hz i) (UpperHalfPlane.normSq_denom_pos G (hz i).ne')

variable {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}

/-- Each finite adelic frame of the ordinary form is the weight-k slash of its
original determinant ideal chart by a rational matrix of determinant one. -/
theorem hilbertOrdinaryAdelicForm_eq_slash (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (g : GL₂ (𝔸f F)) :
    ∃ (A : FIˣ) (γ : GL₂ F), γ.det = 1 ∧ Set.EqOn (hilbertOrdinaryAdelicForm H hN g)
      (slash k γ.val (fun z ↦ H.2.2.choose (chartLattice (realEmb F) A.val 1 z) (oneVec (realEmb F))))
      (hilbertTube V) := by
  let u := g.det
  let A := ideleDivisor F u⁻¹
  let d := diagGL (![u,1] : Fin 2 → (𝔸f F)ˣ)
  have hd : g.det = d.det := by
    apply Units.ext
    change u.val = (d.val).det
    simp [d]
  let U := hilbertFrameLevel N (![0,1] : Fin 2 → 𝔸f F)
  obtain ⟨γ, hγ, t, ht, hg⟩ := hilbert_rational_level_decomposition g d hd U
    (isOpen_hilbertFrameLevel N hN _)
  let R := GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))
  have hγ' : γ⁻¹.det = 1 := by simp [hγ]
  have hγmat : γ⁻¹.val.det = 1 := congrArg Units.val hγ'
  have ht' : R γ⁻¹ * g = d*t := by rw [hg, map_inv]; simp [R, mul_assoc]
  obtain ⟨-, c, hlev, -⟩ := H.2.2.choose_spec.1
  refine ⟨A, γ⁻¹, hγ', fun z hz ↦ ?_⟩
  have h := hilbertAdelicValue_rational hlev hN γ⁻¹ g hz
  change _ = _ * hilbertAdelicValue _ _ _ (R γ⁻¹*g) _ at h
  rw [ht', hilbertAdelicValue_mul hlev hN d t ht, hilbertAdelicValue_chart hlev hN A d
    (hilbert_diagonal_chart u).1 (hilbert_diagonal_chart u).2] at h
  simpa only [hilbertOrdinaryAdelicForm, slash, hγmat, map_one, Rat.cast_one, Real.one_rpow,
    Complex.ofReal_one, one_mul, _root_.zpow_neg, zpow_natCast, inv_pow, chartVec] using! h

/-- The form is holomorphic and has a strictly positive Fourier expansion at
every finite frame, including frames outside the chosen ideal-class representatives. -/
theorem hilbertOrdinaryAdelicForm_all_frames (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (g : GL₂ (𝔸f F)) :
    DifferentiableOn ℂ (hilbertOrdinaryAdelicForm H hN g) (hilbertTube V) ∧
      ∃ (J : FIˣ) (b : F → ℂ), HasExpansion (realEmb F) (hilbertOrdinaryAdelicForm H hN g) b ∧
        ∀ ξ, b ξ ≠ 0 → ξ ∈ J.val ∧ ∀ v, 0 < realEmb F v ξ := by
  obtain ⟨A, γ, hdet, he⟩ := hilbertOrdinaryAdelicForm_eq_slash H hN g
  obtain ⟨hf, hcus⟩ := H.2.2.choose_spec.1.1 A
  have hd : γ.val.det = 1 := congrArg Units.val hdet
  obtain ⟨J, b, hexp, hb⟩ := hcus γ.val (fun i ↦ by simp [hd])
  refine ⟨?_, J, b, fun z hz ↦ he hz ▸ hexp z hz, hb⟩
  apply DifferentiableOn.congr _ he
  let den (z : V → ℂ) (i : V) := chartVec (realEmb F) z (γ.val 1 0) (γ.val 1 1) i
  have hdn (z : V → ℂ) (hz : z ∈ hilbertTube V) (i : V) : den z i ≠ 0 :=
    UpperHalfPlane.denom_ne_zero_of_im (GeneralLinearGroup.map (realEmb F i) γ) (hz i).ne'
  have hdif (i : V) : Differentiable ℂ (fun z : V → ℂ ↦ den z i) := by
    dsimp [den, chartVec]; fun_prop
  have hnum (i : V) : Differentiable ℂ (fun z : V → ℂ ↦ chartVec (realEmb F) z (γ.val 0 0) (γ.val 0 1) i) := by
    dsimp [chartVec]; fun_prop
  have hact : DifferentiableOn ℂ (hilbertMobius (realEmb F) γ) (hilbertTube V) := by
    intro z hz
    apply differentiableWithinAt_pi.mpr
    intro i
    simpa only [hilbertMobius, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply, den] using!
      ((hnum i z).mul ((hdif i z).inv (hdn z hz i))).differentiableWithinAt
  have hprod : DifferentiableOn ℂ (fun z : V → ℂ ↦ ∏ i, den z i) (hilbertTube V) := fun z _ ↦
    (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i (z : V → ℂ) ↦ den z i)
      fun i _ ↦ (hdif i z).hasFDerivAt).differentiableAt.differentiableWithinAt
  have hweight := (hprod.inv fun z hz ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdn z hz i).pow k
  exact (hweight.const_mul _).mul (hf.comp hact (hilbert_mobius_tube γ hdet))

end ERH.DKRibet
