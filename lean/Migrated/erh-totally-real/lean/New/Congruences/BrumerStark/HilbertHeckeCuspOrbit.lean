import New.Congruences.BrumerStark.HilbertCuspMaximum

/-! # Escape along the vertical unramified Hecke neighbour -/

noncomputable section
open New NumberField InfinitePlace Matrix New.BrumerStark New.BrumerStark.OrdinaryFamily UpperHalfPlane Set Filter
open scoped Classical Pointwise Topology

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "Gℝ" => GL (Fin 2) ℝ
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

private def vertical {R : Type*} [CommRing R] : Rˣ →* GL (Fin 2) R where
  toFun t := diagGL ![1,t]
  map_one' := by change diagGL _ = 1; convert (map_one diagGL) using 2; funext i; fin_cases i <;> rfl
  map_mul' t u := by
    change diagGL _ = diagGL _ * diagGL _
    rw [← map_mul]
    congr 1
    funext i
    fin_cases i <;> simp

private theorem map_vertical {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : Rˣ) :
    GeneralLinearGroup.map f (vertical u) = vertical (Units.map f.toMonoidHom u) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vertical,Matrix.diagonal]

omit [IsTotallyReal F] in
private theorem vertical_comm (u v : (𝔸f F)ˣ) :
    Commute (vertical v) (diagGL (![u,1] : Fin 2 → (𝔸f F)ˣ)) :=
  (Commute.all (a := (![1,v] : Fin 2 → (𝔸f F)ˣ)) (b := ![u,1])).map diagGL

omit [IsTotallyReal F] in
private theorem vertical_integral {t : (𝔸f F)ˣ} (ht : t ∈ idelesUnitOff (K := F) ∅) :
    vertical t ∈ intGL (Fin 2) (Ô F) := by
  rw [idelesUnitOff_empty] at ht
  change t.val ∈ Ô F ∧ t⁻¹.val ∈ Ô F at ht
  rw [mem_intGL, ← map_inv]
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [vertical, Matrix.diagonal, ht.1, ht.2]

private theorem vertical_height (d : Fˣ) (x : V → Gℝ) :
    hilbertCuspHeight (hilbertRealTranslate (vertical d⁻¹) x) =
      ((|Algebra.norm ℚ d.val| : ℚ) : ℝ) * hilbertCuspHeight x := by
  have prod : (∏ v : V, |realEmb F v d.val|) = ((|Algebra.norm ℚ d.val| : ℚ) : ℝ) := by
    rw [← prod_eq_abs_norm]
    refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun v ↦ IsTotallyReal.isReal v) _ _ fun v ↦ ?_
    change |realEmb F v d.val| = v.val d.val ^ v.val.mult
    rw [mult_isReal v, pow_one, ← norm_embedding_of_isReal v.2]; rfl
  rw [← prod, hilbertCuspHeight, hilbertCuspHeight, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  let g := x v
  let s := realEmb F v d.val
  have he : hilbertFramePoint (hilbertRealTranslate (vertical d⁻¹) x v) = (s : ℂ) * hilbertFramePoint g := by
    have hd : denom (hilbertRealTranslate (vertical d⁻¹) x v) Complex.I = (s : ℂ)⁻¹ * denom g Complex.I := by
      simp [vertical,hilbertRealTranslate,denom,Matrix.mul_apply,Fin.sum_univ_two,s,g]
      ring
    have hnum : num (hilbertRealTranslate (vertical d⁻¹) x v) Complex.I = num g Complex.I := by
      simp [vertical,hilbertRealTranslate,num,Matrix.mul_apply,Fin.sum_univ_two,g]
    simp only [hilbertFramePoint,hnum,hd,div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
    ring
  change |(hilbertFramePoint _).im| = _
  rw [he, Complex.im_ofReal_mul, abs_mul]
  rfl

/-- On a diagonal component a subsequence of the vertical Hecke ray goes
arbitrarily far into a Hilbert cusp. The norm of the actual vector therefore
drops below any prescribed positive value somewhere along the ray. -/
theorem hilbert_vertical_hecke_ray_small (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (w : FinPlace F) (x : V → Gℝ) (u : (𝔸f F)ˣ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ‖hilbertFullGroupValue H hN x
      (diagGL ![u,1] * (diagGL (![1,hilbertPrimeIdele w] : Fin 2 → (𝔸f F)ˣ))^n)‖ < ε := by
  let π := hilbertPrimeIdele w
  let base : G := diagGL ![u,1]
  obtain ⟨M,hM,d,hunit,-⟩ := (1 : AlgHeckeChar F).exists_pow_eq_prod π
  let η := π^M / principalIdele d
  have hη : finIdeleAbs η = 1 := ideleAbs_finIdeleIncl_eq_one hunit
  have he : finIdeleAbs π = (w.q : ℝ)⁻¹ := by
    change finIdeleAbs (locIdele w (uniformizer w)) = _
    rw [finIdeleAbs_locIdele,norm_locField_eq_q_zpow (uniformizer w).ne_zero]; simp
  let D := ((|Algebra.norm ℚ d.val| : ℚ) : ℝ)
  have hD : 1 < D := by
    have h := congrArg finIdeleAbs (div_mul_cancel (π^M) (principalIdele d))
    change finIdeleAbs (η * principalIdele d) = _ at h
    rw [map_mul,hη,one_mul,finIdeleAbs_principalIdele,map_pow,he,Rat.cast_inv,inv_pow,_root_.inv_inj] at h
    dsimp only [D]
    rw [h]
    exact one_lt_pow₀ (by exact_mod_cast w.one_lt_q) hM.ne'
  let S : Set G := {base} * (intGL (Fin 2) (Ô F) : Set G)
  have hS : IsCompact S := isCompact_singleton.mul (isCompact_intGL isCompact_Ô)
  have hheight : 0 < hilbertCuspHeight x := by
    apply Finset.prod_pos
    intro v _
    rw [moebius_im, Complex.I_im,mul_one]
    exact abs_pos.mpr (div_ne_zero (x v).det.ne_zero (normSq_denom_ne_zero _ (by simp)))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hilbertFullGroupValue_rapid_decay H hN S hS 0 ε hε)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (T / hilbertCuspHeight x) hD
  let δ := vertical ((d^j)⁻¹)
  let X := hilbertRealTranslate δ x
  have hh : hilbertCuspHeight X = D^j * hilbertCuspHeight x := by
    simpa only [X,δ,D,Units.val_pow_eq_pow_val,map_pow,abs_pow,Rat.cast_pow] using vertical_height (d^j) x
  let t := base * vertical π ^ (M*j)
  have ht : rat δ * t ∈ S := by
    have hr : rat δ = vertical ((principalIdele d) ^ j)⁻¹ := by
      rw [map_vertical, map_inv,map_pow]
    have hcomm := (vertical_comm u (((principalIdele d)^j)⁻¹)).eq
    have heq : rat δ * t = base * vertical (η^j) := by
      change rat δ * (base * _) = _
      rw [hr, ← mul_assoc, hcomm, mul_assoc, ← map_pow vertical, ← map_mul vertical]
      congr 2
      simp only [η, div_eq_inv_mul, pow_mul, mul_pow, inv_pow]
    rw [heq]
    exact Set.mul_mem_mul (Set.mem_singleton base) (vertical_integral ((idelesUnitOff ∅).pow_mem hunit j))
  have ge : T ≤ hilbertCuspHeight X := hh ▸ ((div_lt_iff₀ hheight).mp hj).le
  have hsmall := hT _ ge _ ht X rfl
  refine ⟨M*j,?_⟩
  change ‖hilbertFullGroupValue H hN x t‖ < ε
  rw [Real.rpow_zero, one_mul] at hsmall
  rwa [← hilbertFullGroupValue_rational H hN δ x t]

end ERH.DKRibet
