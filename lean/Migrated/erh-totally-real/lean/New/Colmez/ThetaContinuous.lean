import New.Colmez.ThetaPoisson
import New.Colmez.RealStandardContinuous
import New.Colmez.AdelicGLNeighbourhood
import New.Colmez.AdelicTensorRestrict
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The theta series is continuous on `GL₂(𝔸_K)`

For a rational adelic Weil datum `𝒟` over a totally real field `K`, `u ∈ K^×` and a pure tensor
`Φ = ⊗ φ_v` that is standard at the real places and at the finite places outside a finite set
`S` (where `𝒟` is unramified), and smooth at the places of `S` (each `φ_w` is fixed by a
neighbourhood of `1` in `GL₂(K_w)`):

**`AdelicWeilDatum.continuous_theta_ptVec`**: `g ↦ θ(g, u, Φ) = ∑_{x ∈ K^n} r(g) Φ (x, u)` is
continuous on `GL₂(𝔸_K)`.

Proof. Near `g₀` the finite components of `r(g) Φ` do not depend on `g`
(`integralGL_mem_nhds`), and the real components are explicit Gaussians depending continuously on
`g` with a Gaussian bound uniform near `g₀` (`RealStandardContinuous.lean`). So the terms are
continuous in `g` and dominated by a constant times the terms of the theta series of one fixed
Schwartz function, which converges absolutely (`summable_theta`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function Topology

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n : Type}
  [Fintype n] (𝒟 : AdelicWeilDatum K n) {s : n → Kˣ}

lemma ofReal_re_pos {t : ℝ} (ht : 0 < t) : 0 < ((t : ℂ)).re := by
  rw [ofReal_re]
  exact ht

/-- The reference family: `r(g₀_w) φ_w` at the finite places, the Gaussian `e^{-t_v q}`
(constant in `u`) at the real places. -/
def refFam (φ : ∀ v, 𝒟.space v) (g₀ : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (t : InfinitePlace K → ℝ) (ht : ∀ v, 0 < t v) : ∀ v : Place K, 𝒟.space v
  | .inl w => (𝒟.fin w).simRepGL (evalFiniteGL K w g₀) (φ (.inl w))
  | .inr v => (𝒟.real v).constSim ((𝒟.real v).gvec (t v) (ofReal_re_pos (ht v)))

lemma refFam_eventually {φ : ∀ v, 𝒟.space v} (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v)
    (g₀ : GL (Fin 2) (AdeleRing (𝓞 K) K)) (t : InfinitePlace K → ℝ) (ht : ∀ v, 0 < t v) :
    ∀ᶠ v in cofinite, 𝒟.refFam φ g₀ t ht v = 𝒟.std v := by
  have h1 := eventually_rep (placeProj K) 𝒟.locRep 𝒟.finite_moved g₀ hφ
  have h2 : ∀ᶠ v : Place K in cofinite, v ∉ Set.range (Sum.inr : InfinitePlace K → Place K) :=
    (Set.finite_range _).compl_mem_cofinite
  filter_upwards [h1, h2] with v hv1 hv2
  rcases v with w | v
  · exact hv1
  · exact absurd ⟨v, rfl⟩ hv2

/-- **The terms of the theta series near `g₀`**: if the finite components of `r(g) Φ` are those
of `r(g₀) Φ`, then `r(g) Φ (x, u)` is the value of the reference tensor times the product over
the real places of `r(g_v) Φ_v (x, u) / e^{-t_v q_v(x)}`. -/
theorem weilRep_ptVec_apply_eq_ref {φ : ∀ v, 𝒟.space v}
    (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v) (hreal : ∀ v, φ (.inr v) = (𝒟.real v).stdSim)
    (g₀ g : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (hfin : ∀ w, (𝒟.fin w).simRepGL (evalFiniteGL K w g) (φ (.inl w)) =
      (𝒟.fin w).simRepGL (evalFiniteGL K w g₀) (φ (.inl w)))
    (t : InfinitePlace K → ℝ) (ht : ∀ v, 0 < t v) (x : n → K) (u : Kˣ) :
    (𝒟.weilRep g (ptVec hφ) : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      (∏ v : InfinitePlace K,
        ((𝒟.real v).simRepGL (realGL K v g) (𝒟.real v).stdSim : (n → ℝ) × ℝˣ → ℂ)
            ((fun i ↦ realEmb K v (x i)), Units.map (realEmb K v).toMonoidHom u) /
          (𝒟.real v).gauss (t v) (fun i ↦ realEmb K v (x i))) *
        (ptVec (𝒟.refFam_eventually hφ g₀ t ht) : (∀ v : Place K, placeVar K n v) → ℂ)
          (ratPoint x u) := by
  classical
  have hG : ∀ v : InfinitePlace K,
      (𝒟.real v).gauss (t v) (fun i ↦ realEmb K v (x i)) ≠ 0 := fun v ↦ by
    unfold RealWeilDatum.gauss
    exact Complex.exp_ne_zero _
  set c : Place K → ℂ := Sum.elim (fun _ ↦ 1) (fun v ↦
    ((𝒟.real v).simRepGL (realGL K v g) (𝒟.real v).stdSim : (n → ℝ) × ℝˣ → ℂ)
        ((fun i ↦ realEmb K v (x i)), Units.map (realEmb K v).toMonoidHom u) /
      (𝒟.real v).gauss (t v) (fun i ↦ realEmb K v (x i))) with hc
  have hsupp : mulSupport c ⊆
      (((∅ : Finset (FinPlace K)).disjSum (Finset.univ : Finset (InfinitePlace K)) :
        Finset (Place K)) : Set (Place K)) := by
    rintro (w | v) hv
    · exact absurd rfl hv
    · rw [Finset.mem_coe, Finset.inr_mem_disjSum]
      exact Finset.mem_univ v
  have hprod : ∏ᶠ v, c v = ∏ v : InfinitePlace K,
      ((𝒟.real v).simRepGL (realGL K v g) (𝒟.real v).stdSim : (n → ℝ) × ℝˣ → ℂ)
          ((fun i ↦ realEmb K v (x i)), Units.map (realEmb K v).toMonoidHom u) /
        (𝒟.real v).gauss (t v) (fun i ↦ realEmb K v (x i)) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_disjSum, Finset.prod_empty,
      one_mul]
    rfl
  rw [weilRep_ptVec, ← hprod]
  refine RestrictedTensor.pureTensor_eq_finprod_mul c ?_
    ((Finset.finite_toSet _).subset hsupp)
  rintro (w | v)
  · change ((𝒟.fin w).simRepGL (evalFiniteGL K w g) (φ (.inl w)) :
        (n → LocField w) × (LocField w)ˣ → ℂ) (ratPoint x u (.inl w)) =
      1 * ((𝒟.fin w).simRepGL (evalFiniteGL K w g₀) (φ (.inl w)) :
        (n → LocField w) × (LocField w)ˣ → ℂ) (ratPoint x u (.inl w))
    rw [one_mul, hfin w]
  · change ((𝒟.real v).simRepGL (realGL K v g) (φ (.inr v)) : (n → ℝ) × ℝˣ → ℂ)
        ((fun i ↦ realEmb K v (x i)), Units.map (realEmb K v).toMonoidHom u) =
      ((𝒟.real v).simRepGL (realGL K v g) (𝒟.real v).stdSim : (n → ℝ) × ℝˣ → ℂ)
          ((fun i ↦ realEmb K v (x i)), Units.map (realEmb K v).toMonoidHom u) /
        (𝒟.real v).gauss (t v) (fun i ↦ realEmb K v (x i)) *
        (𝒟.real v).gauss (t v) (fun i ↦ realEmb K v (x i))
    rw [hreal v, div_mul_cancel₀ _ (hG v)]

/-- **The theta series of a pure tensor is continuous on `GL₂(𝔸_K)`**, for a pure tensor that is
standard at the real places and at the finite places outside `S` (where the datum is
unramified), and fixed by a neighbourhood of `1` in `GL₂(K_w)` at each place `w ∈ S`. -/
theorem continuous_theta_ptVec (hrat : 𝒟.IsRational s) (S : Finset (FinPlace K))
    {φ : ∀ v, 𝒟.space v} (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v)
    (hstd : ∀ w, w ∉ S → φ (.inl w) = stdSim K w n)
    (hur : ∀ w, w ∉ S → (𝒟.fin w).IsUnramified)
    (hsm : ∀ w ∈ S, ∃ U : Set (GL (Fin 2) (LocField w)), U ∈ 𝓝 1 ∧
      ∀ κ ∈ U, (𝒟.fin w).simRepGL κ (φ (.inl w)) = φ (.inl w))
    (hreal : ∀ v, φ (.inr v) = (𝒟.real v).stdSim) (u : Kˣ) :
    Continuous fun g : GL (Fin 2) (AdeleRing (𝓞 K) K) ↦ 𝒟.theta g u (ptVec hφ) := by
  classical
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  choose! U hU1 hU2 using hsm
  have hb := fun v : InfinitePlace K ↦ RealWeilDatum.exists_bound_simRepGL_stdSim
    (realGL K v g₀) (Units.map (realEmb K v).toMonoidHom u)
  choose t C ht hC hbound using hb
  -- the neighbourhood of `g₀`
  have hN : ∀ᶠ g in 𝓝 g₀, (∀ w ∈ S, evalFiniteGL K w (g₀⁻¹ * g) ∈ U w) ∧
      ∀ w, w ∉ S → IsIntegralAt K w (g₀⁻¹ * g) := by
    have hc : ContinuousAt (fun g : GL (Fin 2) (AdeleRing (𝓞 K) K) ↦ g₀⁻¹ * g) g₀ :=
      (continuous_const.mul continuous_id).continuousAt
    have h1 := integralGL_mem_nhds K S U hU1
    rw [← inv_mul_cancel g₀] at h1
    exact hc.preimage_mem_nhds h1
  have hfin : ∀ᶠ g in 𝓝 g₀, ∀ w, (𝒟.fin w).simRepGL (evalFiniteGL K w g) (φ (.inl w)) =
      (𝒟.fin w).simRepGL (evalFiniteGL K w g₀) (φ (.inl w)) := by
    filter_upwards [hN] with g hg
    intro w
    have hgw : evalFiniteGL K w g = evalFiniteGL K w g₀ * evalFiniteGL K w (g₀⁻¹ * g) := by
      rw [← map_mul, mul_inv_cancel_left]
    rw [hgw, map_mul]
    change (𝒟.fin w).simRepGL (evalFiniteGL K w g₀)
      ((𝒟.fin w).simRepGL (evalFiniteGL K w (g₀⁻¹ * g)) (φ (.inl w))) = _
    congr 1
    by_cases hw : w ∈ S
    · exact hU2 w hw _ (hg.1 w hw)
    · rw [hstd w hw]
      exact (hur w hw).simRepGL_stdSim _ (hg.2 w hw).1 (hg.2 w hw).2
  have hbd : ∀ᶠ g in 𝓝 g₀, ∀ v : InfinitePlace K, ∀ x : n → ℝ,
      ‖((𝒟.real v).simRepGL (realGL K v g) (𝒟.real v).stdSim : (n → ℝ) × ℝˣ → ℂ)
        (x, Units.map (realEmb K v).toMonoidHom u)‖ ≤
        C v ^ (𝒟.real v).m * Real.exp (-t v * (𝒟.real v).q x) := by
    refine Filter.eventually_all.2 fun v ↦ ?_
    have h := (continuous_realGL K v).continuousAt.eventually (hbound v)
    filter_upwards [h] with g hg
    exact fun x ↦ hg (𝒟.real v) x
  -- the reference function and the factors
  set Ψ : 𝒟.schwartz := ptVec (𝒟.refFam_eventually hφ g₀ t ht) with hΨ
  set P : (n → K) → GL (Fin 2) (AdeleRing (𝓞 K) K) → ℂ := fun x g ↦
    ∏ v : InfinitePlace K,
      ((𝒟.real v).simRepGL (realGL K v g) (𝒟.real v).stdSim : (n → ℝ) × ℝˣ → ℂ)
          ((fun i ↦ realEmb K v (x i)), Units.map (realEmb K v).toMonoidHom u) /
        (𝒟.real v).gauss (t v) (fun i ↦ realEmb K v (x i)) with hP
  have hterm : ∀ᶠ g in 𝓝 g₀, ∀ x : n → K,
      (𝒟.weilRep g (ptVec hφ) : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
        P x g * (Ψ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) := by
    filter_upwards [hfin] with g hg
    exact fun x ↦ 𝒟.weilRep_ptVec_apply_eq_ref hφ hreal g₀ g hg t ht x u
  have hsumΨ : Summable fun x : n → K ↦
      ‖(Ψ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)‖ := by
    have h := summable_theta 𝒟 hrat 1 u Ψ
    rw [map_one] at h
    exact h.norm
  have hPc : ∀ x, Continuous (P x) := fun x ↦
    continuous_finsetProd _ fun v _ ↦
      (((𝒟.real v).continuous_simRepGL_stdSim _ _).comp (continuous_realGL K v)).div_const _
  have hPb : ∀ᶠ g in 𝓝 g₀, ∀ x, ‖P x g‖ ≤ ∏ v : InfinitePlace K, C v ^ (𝒟.real v).m := by
    filter_upwards [hbd] with g hg
    intro x
    rw [hP, norm_prod]
    refine Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) fun v _ ↦ ?_
    rw [norm_div, RealWeilDatum.norm_gauss, ofReal_re, div_le_iff₀ (Real.exp_pos _)]
    exact hg v _
  have hT : Tendsto (fun g ↦ ∑' x : n → K,
      P x g * (Ψ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)) (𝓝 g₀)
      (𝓝 (∑' x : n → K, P x g₀ * (Ψ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u))) :=
    tendsto_tsum_of_dominated_convergence
      (bound := fun x ↦ (∏ v : InfinitePlace K, C v ^ (𝒟.real v).m) *
        ‖(Ψ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)‖)
      (hsumΨ.mul_left _) (fun x ↦ (((hPc x).mul continuous_const).tendsto g₀))
      (by
        filter_upwards [hPb] with g hg x
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _))
  have heq : (fun g ↦ ∑' x : n → K,
      P x g * (Ψ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)) =ᶠ[𝓝 g₀]
      fun g ↦ 𝒟.theta g u (ptVec hφ) := by
    filter_upwards [hterm] with g hg
    exact (tsum_congr hg).symm
  exact ContinuousAt.congr hT heq

end AdelicWeilDatum

end ERH.Colmez
