import New.Colmez.AdelicWeilDatumRational

/-!
# The Weyl element of the theta series: reduction to Poisson summation up to a constant

Setting of `AdelicTheta.lean`, `AdelicThetaDiagonal.lean`: a rational adelic Weil datum `𝒟` with a
discriminant, `u ∈ K^×`, and `T_u(Φ) = ∑_{x ∈ K^n} Φ(x, u)` (`thetaVal`), so that
`θ(g, u, Φ) = T_u(r(g) Φ)`.

**`thetaVal_ratW_of_const`**: if `T_u(r(w) Φ) = c · T_u(Φ)` for all `Φ` with ONE constant
`c ≠ 0`, and `T_u` is not identically zero, then `c = 1`: `T_u(r(w) Φ) = T_u(Φ)`.

Proof: apply `T_u` to the relation `w n(b) w = m(-b⁻¹) n(-b) w n(-b⁻¹)` of `SL₂(K)` (`b = 1`)
and use the invariance of `T_u` under `r(n(b))` and `r(m(a))` (`thetaVal_ratN`,
`thetaVal_ratM`): the left side gives `c² T_u(Φ)`, the right side `c T_u(Φ)`.

So the invariance of the theta series of Yuan–Zhang §6.1 under the Weyl element
(`theta_ratW_mul_of_const`) needs Poisson summation only **up to a constant independent of `Φ`**:
the product formula for the Weil indices and for the measure constants (Weil reciprocity) is a
consequence and does not have to be computed.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix

section Rational

variable (K : Type) [Field K] [NumberField K]

/-- `SL₂(K) → GL₂(𝔸_K)`. -/
def ratSL : SpecialLinearGroup (Fin 2) K →* GL (Fin 2) (AdeleRing (𝓞 K) K) :=
  (GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K))).comp SpecialLinearGroup.toGL

/-- The rational Weyl element `w = (0 1; -1 0)` of `SL₂(K) ⊂ GL₂(𝔸_K)`. -/
def ratW : GL (Fin 2) (AdeleRing (𝓞 K) K) := ratSL K sl2W

lemma ratN_eq (b : K) : ratN K b = ratSL K (sl2N b) := rfl

lemma ratM_eq (a : Kˣ) : ratM K a = ratSL K (sl2M a) := rfl

/-- The relation `w n(b) w = m(-b⁻¹) n(-b) w n(-b⁻¹)` in `GL₂(𝔸_K)`. -/
theorem ratW_ratN_ratW (b : Kˣ) :
    ratW K * ratN K (b : K) * ratW K =
      ratM K (-b⁻¹) * ratN K (-(b : K)) * ratW K * ratN K (-((b⁻¹ : Kˣ) : K)) := by
  simp only [ratW, ratN_eq, ratM_eq, ← map_mul]
  rw [sl2Relations_self.W_N_W b]

end Rational

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n : Type}
  [Fintype n] {𝒟 : AdelicWeilDatum K n}

variable (𝒟) in
/-- `T_u(Φ) = ∑_{x ∈ K^n} Φ(x, u)`: the sum of `Φ` over the rational points. -/
def thetaVal (u : Kˣ) (Φ : 𝒟.schwartz) : ℂ :=
  ∑' x : n → K, (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)

lemma theta_eq_thetaVal (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ) (Φ : 𝒟.schwartz) :
    𝒟.theta g u Φ = 𝒟.thetaVal u (𝒟.weilRep g Φ) := rfl

/-- `T_u(r(n(b)) Φ) = T_u(Φ)` for `b ∈ K`. -/
lemma thetaVal_ratN {s : n → Kˣ} (h𝒟 : 𝒟.IsRational s) (b : K) (u : Kˣ) (Φ : 𝒟.schwartz) :
    𝒟.thetaVal u (𝒟.weilRep (ratN K b) Φ) = 𝒟.thetaVal u Φ :=
  tsum_congr fun x ↦ weilRep_ratN_apply_ratPoint h𝒟 b Φ x u

variable [Algebra K Ω]

/-- `T_u(r(m(a)) Φ) = T_u(Φ)` for `a ∈ K^×`. -/
lemma thetaVal_ratM {m : ℕ} {δ : Kˣ} (h𝒟 : 𝒟.HasDisc m δ) (a : Kˣ) (u : Kˣ) (Φ : 𝒟.schwartz) :
    𝒟.thetaVal u (𝒟.weilRep (ratM K a) Φ) = 𝒟.thetaVal u Φ := by
  unfold thetaVal
  rw [tsum_congr fun x ↦ weilRep_ratM_apply_ratPoint h𝒟 a Φ x u]
  exact (scaleEquiv a).tsum_eq fun y ↦
    (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint y u)

/-- **Poisson summation up to a constant implies the invariance under the Weyl element.**
If `T_u(r(w) Φ) = c T_u(Φ)` for all `Φ` with one constant `c ≠ 0`, and `T_u ≠ 0`, then
`T_u(r(w) Φ) = T_u(Φ)`. -/
theorem thetaVal_ratW_of_const {s : n → Kˣ} {m : ℕ} {δ : Kˣ} (hrat : 𝒟.IsRational s)
    (hdisc : 𝒟.HasDisc m δ) (u : Kˣ) (c : ℂ) (hc0 : c ≠ 0)
    (hc : ∀ Φ : 𝒟.schwartz, 𝒟.thetaVal u (𝒟.weilRep (ratW K) Φ) = c * 𝒟.thetaVal u Φ)
    (hne : ∃ Φ : 𝒟.schwartz, 𝒟.thetaVal u Φ ≠ 0) (Φ : 𝒟.schwartz) :
    𝒟.thetaVal u (𝒟.weilRep (ratW K) Φ) = 𝒟.thetaVal u Φ := by
  obtain ⟨Φ₀, hΦ₀⟩ := hne
  have hrel := ratW_ratN_ratW K (1 : Kˣ)
  have h1 : 𝒟.thetaVal u (𝒟.weilRep (ratW K * ratN K ((1 : Kˣ) : K) * ratW K) Φ₀) =
      c * (c * 𝒟.thetaVal u Φ₀) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hc, thetaVal_ratN hrat, hc]
  have h2 : 𝒟.thetaVal u (𝒟.weilRep (ratM K (-(1 : Kˣ)⁻¹) * ratN K (-((1 : Kˣ) : K)) * ratW K *
      ratN K (-(((1 : Kˣ)⁻¹ : Kˣ) : K))) Φ₀) = c * 𝒟.thetaVal u Φ₀ := by
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      thetaVal_ratM hdisc, thetaVal_ratN hrat, hc, thetaVal_ratN hrat]
  rw [hrel, h2] at h1
  have h3 : c * 𝒟.thetaVal u Φ₀ = 𝒟.thetaVal u Φ₀ := mul_left_cancel₀ hc0 h1.symm
  have h4 : c = 1 := by
    have h5 : (c - 1) * 𝒟.thetaVal u Φ₀ = 0 := by rw [sub_mul, one_mul, h3, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right hΦ₀)
  rw [hc, h4, one_mul]

/-- **The partial theta series is invariant under the rational Weyl element**, given Poisson
summation up to a nonzero constant. -/
theorem theta_ratW_mul_of_const {s : n → Kˣ} {m : ℕ} {δ : Kˣ} (hrat : 𝒟.IsRational s)
    (hdisc : 𝒟.HasDisc m δ) (u : Kˣ) (c : ℂ) (hc0 : c ≠ 0)
    (hc : ∀ Φ : 𝒟.schwartz, 𝒟.thetaVal u (𝒟.weilRep (ratW K) Φ) = c * 𝒟.thetaVal u Φ)
    (hne : ∃ Φ : 𝒟.schwartz, 𝒟.thetaVal u Φ ≠ 0) (g : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (Φ : 𝒟.schwartz) : 𝒟.theta (ratW K * g) u Φ = 𝒟.theta g u Φ := by
  rw [theta_eq_thetaVal, theta_eq_thetaVal, map_mul, mul_apply_eq_comp]
  exact thetaVal_ratW_of_const hrat hdisc u c hc0 hc hne _

end AdelicWeilDatum

end ERH.Colmez
