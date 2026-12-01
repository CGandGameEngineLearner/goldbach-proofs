import New.Colmez.AdelicThetaSimilitude

/-!
# The partial theta series depends on `u` only modulo squares of scalars fixing `Φ`

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.1: the theta series is
`θ(g, φ)_K = ∑_{u ∈ μ_K² \ F^×} θ(g, u, φ)`, "well-defined since
`φ(αx, α⁻²u) = r(α⁻¹) φ(x, u) = φ(x, u)` for `α ∈ μ_K`".

In terms of `GL₂`: the central element `z(α) = α · 1` acts by
`r(z(α)) Φ (x, u) = χ(α) Φ(αx, α⁻²u)`, and for `α ∈ K^×`:

* `theta_sq_mul`: if `r(z(α)) Φ = Φ` then `θ(g, α² u, Φ) = θ(g, u, Φ)` for all `g`, `u`

(from `θ(γ g, u, Φ) = θ(g, (det γ)⁻¹ u, Φ)`, `theta_ratGL_mul`, and the centrality of `z(α)`).
So the sum over `u` modulo the squares of a group of such `α` is well defined.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField Matrix

/-- The central element `a · 1` of `GL₂(F)`. -/
def gl2Z {F : Type*} [CommRing F] (a : Fˣ) : GL (Fin 2) F :=
  Units.map (Matrix.scalar (Fin 2)).toMonoidHom a

lemma gl2Z_val {F : Type*} [CommRing F] (a : Fˣ) :
    (gl2Z a).1 = Matrix.scalar (Fin 2) (a : F) := rfl

lemma det_gl2Z {F : Type*} [CommRing F] (a : Fˣ) :
    GeneralLinearGroup.det (gl2Z a) = a * a := by
  refine Units.ext ?_
  rw [GeneralLinearGroup.val_det_apply, gl2Z_val, Matrix.det_fin_two]
  simp [Matrix.scalar_apply]

variable (K : Type) [Field K] [NumberField K]

/-- The rational central element commutes with `GL₂(𝔸_K)`. -/
lemma ratGL_gl2Z_mul (a : Kˣ) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    ratGL K (gl2Z a) * g = g * ratGL K (gl2Z a) := by
  refine Units.ext ?_
  have h : (ratGL K (gl2Z a)).1 =
      Matrix.scalar (Fin 2) (algebraMap K (AdeleRing (𝓞 K) K) (a : K)) := by
    change ((gl2Z a).1).map (algebraMap K (AdeleRing (𝓞 K) K)) = _
    rw [gl2Z_val]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  rw [Units.val_mul, Units.val_mul, h]
  exact (Matrix.scalar_commute _ (fun r' ↦ Commute.all _ r') g.1).eq

namespace AdelicWeilDatum

variable {K} [NumberField.IsTotallyReal K] [Algebra K Ω] {n : Type} [Fintype n]
  {𝒟 : AdelicWeilDatum K n} {s : n → Kˣ} {m : ℕ} {δ : Kˣ}

/-- **The partial theta series is unchanged when `u` is multiplied by the square of a scalar
that fixes `Φ`**: if `r(a · 1) Φ = Φ` for `a ∈ K^×`, then `θ(g, a² u, Φ) = θ(g, u, Φ)`. -/
theorem theta_sq_mul (hrat : 𝒟.IsRational s) (hdisc : 𝒟.HasDisc m δ) (a : Kˣ)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ) (Φ : 𝒟.schwartz)
    (hΦ : 𝒟.weilRep (ratGL K (gl2Z a)) Φ = Φ) :
    𝒟.theta g (a * a * u) Φ = 𝒟.theta g u Φ := by
  have h1 := 𝒟.theta_ratGL_mul hrat hdisc (gl2Z a) g (a * a * u) Φ
  rw [det_gl2Z, inv_mul_cancel_left] at h1
  rw [← h1, ratGL_gl2Z_mul]
  unfold theta
  refine tsum_congr fun x ↦ ?_
  rw [map_mul, mul_apply_eq_comp, hΦ]

end AdelicWeilDatum

end ERH.Colmez
