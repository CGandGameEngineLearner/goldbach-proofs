import New.Colmez.GlobalIntertwining
import New.Colmez.QuadCharHilbert
import New.Colmez.AdelicWeilDatumRational
import New.Reduction.Zeros.PrimeError

/-!
# The product of the local intertwining integrals for the CM extension `k(√-δ) / k`

For the parameters `P` of the tree (`P.F = k(√-δ)`, `δ = P.δ` totally positive with
`4 ∣ 1 + δ`), the binary form `x² + δ z²` — the norm form of `P.F / k` — has an adelic Weil datum
`𝒟` (`AdelicWeilDatum.ofPosPair 1 δ`) of discriminant `-δ`.  At every finite place `v` where `𝒟`
is unramified, the quadratic character of the local datum at a uniformiser is the value of the
tree's quadratic ray-class character:

`χ_v(ϖ_v) = (-δ, ϖ_v)_v = P.quadChar v`   (`chiC_uniformizer_eq_quadChar`),

so by `hasProd_intertwining` the product of the local intertwining integrals over the unramified
places is, for real `s > 1`,

`L(s, η) / L(s + 1, η)` divided by the quotients of Euler factors of the finitely many other
places, with `L(s, η) = New.entireRayHeckeL k P.quadChar s` — the `L`-function whose logarithmic
derivative at `0` is the right-hand side of Yuan–Zhang Theorem 1.7
(**`hasProd_intertwining_quadChar`**).

This is "Decomposition of constant term" of Yuan–Zhang §7.1 at the unramified places, on the
actual character `P.quadChar`; the ramified and real places and the continuation to `s = 0` are
not in this file.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Complex DedekindZetaZeroFree MeasureTheory

open scoped Classical

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The element `δ = P.δ` as a unit of `k`. -/
def deltaUnit (P : New.Parameters k) : kˣ :=
  Units.mk0 (P.δ : k) fun h ↦ by
    have h1 := P.δ_totPos P.basePlace.embedding
    rw [h, map_zero, Complex.zero_re] at h1
    exact lt_irrefl _ h1

lemma coe_deltaUnit (P : New.Parameters k) : ((deltaUnit P : kˣ) : k) = (P.δ : k) := rfl

lemma isTotallyPositive_deltaUnit (P : New.Parameters k) :
    IsTotallyPositive (deltaUnit P).val := by
  intro φ
  change 0 < φ (P.δ : k)
  have h := P.δ_totPos ((Complex.ofRealHom).comp φ)
  simpa using h

omit [NumberField k] [NumberField.IsTotallyReal k] in
lemma isTotallyPositive_one : IsTotallyPositive ((1 : kˣ) : k) := by
  intro φ
  simp

variable [Algebra k Ω]

/-- The adelic Weil datum of the norm form `x² + δ z²` of `P.F = k(√-δ)` over `k`. -/
def normFormDatum (P : New.Parameters k) : AdelicWeilDatum k (Fin 2) :=
  AdelicWeilDatum.ofPosPair 1 (deltaUnit P) isTotallyPositive_one (isTotallyPositive_deltaUnit P)

lemma normFormDatum_isRational (P : New.Parameters k) :
    (normFormDatum P).IsRational ![1, deltaUnit P] :=
  AdelicWeilDatum.isRational_ofPosPair _ _ _ _

lemma normFormDatum_hasDisc (P : New.Parameters k) :
    (normFormDatum P).HasDisc 1 (-(deltaUnit P * 1⁻¹)) :=
  AdelicWeilDatum.hasDisc_ofPosPair _ _ _ _

/-- **At an unramified place the local character at a uniformiser is the value of
`P.quadChar`.** -/
theorem chiC_uniformizer_eq_quadChar (P : New.Parameters k) (v : FinPlace k)
    (h : ((normFormDatum P).fin v).IsUnramified) :
    ((normFormDatum P).fin v).chiC (uniformizer v) = P.quadChar v.asIdeal := by
  have h2 : (2 : 𝓞 k) ∉ v.asIdeal := by
    intro hmem
    have h1 := (v_algebraMap_int_lt_one_iff v (2 : 𝓞 k)).2 hmem
    have h3 : algebraMap k (LocField v) (algebraMap (𝓞 k) k (2 : 𝓞 k)) = (2 : LocField v) := by
      rw [map_ofNat, map_ofNat]
    rw [h3, h.two] at h1
    exact lt_irrefl _ h1
  have hδ : P.δ ∉ v.asIdeal := by
    intro hmem
    have h1 := (v_algebraMap_int_lt_one_iff v P.δ).2 hmem
    have h3 := h.coeff 1
    rw [(normFormDatum_isRational P).fin v 1] at h3
    have h4 : ((locUnit v (![1, deltaUnit P] 1) : (LocField v)ˣ) : LocField v) =
        algebraMap k (LocField v) (algebraMap (𝓞 k) k P.δ) := rfl
    rw [h4] at h3
    rw [h3] at h1
    exact lt_irrefl _ h1
  rw [WeilDatum.chiC, (normFormDatum_hasDisc P).chi v, P.quadChar_apply_prime]
  exact hilbertSymbol_uniformizer_eq_quadCharPrime P.δ P.four_dvd_one_add_δ v hδ h2 _ (by
    simp [coe_deltaUnit])

/-- **The product of the local intertwining integrals of the norm form of `P.F / k` over the
unramified places** is `L(s, η) / L(s + 1, η)`, `η = P.quadChar`, divided by the quotients of
Euler factors of the finitely many places where the datum is ramified (real `s > 1`). -/
theorem hasProd_intertwining_quadChar (P : New.Parameters k) {s : ℝ} (hs : 1 < s) :
    HasProd (fun v : FinPlace k ↦
        if v ∈ (normFormDatum P).unram.toFinset then 1
        else ∫ b : LocField v, ((normFormDatum P).fin v).eisSec (s : ℂ) b)
      (entireRayHeckeL k P.quadChar (s : ℂ) / entireRayHeckeL k P.quadChar ((s : ℂ) + 1) /
        ∏ v ∈ (normFormDatum P).unram.toFinset, eulerQuot v (P.quadChar v.asIdeal) s) := by
  refine hasProd_intertwining P.isPrime_span_δ.2.1 P.quadChar P.quadChar_not_isPrincipal
    (fun v ↦ (normFormDatum P).fin v) _ (fun v hv ↦ ?_) hs
  have hur : ((normFormDatum P).fin v).IsUnramified := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
    exact hv
  exact ⟨hur, (normFormDatum_hasDisc P).fin_m v, chiC_uniformizer_eq_quadChar P v hur⟩

end ERH.Colmez
