import New.Colmez.GlobalIntertwiningQuadChar
import New.Colmez.LocalIntertwiningGL

/-!
# The unramified part of the constant term at a general `(g, u)`

Yuan–Zhang §7.1, "Decomposition of constant term": for `g ∈ GL₂(𝔸_K)` and `u ∈ K^×` the
intertwining integral of the Eisenstein section is a product of local integrals, and at an
unramified finite place `v`

`∫_{K_v} Φ_s(w n(b) g_v, u) db = L_v(s, η)/L_v(s+1, η) · W°_v(s, g_v, u)`,
`W°_v(s, g_v, u) = χ_v(u) δ_v(g_v)^{-s} r(g_v) φ⁰_v(0, u)`   (`WeilDatum.normTerm`)

(`IsUnramified.integral_eisSecGL`), with `W°_v = 1` when `g_v ∈ GL₂(O_v)` and `u ∈ O_v^×`
(`IsUnramified.normTerm_eq_one`).  Hence, for real `s > 1`:

* **`hasProd_intertwining_GL`**: the product over `v ∉ S` of the local integrals at `(g_v, u_v)`
  converges to `L(s, η)/L(s+1, η)` divided by the Euler quotients of `S`, times the finite
  product of the normalised terms `W°_v(s, g_v, u_v)`;
* **`hasProd_intertwining_quadChar_GL`**: the same for the norm form of `P.F / k`, the character
  `P.quadChar`, an adelic `g ∈ GL₂(𝔸_k)` and `u ∈ k^×`.

The places of `S` (ramified, dyadic), the real places and the continuation to `s = 0` are not in
this file.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Complex DedekindZetaZeroFree MeasureTheory Matrix

open scoped Classical

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- The normalised local term `W°(s, g, u) = χ(u) δ(g)^{-s} r(g) φ⁰(0, u)`. -/
def normTerm (s : ℂ) (g : GL (Fin 2) (LocField w)) (u : (LocField w)ˣ) : ℂ :=
  D.chiC u * (cexp (-(s * Real.log (nonarchDelta g.1))) *
    (D.simRepGL g (stdSim K w n) : (n → LocField w) × (LocField w)ˣ → ℂ) (0, u))

/-- The normalised local term is `1` for `g ∈ GL₂(O_w)` and a unit `u`. -/
theorem IsUnramified.normTerm_eq_one {D : WeilDatum K w n} (h : D.IsUnramified) (s : ℂ)
    (g : GL (Fin 2) (LocField w)) (hg : ∀ i j, g.1 i j ∈ LocInt w)
    (hdet : Valued.v ((GeneralLinearGroup.det g : (LocField w)ˣ) : LocField w) = 1)
    (u : (LocField w)ˣ) (hu : Valued.v (u : LocField w) = 1) : D.normTerm s g u = 1 := by
  unfold normTerm
  have hδ : nonarchDelta g.1 = 1 := by
    refine nonarchDelta_of_integral g.1
      (fun i j ↦ (mem_LocInt_iff_norm_le_one K).1 (hg i j)) ?_
    rw [← GeneralLinearGroup.val_det_apply]
    exact norm_eq_one_of_valued_eq_one (K := K) (w := w) hdet
  rw [h.chiC_eq_one_of_unit hu, h.simRepGL_stdSim g hg hdet, hδ, Real.log_one]
  change _ * (_ * (if Valued.v (u : LocField w) = 1 then stdSchwartz K w n 0 else 0)) = 1
  rw [ite_eq_left_of_eq_true _ _ (eq_true hu),
    stdSchwartz_of_mem (x := (0 : n → LocField w)) fun i ↦ zero_mem _]
  simp

end WeilDatum

variable {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}

/-- **The unramified part of the constant term at a general `(g, u)`**: for local data of
dimension two, unramified with `χ_v(ϖ_v) = η(v)` outside `S`, local elements `g_v`, `u_v` that
are integral units outside a finite set `T`, and real `s > 1`, the product over `v ∉ S` of the
local intertwining integrals is `L(s, η)/L(s+1, η)` divided by the Euler quotients of `S`, times
the finite product of the normalised terms. -/
theorem hasProd_intertwining_GL {n : Type} [Fintype n] (hm : m ≠ ⊥) (η : RayClassCharacter k m)
    (hnon : ¬ η.IsPrincipal) (D : ∀ v : FinPlace k, WeilDatum k v n) (S T : Finset (FinPlace k))
    (hD : ∀ v, v ∉ S → (D v).IsUnramified ∧ (D v).m = 1 ∧
      (D v).chiC (uniformizer v) = η v.asIdeal)
    (g : ∀ v : FinPlace k, GL (Fin 2) (LocField v)) (u : ∀ v : FinPlace k, (LocField v)ˣ)
    (hT : ∀ v, v ∉ T → (∀ i j, (g v).1 i j ∈ LocInt v) ∧
      Valued.v ((GeneralLinearGroup.det (g v) : (LocField v)ˣ) : LocField v) = 1 ∧
      Valued.v ((u v : (LocField v)ˣ) : LocField v) = 1) {s : ℝ} (hs : 1 < s) :
    HasProd (fun v : FinPlace k ↦ if v ∈ S then 1 else
        ∫ b : LocField v, (D v).eisSecGL (s : ℂ)
          (SpecialLinearGroup.toGL (sl2W * sl2N b) * g v) (u v))
      (entireRayHeckeL k η (s : ℂ) / entireRayHeckeL k η ((s : ℂ) + 1) /
          (∏ v ∈ S, eulerQuot v (η v.asIdeal) s) *
        ∏ v ∈ T, if v ∈ S then 1 else (D v).normTerm (s : ℂ) (g v) (u v)) := by
  have h1 := hasProd_eulerQuot hm η hnon S hs
  have h2 : HasProd (fun v : FinPlace k ↦
      if v ∈ S then 1 else (D v).normTerm (s : ℂ) (g v) (u v))
      (∏ v ∈ T, if v ∈ S then 1 else (D v).normTerm (s : ℂ) (g v) (u v)) := by
    refine hasProd_prod_of_ne_finset_one fun v hv ↦ ?_
    by_cases hS : v ∈ S
    · simp [hS]
    · simp only [hS, ↓reduceIte]
      obtain ⟨hg, hdet, hu⟩ := hT v hv
      exact (hD v hS).1.normTerm_eq_one _ _ hg hdet _ hu
  have hfun : (fun v : FinPlace k ↦ if v ∈ S then 1 else
      ∫ b : LocField v, (D v).eisSecGL (s : ℂ)
        (SpecialLinearGroup.toGL (sl2W * sl2N b) * g v) (u v)) =
      fun v : FinPlace k ↦ (if v ∈ S then 1 else eulerQuot v (η v.asIdeal) s) *
        (if v ∈ S then 1 else (D v).normTerm (s : ℂ) (g v) (u v)) := by
    funext v
    by_cases hS : v ∈ S
    · simp [hS]
    · obtain ⟨hur, hm1, hχ⟩ := hD v hS
      have hs' : 0 < ((s : ℝ) : ℂ).re := by
        simp only [Complex.ofReal_re]
        linarith
      simp only [hS, ↓reduceIte]
      rw [hur.integral_eisSecGL hm1 (s : ℂ) hs' (g v) (u v), hχ, eulerQuot, WeilDatum.normTerm]
      ring
  rw [hfun]
  exact h1.mul h2

variable [NumberField.IsTotallyReal k] [Algebra k Ω]

/-- The finite places where `g ∈ GL₂(𝔸_k)` is not in `GL₂(O_v)` or `u ∈ k^×` is not a unit. -/
def badGU (g : GL (Fin 2) (AdeleRing (𝓞 k) k)) (u : kˣ) : Finset (FinPlace k) :=
  (finite_not_integralGL k g).toFinset ∪ (finite_valued_ne_one k u).toFinset

/-- **The unramified part of the constant term of the Eisenstein series of the norm form of
`P.F / k`** at `g ∈ GL₂(𝔸_k)`, `u ∈ k^×`, real `s > 1`: the product over the unramified places of
the local intertwining integrals is `L(s, η)/L(s+1, η)`, `η = P.quadChar`, divided by the Euler
quotients of the ramified places, times the finite product of the normalised terms
`χ_v(u) δ_v(g_v)^{-s} r(g_v) φ⁰_v(0, u)`. -/
theorem hasProd_intertwining_quadChar_GL (P : New.Parameters k)
    (g : GL (Fin 2) (AdeleRing (𝓞 k) k)) (u : kˣ) {s : ℝ} (hs : 1 < s) :
    HasProd (fun v : FinPlace k ↦
        if v ∈ (normFormDatum P).unram.toFinset then 1
        else ∫ b : LocField v, ((normFormDatum P).fin v).eisSecGL (s : ℂ)
          (SpecialLinearGroup.toGL (sl2W * sl2N b) * evalFiniteGL k v g) (locUnit v u))
      (entireRayHeckeL k P.quadChar (s : ℂ) / entireRayHeckeL k P.quadChar ((s : ℂ) + 1) /
          (∏ v ∈ (normFormDatum P).unram.toFinset, eulerQuot v (P.quadChar v.asIdeal) s) *
        ∏ v ∈ badGU g u, if v ∈ (normFormDatum P).unram.toFinset then 1
          else ((normFormDatum P).fin v).normTerm (s : ℂ) (evalFiniteGL k v g) (locUnit v u)) := by
  refine hasProd_intertwining_GL P.isPrime_span_δ.2.1 P.quadChar P.quadChar_not_isPrincipal
    (fun v ↦ (normFormDatum P).fin v) _ (badGU g u) (fun v hv ↦ ?_)
    (fun v ↦ evalFiniteGL k v g) (fun v ↦ locUnit v u) (fun v hv ↦ ?_) hs
  · have hur : ((normFormDatum P).fin v).IsUnramified := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
      exact hv
    exact ⟨hur, (normFormDatum_hasDisc P).fin_m v, chiC_uniformizer_eq_quadChar P v hur⟩
  · rw [badGU, Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2⟩

end ERH.Colmez
