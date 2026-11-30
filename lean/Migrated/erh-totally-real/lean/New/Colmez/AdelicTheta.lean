import New.Colmez.AdelicWeilDatumOfPairs
import New.Colmez.LocalWeilUnipotent
import New.Colmez.GlobalAddChar

/-!
# The partial theta series and its invariance under the rational unipotent subgroup

Let `K` be a totally real number field and `𝒟` an adelic Weil datum which is *rational*: its
local forms are the localisations of one diagonal form `q(x) = ∑ s i · x i²` with coefficients
`s i ∈ K^×` (`AdelicWeilDatum.IsRational`).  For `Φ ∈ S(V(𝔸) × 𝔸^×)` (`𝒟.schwartz`),
`g ∈ GL₂(𝔸_K)` and `u ∈ K^×` the **partial theta series** of Yuan–Zhang §6.1 is

`θ(g, u, Φ) = ∑_{x ∈ V} r(g) Φ(x, u)`   (`AdelicWeilDatum.theta`),

the sum over the rational points `x ∈ K^n` embedded diagonally (`ratPoint x u`).

Main result (`theta_ratN_mul`): `θ(n(b) g, u, Φ) = θ(g, u, Φ)` for `b ∈ K` — the invariance
under the rational upper unipotent subgroup, term by term:
`r(n(b)) Φ(x, u) = ψ(b u q(x)) Φ(x, u)` at every place (`LocalWeilUnipotent.lean`) and the
product formula `∏_v ψ_v(t) = 1` for `t ∈ K` (`prod_localAddChar_mul_real`).

The invariance under the rational diagonal matrices (Hilbert reciprocity) and under the Weyl
element (Poisson summation, Weil reciprocity) are not in this file; nor is the convergence of
the series (the sum is a `tsum`; the invariance proved here holds term by term).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function

variable (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- The identification of the completion at a real place with `ℝ` restricts to the real
embedding on `K`. -/
lemma extensionEmbedding_evalInfinite_algebraMap (v : InfinitePlace K) (b : K) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal v)
      (evalInfinite K v (algebraMap K (AdeleRing (𝓞 K) K) b)) = realEmb K v b := by
  rw [evalInfinite_algebraMap]
  exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe _ _

/-- The rational upper unipotent element `n(b) = (1 b; 0 1)` of `GL₂(K) ⊂ GL₂(𝔸_K)`. -/
def ratN (b : K) : GL (Fin 2) (AdeleRing (𝓞 K) K) :=
  GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K)) (SpecialLinearGroup.toGL (sl2N b))

omit [NumberField.IsTotallyReal K] in
lemma evalFiniteGL_ratN (w : FinPlace K) (b : K) :
    evalFiniteGL K w (ratN K b) =
      SpecialLinearGroup.toGL (sl2N (algebraMap K (LocField w) b)) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  have key : ∀ y : K, evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) y) =
      algebraMap K (LocField w) y := fun _ ↦ rfl
  change evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) ((sl2N b).1 i j)) =
    (sl2N (algebraMap K (LocField w) b)).1 i j
  rw [key, sl2N_val, sl2N_val]
  fin_cases i <;> fin_cases j <;> simp

/-- The projection of `GL₂(𝔸_K)` to `GL₂(ℝ)` at a real place. -/
def realGL (v : InfinitePlace K) : GL (Fin 2) (AdeleRing (𝓞 K) K) →* GL (Fin 2) ℝ :=
  (GeneralLinearGroup.map (InfinitePlace.Completion.extensionEmbeddingOfIsReal
    (NumberField.IsTotallyReal.isReal v))).comp (evalInfiniteGL K v)

lemma realGL_ratN (v : InfinitePlace K) (b : K) :
    realGL K v (ratN K b) = SpecialLinearGroup.toGL (sl2N (realEmb K v b)) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal v)
      (evalInfinite K v (algebraMap K (AdeleRing (𝓞 K) K) ((sl2N b).1 i j))) =
    (sl2N (realEmb K v b)).1 i j
  rw [extensionEmbedding_evalInfinite_algebraMap, sl2N_val, sl2N_val]
  fin_cases i <;> fin_cases j <;> simp

variable {K} {n : Type} [Fintype n]

/-- The rational point `(x, u) ∈ V × K^×` embedded diagonally in `∏_v V(K_v) × K_v^×`. -/
def ratPoint (x : n → K) (u : Kˣ) : ∀ v : Place K, placeVar K n v
  | .inl w => (fun i ↦ algebraMap K (LocField w) (x i), locUnit w u)
  | .inr v => (fun i ↦ realEmb K v (x i), Units.map (realEmb K v).toMonoidHom u)

/-- The local factors of the character `ψ(t)`, `t ∈ K`, at all places. -/
def addCharFactor (t : K) : Place K → ℂ
  | .inl w => localAddCharC K w (algebraMap K (LocField w) t)
  | .inr v => cexp (-(2 * Real.pi * I * (realEmb K v t : ℂ)))

/-- The finite set of finite places where `t ∈ K` is not integral. -/
def badPlaces (t : K) : Finset (FinPlace K) :=
  (FiniteAdeleRing.finite_valued_one_lt (algebraMap K (𝔸f K) t)).toFinset

omit [NumberField.IsTotallyReal K] in
lemma valued_le_one_of_notMem_badPlaces {t : K} {w : FinPlace K} (hw : w ∉ badPlaces t) :
    Valued.v (algebraMap K (LocField w) t) ≤ 1 := by
  simp only [badPlaces, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_lt] at hw
  exact hw

lemma mulSupport_addCharFactor (t : K) :
    mulSupport (addCharFactor t) ⊆
      ((badPlaces t).disjSum (Finset.univ : Finset (InfinitePlace K)) : Finset (Place K)) := by
  intro v hv
  rcases v with w | v
  · rw [Finset.mem_coe, Finset.inl_mem_disjSum]
    by_contra hw
    refine hv ?_
    change localAddCharC K w (algebraMap K (LocField w) t) = 1
    rw [localAddCharC_apply, localAddChar_eq_one_of_mem K w
      (valued_le_one_of_notMem_badPlaces hw)]
    rfl
  · rw [Finset.mem_coe, Finset.inr_mem_disjSum]
    exact Finset.mem_univ v

/-- **The product formula** for the character factors: `∏_v ψ_v(t) = 1` for `t ∈ K`. -/
theorem finprod_addCharFactor (t : K) : ∏ᶠ v, addCharFactor t v = 1 := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (mulSupport_addCharFactor t), Finset.prod_disjSum]
  exact prod_localAddChar_mul_real K t (badPlaces t)
    fun w hw ↦ valued_le_one_of_notMem_badPlaces hw

namespace AdelicWeilDatum

/-- The adelic Weil datum is the family of localisations of the diagonal form
`∑ s i · x i²` with coefficients in `K^×`. -/
structure IsRational (𝒟 : AdelicWeilDatum K n) (s : n → Kˣ) : Prop where
  fin : ∀ (w : FinPlace K) (i : n), (𝒟.fin w).s i = locUnit w (s i)
  real : ∀ (v : InfinitePlace K) (i : n), (𝒟.real v).s i = realEmb K v (s i)

variable {𝒟 : AdelicWeilDatum K n} {s : n → Kˣ}

/-- The value `b · u · q(x) ∈ K` of the form. -/
def formValue (s : n → Kˣ) (b : K) (x : n → K) (u : Kˣ) : K :=
  ∑ i, b * (u : K) * (s i : K) * x i * x i

omit [NumberField.IsTotallyReal K] in
/-- Finite place: the operator of `n(b)` at a rational point. -/
lemma finRep_ratN_apply {w : FinPlace K} (D : WeilDatum K w n)
    (hs : ∀ i, D.s i = locUnit w (s i)) (b : K) (x : n → K) (u : Kˣ) (φ : simSpace K w n) :
    (D.simRepGL (evalFiniteGL K w (ratN K b)) φ : (n → LocField w) × (LocField w)ˣ → ℂ)
        (fun i ↦ algebraMap K (LocField w) (x i), locUnit w u) =
      localAddCharC K w (algebraMap K (LocField w) (formValue s b x u)) *
        (φ : (n → LocField w) × (LocField w)ˣ → ℂ)
          (fun i ↦ algebraMap K (LocField w) (x i), locUnit w u) := by
  rw [evalFiniteGL_ratN, WeilDatum.simRepGL_sl2N_apply]
  congr 2
  change ∑ i, algebraMap K (LocField w) b * ((locUnit w u : (LocField w)ˣ) : LocField w) *
      (D.s i : LocField w) * algebraMap K (LocField w) (x i) *
        algebraMap K (LocField w) (x i) = algebraMap K (LocField w) (formValue s b x u)
  rw [formValue, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hs i, coe_locUnit, coe_locUnit, map_mul, map_mul, map_mul, map_mul]

/-- Real place: the operator of `n(b)` at a rational point. -/
lemma realRep_ratN_apply (v : InfinitePlace K) (D : RealWeilDatum n)
    (hs : ∀ i, D.s i = realEmb K v (s i)) (b : K) (x : n → K) (u : Kˣ) (φ : D.simSpace) :
    (D.simRepGL (realGL K v (ratN K b)) φ : (n → ℝ) × ℝˣ → ℂ)
        (fun i ↦ realEmb K v (x i), Units.map (realEmb K v).toMonoidHom u) =
      cexp (-(2 * Real.pi * I * (realEmb K v (formValue s b x u) : ℂ))) *
        (φ : (n → ℝ) × ℝˣ → ℂ)
          (fun i ↦ realEmb K v (x i), Units.map (realEmb K v).toMonoidHom u) := by
  rw [realGL_ratN, RealWeilDatum.simRepGL_sl2N_apply]
  congr 2
  change -(2 * Real.pi * I * ((realEmb K v b * realEmb K v (u : K) : ℝ) : ℂ)) *
      ((D.q (fun i ↦ realEmb K v (x i)) : ℝ) : ℂ) =
    -(2 * Real.pi * I * (realEmb K v (formValue s b x u) : ℂ))
  have hq : realEmb K v b * realEmb K v (u : K) * D.q (fun i ↦ realEmb K v (x i)) =
      realEmb K v (formValue s b x u) := by
    rw [formValue, map_sum, RealWeilDatum.q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hs i, map_mul, map_mul, map_mul, map_mul]
    ring
  rw [← hq]
  push_cast
  ring

/-- At every place the local operator of `n(b)` multiplies the value at a rational point by the
local factor of `ψ(b u q(x))`. -/
theorem locRep_ratN_apply (h𝒟 : 𝒟.IsRational s) (b : K) (x : n → K) (u : Kˣ) (v : Place K)
    (φ : 𝒟.space v) :
    (𝒟.locRep v (placeProj K v (ratN K b)) φ : placeVar K n v → ℂ) (ratPoint x u v) =
      addCharFactor (formValue s b x u) v * (φ : placeVar K n v → ℂ) (ratPoint x u v) := by
  rcases v with w | v
  · exact finRep_ratN_apply (𝒟.fin w) (h𝒟.fin w) b x u φ
  · exact realRep_ratN_apply v (𝒟.real v) (h𝒟.real v) b x u φ

variable (𝒟) in
/-- **The partial theta series** `θ(g, u, Φ) = ∑_{x ∈ V} r(g) Φ(x, u)` (Yuan–Zhang §6.1). -/
def theta (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ) (Φ : 𝒟.schwartz) : ℂ :=
  ∑' x : n → K, (𝒟.weilRep g Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)

/-- **`r(n(b)) Φ` and `Φ` agree at the rational points** (`b ∈ K`). -/
theorem weilRep_ratN_apply_ratPoint (h𝒟 : 𝒟.IsRational s) (b : K) (Φ : 𝒟.schwartz) (x : n → K)
    (u : Kˣ) :
    (𝒟.weilRep (ratN K b) Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) := by
  obtain ⟨Φ, hΦ⟩ := Φ
  refine Submodule.span_induction (p := fun Ψ hΨ ↦
    (𝒟.weilRep (ratN K b) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      Ψ (ratPoint x u)) ?_ ?_ ?_ ?_ hΦ
  · rintro Ψ ⟨φ, hφ, rfl⟩
    have h1 := 𝒟.weilRep_ptVec (ratN K b) hφ
    change (𝒟.weilRep (ratN K b) (ptVec hφ) : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = _
    rw [h1]
    exact pureTensor_eq_of_mul (addCharFactor (formValue s b x u))
      (fun v ↦ locRep_ratN_apply h𝒟 b x u v (φ v))
      ((Finset.finite_toSet _).subset (mulSupport_addCharFactor _)) (finprod_addCharFactor _)
  · have : (⟨0, 𝒟.schwartz.zero_mem⟩ : 𝒟.schwartz) = 0 := rfl
    rw [this, map_zero]
    rfl
  · intro Ψ Ψ' hΨ hΨ' h h'
    have : (⟨Ψ + Ψ', 𝒟.schwartz.add_mem hΨ hΨ'⟩ : 𝒟.schwartz) = ⟨Ψ, hΨ⟩ + ⟨Ψ', hΨ'⟩ := rfl
    rw [this, map_add]
    change (𝒟.weilRep (ratN K b) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) +
      (𝒟.weilRep (ratN K b) ⟨Ψ', hΨ'⟩ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) = _
    rw [h, h']
    rfl
  · intro c Ψ hΨ h
    have : (⟨c • Ψ, 𝒟.schwartz.smul_mem c hΨ⟩ : 𝒟.schwartz) = c • ⟨Ψ, hΨ⟩ := rfl
    rw [this, map_smul]
    change c * (𝒟.weilRep (ratN K b) ⟨Ψ, hΨ⟩ : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = _
    rw [h]
    rfl

/-- **The partial theta series is invariant under the rational upper unipotent subgroup**:
`θ(n(b) g, u, Φ) = θ(g, u, Φ)` for `b ∈ K`. -/
theorem theta_ratN_mul (h𝒟 : 𝒟.IsRational s) (b : K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (u : Kˣ) (Φ : 𝒟.schwartz) : 𝒟.theta (ratN K b * g) u Φ = 𝒟.theta g u Φ := by
  unfold theta
  refine tsum_congr fun x ↦ ?_
  rw [map_mul, mul_apply_eq_comp]
  exact weilRep_ratN_apply_ratPoint h𝒟 b _ x u

end AdelicWeilDatum

end ERH.Colmez
