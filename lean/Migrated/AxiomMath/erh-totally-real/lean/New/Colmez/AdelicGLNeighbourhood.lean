import New.Colmez.AdelicTheta

/-!
# Neighbourhoods of `1` in `GL₂(𝔸_K)`

* `continuous_evalFiniteGL`, `continuous_realGL`: the projections of `GL₂(𝔸_K)` to the local
  groups are continuous;
* `isIntegralAt_of_valued_le_one`: if the entries of `h_w` and of `h_w⁻¹` are integral then
  `h_w ∈ GL₂(O_w)`;
* **`integralGL_mem_nhds`**: for a finite set `S` of finite places and neighbourhoods `U w` of
  `1` in `GL₂(K_w)` (`w ∈ S`), the set of `h ∈ GL₂(𝔸_K)` with `h_w ∈ U w` for `w ∈ S` and
  `h_w ∈ GL₂(O_w)` for all finite `w ∉ S` is a neighbourhood of `1`.

Consumer: the continuity of the theta series on `GL₂(𝔸)` (`ThetaContinuous.lean`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter Topology

variable (K : Type) [Field K] [NumberField K]

lemma continuous_evalFinite (w : FinPlace K) : Continuous (evalFinite K w) :=
  (RestrictedProduct.continuous_eval w).comp continuous_snd

lemma continuous_evalInfinite (v : InfinitePlace K) : Continuous (evalInfinite K v) :=
  (continuous_apply v).comp continuous_fst

lemma continuous_evalFiniteGL (w : FinPlace K) :
    Continuous (evalFiniteGL (n := Fin 2) K w) :=
  continuous_map_GL _ (continuous_evalFinite K w)

lemma continuous_realGL [NumberField.IsTotallyReal K] (v : InfinitePlace K) :
    Continuous (realGL K v) :=
  (continuous_map_GL _ (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
    (NumberField.IsTotallyReal.isReal v)).continuous).comp
    (continuous_map_GL _ (continuous_evalInfinite K v))

/-- If the entries of `h_w` and of `h_w⁻¹` are integral then `h_w ∈ GL₂(O_w)`. -/
lemma isIntegralAt_of_valued_le_one (w : FinPlace K) (h : GL (Fin 2) (AdeleRing (𝓞 K) K))
    (h1 : ∀ i j, Valued.v (evalFinite K w (h.1 i j)) ≤ 1)
    (h2 : ∀ i j, Valued.v (evalFinite K w (h⁻¹.1 i j)) ≤ 1) : IsIntegralAt K w h := by
  have hint : ∀ h : GL (Fin 2) (AdeleRing (𝓞 K) K),
      (∀ i j, Valued.v (evalFinite K w (h.1 i j)) ≤ 1) →
      (∀ i j, (evalFiniteGL K w h).1 i j ∈ LocInt w) ∧
        Valued.v ((GeneralLinearGroup.det (evalFiniteGL K w h) : (LocField w)ˣ) : LocField w)
          ≤ 1 := by
    intro h hh
    have h1 : ∀ i j, (evalFiniteGL K w h).1 i j ∈ LocInt w := fun i j ↦ hh i j
    refine ⟨h1, ?_⟩
    have h2 : ((GeneralLinearGroup.det (evalFiniteGL K w h) : (LocField w)ˣ) : LocField w) ∈
        LocInt w := by
      rw [GeneralLinearGroup.val_det_apply, det_fin_two]
      exact sub_mem (mul_mem (h1 0 0) (h1 1 1)) (mul_mem (h1 0 1) (h1 1 0))
    exact h2
  obtain ⟨e1, e2⟩ := hint h h1
  obtain ⟨-, e3⟩ := hint h⁻¹ h2
  refine ⟨e1, le_antisymm e2 ?_⟩
  have hmul : ((GeneralLinearGroup.det (evalFiniteGL K w h) : (LocField w)ˣ) : LocField w) *
      ((GeneralLinearGroup.det (evalFiniteGL K w h⁻¹) : (LocField w)ˣ) : LocField w) = 1 := by
    rw [← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one]
  have h4 := congrArg (Valued.v : LocField w → _) hmul
  rw [map_mul, map_one] at h4
  calc (1 : _) = _ := h4.symm
    _ ≤ _ := mul_le_of_le_one_right' e3

/-- The adeles that are integral at the finite places outside `S` form an open set. -/
lemma isOpen_integral_outside (S : Finset (FinPlace K)) :
    IsOpen {a : AdeleRing (𝓞 K) K | ∀ w, w ∉ S → Valued.v (evalFinite K w a) ≤ 1} := by
  have h : IsOpen {f : FiniteAdeleRing (𝓞 K) K |
      ∀ w : FinPlace K, w ∉ S → f.1 w ∈ (w.adicCompletionIntegers K : Set (w.adicCompletion K))} :=
    RestrictedProduct.isOpen_forall_imp_mem (fun w ↦ Valued.isOpen_integer _)
  exact h.preimage continuous_snd

/-- **A basic neighbourhood of `1` in `GL₂(𝔸_K)`**: `h_w ∈ U w` at the places of a finite set
`S`, and `h_w ∈ GL₂(O_w)` at all other finite places. -/
theorem integralGL_mem_nhds (S : Finset (FinPlace K))
    (U : ∀ w : FinPlace K, Set (GL (Fin 2) (LocField w))) (hU : ∀ w ∈ S, U w ∈ 𝓝 1) :
    {h : GL (Fin 2) (AdeleRing (𝓞 K) K) | (∀ w ∈ S, evalFiniteGL K w h ∈ U w) ∧
      ∀ w, w ∉ S → IsIntegralAt K w h} ∈ 𝓝 (1 : GL (Fin 2) (AdeleRing (𝓞 K) K)) := by
  have h1 : {h : GL (Fin 2) (AdeleRing (𝓞 K) K) | ∀ w ∈ S, evalFiniteGL K w h ∈ U w} ∈
      𝓝 (1 : GL (Fin 2) (AdeleRing (𝓞 K) K)) := by
    have : {h : GL (Fin 2) (AdeleRing (𝓞 K) K) | ∀ w ∈ S, evalFiniteGL K w h ∈ U w} =
        ⋂ w ∈ S, evalFiniteGL K w ⁻¹' U w := by
      ext h
      simp
    rw [this, biInter_finset_mem]
    intro w hw
    refine (continuous_evalFiniteGL K w).continuousAt.preimage_mem_nhds ?_
    rw [map_one]
    exact hU w hw
  have hval : ∀ i j, Continuous fun h : GL (Fin 2) (AdeleRing (𝓞 K) K) ↦ h.1 i j := fun i j ↦
    Continuous.matrix_elem Units.continuous_val i j
  have hinv : ∀ i j, Continuous fun h : GL (Fin 2) (AdeleRing (𝓞 K) K) ↦ h⁻¹.1 i j := fun i j ↦
    Continuous.matrix_elem (Units.continuous_val.comp continuous_inv) i j
  have hone : ∀ (i j : Fin 2) (w : FinPlace K),
      Valued.v (evalFinite K w ((1 : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 K) K)) i j)) ≤ 1 := by
    intro i j w
    by_cases hij : i = j
    · rw [hij, Matrix.one_apply_eq, map_one, map_one]
    · rw [Matrix.one_apply_ne hij, map_zero, map_zero]
      exact zero_le_one
  have h2 : ∀ i j, {h : GL (Fin 2) (AdeleRing (𝓞 K) K) |
      ∀ w, w ∉ S → Valued.v (evalFinite K w (h.1 i j)) ≤ 1} ∈
      𝓝 (1 : GL (Fin 2) (AdeleRing (𝓞 K) K)) := fun i j ↦
    ((isOpen_integral_outside K S).preimage (hval i j)).mem_nhds fun w _ ↦ hone i j w
  have h3 : ∀ i j, {h : GL (Fin 2) (AdeleRing (𝓞 K) K) |
      ∀ w, w ∉ S → Valued.v (evalFinite K w (h⁻¹.1 i j)) ≤ 1} ∈
      𝓝 (1 : GL (Fin 2) (AdeleRing (𝓞 K) K)) := fun i j ↦
    ((isOpen_integral_outside K S).preimage (hinv i j)).mem_nhds fun w _ ↦ by
      change Valued.v (evalFinite K w ((1 : GL (Fin 2) (AdeleRing (𝓞 K) K))⁻¹.1 i j)) ≤ 1
      rw [inv_one]
      exact hone i j w
  have h4 := (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ h2 i j)
  have h5 := (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ h3 i j)
  filter_upwards [h1, h4, h5] with h e1 e2 e3
  exact ⟨e1, fun w hw ↦ isIntegralAt_of_valued_le_one K w h (fun i j ↦ e2 i j w hw)
    fun i j ↦ e3 i j w hw⟩

end ERH.Colmez
