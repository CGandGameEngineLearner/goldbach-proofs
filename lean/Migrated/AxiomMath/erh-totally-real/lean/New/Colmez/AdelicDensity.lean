
import New.Colmez.AdeleSingle
import New.Colmez.GLDense
import New.Colmez.GLInclusion
import New.Colmez.WeakApproximation
import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# `GL n (K) · GL n (𝔸^{S ∪ ∞})` is dense in `GL n (𝔸)`

For a number field `K`, a finite set `S` of finite places and `𝔸 = NumberField.AdeleRing (𝓞 K) K`:

* `rationalGL K n`: the subgroup `GL n K` of `GL n 𝔸`;
* `evalInfiniteGL`, `evalFiniteGL`: the component of an element of `GL n 𝔸` at a place;
* `trivialAt K S n`: the elements of `GL n 𝔸` whose components at the infinite places and at the
  places of `S` are `1` (the group written `GL₂(A_f^S)` in the source);
* `dense_rationalGL_mul_trivialAt`: the products `γ g₀`, `γ ∈ GL n K`, `g₀ ∈ trivialAt K S n`, are
  dense in `GL n 𝔸`.

This is the sentence "`GL₂(F) GL₂(A_f^S)` is dense in `GL₂(A)`" in the proof of Lemma 6.1 of
X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.3. It is weak
approximation at `S ∪ ∞` (`denseRange_toPlaceRing`) together with the fact that the restricted
product topology of the adeles induces the product topology on finitely many factors
(`continuous_finiteSingle`).
-/

noncomputable section

namespace ERH.Colmez

open NumberField IsDedekindDomain Topology Matrix

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (n : Type*) [Fintype n] [DecidableEq n]

/-- The subgroup `GL n K` of `GL n 𝔸`. -/
def rationalGL : Subgroup (GL n (AdeleRing (𝓞 K) K)) :=
  (Matrix.GeneralLinearGroup.map (n := n) (algebraMap K (AdeleRing (𝓞 K) K))).range

variable {n}

/-- The component of an element of `GL n 𝔸` at an infinite place. -/
def evalInfiniteGL (w : InfinitePlace K) : GL n (AdeleRing (𝓞 K) K) →* GL n w.Completion :=
  Matrix.GeneralLinearGroup.map (evalInfinite K w)

/-- The component of an element of `GL n 𝔸` at a finite place. -/
def evalFiniteGL (v : HeightOneSpectrum (𝓞 K)) :
    GL n (AdeleRing (𝓞 K) K) →* GL n (v.adicCompletion K) :=
  Matrix.GeneralLinearGroup.map (evalFinite K v)

variable (n)

/-- The elements of `GL n 𝔸` with trivial components at the infinite places and at the places of
`S`: the group `GL n (𝔸_f^S)` inside `GL n 𝔸`. -/
def trivialAt : Set (GL n (AdeleRing (𝓞 K) K)) :=
  {g | (∀ w : InfinitePlace K, evalInfiniteGL K w g = 1) ∧ ∀ v ∈ S, evalFiniteGL K v g = 1}

variable {n}

/-- The projection of the adele ring to the completions at `S ∪ ∞`. -/
def toPlace : AdeleRing (𝓞 K) K →+* PlaceRing K S where
  toFun a := (a.1, fun v ↦ a.2 v)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The component of `PlaceRing K S` at an infinite place. -/
def placeInfinite (w : InfinitePlace K) : PlaceRing K S →+* w.Completion where
  toFun a := a.1 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The component of `PlaceRing K S` at a place of `S`. -/
def placeFinite (v : S) : PlaceRing K S →+* (v : HeightOneSpectrum (𝓞 K)).adicCompletion K where
  toFun a := a.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma continuous_placeInfinite (w : InfinitePlace K) : Continuous (placeInfinite K S w) :=
  (continuous_apply w).comp continuous_fst

lemma continuous_placeFinite (v : S) : Continuous (placeFinite K S v) :=
  (continuous_apply v).comp continuous_snd

/-- `GL n` of a continuous ring homomorphism is continuous. -/
lemma continuous_map_GL {A B : Type*} [CommRing A] [CommRing B] [TopologicalSpace A]
    [TopologicalSpace B] (f : A →+* B) (hf : Continuous f) :
    Continuous (Matrix.GeneralLinearGroup.map (n := n) f) := by
  have h : Continuous ((RingHom.mapMatrix f).toMonoidHom : Matrix n n A → Matrix n n B) :=
    continuous_id.matrix_map hf
  exact Units.continuous_map h

instance : IsOpenUnits (InfiniteAdeleRing K) :=
  inferInstanceAs (IsOpenUnits ((w : InfinitePlace K) → w.Completion))

/-- The component of a finite adele at a finite place, as a ring homomorphism. -/
def evalFiniteAdele (w : HeightOneSpectrum (𝓞 K)) :
    FiniteAdeleRing (𝓞 K) K →+* w.adicCompletion K where
  toFun a := a w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The finite adele with the given components at the places of `S` and `0` elsewhere. -/
def placeSingleAux (a : (v : S) → (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) :
    FiniteAdeleRing (𝓞 K) K :=
  ∑ v : S, finiteSingleAux K v.1 (a v)

lemma placeSingleAux_apply_of_mem
    (a : (v : S) → (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) (v : S) :
    placeSingleAux K S a v.1 = a v := by
  classical
  change evalFiniteAdele K v.1 (placeSingleAux K S a) = a v
  rw [placeSingleAux, map_sum, Finset.sum_eq_single v]
  · change Pi.single v.1 (a v) v.1 = a v
    simp
  · intro v' _ hv'
    have hne : v.1 ≠ v'.1 := fun h' ↦ hv' (Subtype.ext h'.symm)
    change Pi.single v'.1 (a v') v.1 = 0
    simp [Pi.single_eq_of_ne hne]
  · intro hv
    exact absurd (Finset.mem_univ v) hv

lemma placeSingleAux_apply_of_notMem
    (a : (v : S) → (v : HeightOneSpectrum (𝓞 K)).adicCompletion K)
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ∉ S) : placeSingleAux K S a w = 0 := by
  classical
  change evalFiniteAdele K w (placeSingleAux K S a) = 0
  rw [placeSingleAux, map_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hne : w ≠ v.1 := fun h' ↦ hw (h' ▸ v.2)
  change Pi.single v.1 (a v) w = 0
  simp [Pi.single_eq_of_ne hne]

lemma continuous_placeSingleAux : Continuous (placeSingleAux K S) :=
  continuous_finsetSum _ fun v _ ↦ (continuous_finiteSingleAux K v.1).comp (continuous_apply v)

/-- Extension by zero from the completions at `S ∪ ∞` to the adele ring. -/
def placeSingle : PlaceRing K S →ₙ+* AdeleRing (𝓞 K) K where
  toFun a := (a.1, placeSingleAux K S a.2)
  map_mul' a b := by
    refine Prod.ext rfl (FiniteAdeleRing.ext K fun w ↦ ?_)
    change placeSingleAux K S (a.2 * b.2) w = placeSingleAux K S a.2 w * placeSingleAux K S b.2 w
    by_cases hw : w ∈ S
    · rw [placeSingleAux_apply_of_mem K S _ ⟨w, hw⟩, placeSingleAux_apply_of_mem K S _ ⟨w, hw⟩,
        placeSingleAux_apply_of_mem K S _ ⟨w, hw⟩]
      rfl
    · simp only [placeSingleAux_apply_of_notMem K S _ hw, zero_mul]
  map_zero' := by
    refine Prod.ext rfl (FiniteAdeleRing.ext K fun w ↦ ?_)
    change placeSingleAux K S 0 w = 0
    by_cases hw : w ∈ S
    · rw [placeSingleAux_apply_of_mem K S _ ⟨w, hw⟩]
      rfl
    · rw [placeSingleAux_apply_of_notMem K S _ hw]
  map_add' a b := by
    refine Prod.ext rfl (FiniteAdeleRing.ext K fun w ↦ ?_)
    change placeSingleAux K S (a.2 + b.2) w = placeSingleAux K S a.2 w + placeSingleAux K S b.2 w
    by_cases hw : w ∈ S
    · rw [placeSingleAux_apply_of_mem K S _ ⟨w, hw⟩, placeSingleAux_apply_of_mem K S _ ⟨w, hw⟩,
        placeSingleAux_apply_of_mem K S _ ⟨w, hw⟩]
      rfl
    · simp only [placeSingleAux_apply_of_notMem K S _ hw, zero_add]

lemma continuous_placeSingle : Continuous (placeSingle K S) :=
  continuous_fst.prodMk ((continuous_placeSingleAux K S).comp continuous_snd)

/-- The inclusion of `GL n` of the completions at `S ∪ ∞` into `GL n 𝔸`: the given components at
`S ∪ ∞` and `1` elsewhere. -/
def placeIncl : GL n (PlaceRing K S) →* GL n (AdeleRing (𝓞 K) K) := inclGL (placeSingle K S)

lemma continuous_placeIncl : Continuous (placeIncl K S (n := n)) :=
  continuous_inclGL _ (continuous_placeSingle K S)

lemma evalInfiniteGL_placeIncl (w : InfinitePlace K) (h : GL n (PlaceRing K S)) :
    evalInfiniteGL K w (placeIncl K S h) = Matrix.GeneralLinearGroup.map (placeInfinite K S w) h :=
  map_inclGL_of_comp_eq (placeSingle K S) (evalInfinite K w) (placeInfinite K S w)
    (fun _ ↦ rfl) h

lemma evalFiniteGL_placeIncl (v : S) (h : GL n (PlaceRing K S)) :
    evalFiniteGL K v.1 (placeIncl K S h) = Matrix.GeneralLinearGroup.map (placeFinite K S v) h :=
  map_inclGL_of_comp_eq (placeSingle K S) (evalFinite K v.1) (placeFinite K S v)
    (fun a ↦ placeSingleAux_apply_of_mem K S a.2 v) h

lemma map_placeInfinite_map_toPlace (w : InfinitePlace K) (g : GL n (AdeleRing (𝓞 K) K)) :
    Matrix.GeneralLinearGroup.map (placeInfinite K S w)
      (Matrix.GeneralLinearGroup.map (toPlace K S) g) = evalInfiniteGL K w g := rfl

lemma map_placeFinite_map_toPlace (v : S) (g : GL n (AdeleRing (𝓞 K) K)) :
    Matrix.GeneralLinearGroup.map (placeFinite K S v)
      (Matrix.GeneralLinearGroup.map (toPlace K S) g) = evalFiniteGL K v.1 g := rfl

lemma map_toPlace_map_algebraMap (γ : GL n K) :
    Matrix.GeneralLinearGroup.map (toPlace K S)
      (Matrix.GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K)) γ) =
      Matrix.GeneralLinearGroup.map (toPlaceRing K S) γ := rfl

/-- **Density of `GL n K · GL n (𝔸_f^S)` in `GL n 𝔸`** (Yuan–Zhang, proof of Lemma 6.1). -/
theorem dense_rationalGL_mul_trivialAt :
    Dense {g : GL n (AdeleRing (𝓞 K) K) |
      ∃ γ ∈ rationalGL K n, ∃ g₀ ∈ trivialAt K S n, g = γ * g₀} := by
  refine dense_mul_of_forall_nhds_one _ _ fun g W hW ↦ ?_
  set h₀ : GL n (PlaceRing K S) := Matrix.GeneralLinearGroup.map (toPlace K S) g with hh₀
  -- a neighbourhood of `h₀` in `GL n` of the completions at `S ∪ ∞`
  have hV : (fun h : GL n (PlaceRing K S) ↦ placeIncl K S (h₀⁻¹ * h)) ⁻¹' W ∈ 𝓝 h₀ := by
    have hc : Continuous fun h : GL n (PlaceRing K S) ↦ placeIncl K S (h₀⁻¹ * h) :=
      (continuous_placeIncl K S).comp (continuous_const.mul continuous_id)
    refine hc.continuousAt.preimage_mem_nhds ?_
    rw [inv_mul_cancel, map_one]
    exact hW
  obtain ⟨γ, hγ⟩ := (denseRange_map_GL (n := n) (toPlaceRing K S)
    (denseRange_toPlaceRing K S)).mem_nhds hV
  set γ' : GL n (AdeleRing (𝓞 K) K) :=
    Matrix.GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K)) γ with hγ'
  refine ⟨γ', ⟨γ, rfl⟩, placeIncl K S (h₀⁻¹ * Matrix.GeneralLinearGroup.map (toPlaceRing K S) γ),
    hγ, ?_, ?_⟩
  · intro w
    have e1 : Matrix.GeneralLinearGroup.map (placeInfinite K S w) h₀ = evalInfiniteGL K w g := rfl
    have e2 : Matrix.GeneralLinearGroup.map (placeInfinite K S w)
        (Matrix.GeneralLinearGroup.map (toPlaceRing K S) γ) = evalInfiniteGL K w γ' := rfl
    rw [map_mul, map_mul, evalInfiniteGL_placeIncl, map_mul, map_inv, map_inv, e1, e2]
    group
  · intro v hv
    have e1 : Matrix.GeneralLinearGroup.map (placeFinite K S ⟨v, hv⟩) h₀ = evalFiniteGL K v g :=
      rfl
    have e2 : Matrix.GeneralLinearGroup.map (placeFinite K S ⟨v, hv⟩)
        (Matrix.GeneralLinearGroup.map (toPlaceRing K S) γ) = evalFiniteGL K v γ' := rfl
    rw [map_mul, map_mul, evalFiniteGL_placeIncl K S ⟨v, hv⟩, map_mul, map_inv, map_inv, e1, e2]
    group

end ERH.Colmez
