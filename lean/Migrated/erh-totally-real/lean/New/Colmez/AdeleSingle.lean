
import Mathlib.NumberTheory.NumberField.AdeleRing

/-!
# One place of the adele ring: evaluation and extension by zero

For a number field `K`, with `𝔸 = NumberField.AdeleRing (𝓞 K) K = K∞ × 𝔸ᶠ`:

* `evalFinite K v : 𝔸 →+* K_v`, `evalInfinite K v : 𝔸 →+* K_v`: the component at a finite place,
  at an infinite place;
* `finiteSingle K v : K_v →ₙ+* 𝔸`, `infiniteSingle K v : K_v →ₙ+* 𝔸`: extension by zero, a
  non-unital ring homomorphism; `continuous_finiteSingle`, `continuous_infiniteSingle` (the first is
  the statement that the restricted product topology induces on one factor its own topology, in
  the direction that is needed);
* the evaluations of the extensions by zero.

These are used for the weak-approximation step of Yuan–Zhang, Lemma 6.1 (`GL₂(F) GL₂(A_f^S)` is
dense in `GL₂(A)`).
-/

noncomputable section

namespace ERH.Colmez

open NumberField IsDedekindDomain Filter Topology
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- The component of an adele at a finite place. -/
def evalFinite (v : HeightOneSpectrum (𝓞 K)) : AdeleRing (𝓞 K) K →+* v.adicCompletion K where
  toFun a := a.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The component of an adele at an infinite place. -/
def evalInfinite (v : InfinitePlace K) : AdeleRing (𝓞 K) K →+* v.Completion where
  toFun a := a.1 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma evalFinite_apply (v : HeightOneSpectrum (𝓞 K)) (a : AdeleRing (𝓞 K) K) :
    evalFinite K v a = a.2 v := rfl

@[simp] lemma evalInfinite_apply (v : InfinitePlace K) (a : AdeleRing (𝓞 K) K) :
    evalInfinite K v a = a.1 v := rfl

/-- The finite adele with component `x` at `v` and `0` elsewhere. -/
def finiteSingleAux (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 K) ↦ w.adicCompletionIntegers K) v x

lemma finiteSingleAux_apply (v w : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    finiteSingleAux K v x w = Pi.single v x w := rfl

/-- Extension by zero from the completion at a finite place to the adele ring. -/
def finiteSingle (v : HeightOneSpectrum (𝓞 K)) : v.adicCompletion K →ₙ+* AdeleRing (𝓞 K) K where
  toFun x := ((0 : InfiniteAdeleRing K), finiteSingleAux K v x)
  map_mul' x y := by
    refine Prod.ext (by change (0 : InfiniteAdeleRing K) = 0 * 0; simp)
      (FiniteAdeleRing.ext K fun w ↦ ?_)
    change Pi.single v (x * y) w = Pi.single v x w * Pi.single v y w
    by_cases h : w = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  map_zero' := by
    refine Prod.ext rfl (FiniteAdeleRing.ext K fun w ↦ ?_)
    change Pi.single v (0 : v.adicCompletion K) w = 0
    simp
  map_add' x y := by
    refine Prod.ext (by change (0 : InfiniteAdeleRing K) = 0 + 0; simp)
      (FiniteAdeleRing.ext K fun w ↦ ?_)
    change Pi.single v (x + y) w = Pi.single v x w + Pi.single v y w
    by_cases h : w = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

/-- Extension by zero from the completion at an infinite place to the adele ring. -/
def infiniteSingle (v : InfinitePlace K) : v.Completion →ₙ+* AdeleRing (𝓞 K) K where
  toFun x := ((Pi.single v x : InfiniteAdeleRing K), (0 : FiniteAdeleRing (𝓞 K) K))
  map_mul' x y := by
    refine Prod.ext (funext fun w ↦ ?_)
      (by change (0 : FiniteAdeleRing (𝓞 K) K) = 0 * 0; simp)
    change Pi.single v (x * y) w = Pi.single v x w * Pi.single v y w
    by_cases h : w = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  map_zero' := by
    refine Prod.ext (funext fun w ↦ ?_) rfl
    change Pi.single v (0 : v.Completion) w = 0
    simp
  map_add' x y := by
    refine Prod.ext (funext fun w ↦ ?_)
      (by change (0 : FiniteAdeleRing (𝓞 K) K) = 0 + 0; simp)
    change Pi.single v (x + y) w = Pi.single v x w + Pi.single v y w
    by_cases h : w = v
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]

lemma evalFinite_finiteSingle (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    evalFinite K v (finiteSingle K v x) = x := by
  change Pi.single v x v = x
  simp

lemma evalFinite_finiteSingle_of_ne {v w : HeightOneSpectrum (𝓞 K)} (h : w ≠ v)
    (x : v.adicCompletion K) : evalFinite K w (finiteSingle K v x) = 0 := by
  change Pi.single v x w = 0
  simp [Pi.single_eq_of_ne h]

lemma evalInfinite_finiteSingle (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K)
    (x : v.adicCompletion K) : evalInfinite K w (finiteSingle K v x) = 0 := rfl

lemma evalInfinite_infiniteSingle (v : InfinitePlace K) (x : v.Completion) :
    evalInfinite K v (infiniteSingle K v x) = x := by
  change Pi.single v x v = x
  simp

lemma evalInfinite_infiniteSingle_of_ne {v w : InfinitePlace K} (h : w ≠ v) (x : v.Completion) :
    evalInfinite K w (infiniteSingle K v x) = 0 := by
  change Pi.single v x w = 0
  simp [Pi.single_eq_of_ne h]

lemma evalFinite_infiniteSingle (v : InfinitePlace K) (w : HeightOneSpectrum (𝓞 K))
    (x : v.Completion) : evalFinite K w (infiniteSingle K v x) = 0 := rfl

lemma evalFinite_algebraMap (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    evalFinite K v (algebraMap K (AdeleRing (𝓞 K) K) x) = (x : v.adicCompletion K) := rfl

lemma evalInfinite_algebraMap (v : InfinitePlace K) (x : K) :
    evalInfinite K v (algebraMap K (AdeleRing (𝓞 K) K) x) = (x : v.Completion) :=
  AdeleRing.algebraMap_fst_apply (𝓞 K) K x v

/-- Extension by zero at a finite place is continuous for the restricted product topology. -/
lemma continuous_finiteSingleAux (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (finiteSingleAux K v) := by
  set T : Set (HeightOneSpectrum (𝓞 K)) := {v}ᶜ with hT
  have hT_le : (cofinite : Filter (HeightOneSpectrum (𝓞 K))) ≤ 𝓟 T := by
    rw [le_principal_iff, hT]
    simp
  let f : v.adicCompletion K →
      RestrictedProduct (fun w : HeightOneSpectrum (𝓞 K) ↦ w.adicCompletion K)
        (fun w ↦ (w.adicCompletionIntegers K : Set (w.adicCompletion K))) (𝓟 T) :=
    fun x ↦ ⟨Pi.single v x, by
      rw [eventually_principal]
      intro w hw
      have hwv : w ≠ v := by simpa [hT] using hw
      rw [Pi.single_eq_of_ne hwv]
      exact zero_mem _⟩
  have hf : Continuous f := by
    rw [RestrictedProduct.continuous_rng_of_principal]
    exact continuous_single v
  exact (RestrictedProduct.continuous_inclusion hT_le).comp hf

lemma continuous_finiteSingle (v : HeightOneSpectrum (𝓞 K)) : Continuous (finiteSingle K v) :=
  continuous_const.prodMk (continuous_finiteSingleAux K v)

lemma continuous_infiniteSingle (v : InfinitePlace K) : Continuous (infiniteSingle K v) :=
  (continuous_single v).prodMk continuous_const

end ERH.Colmez
