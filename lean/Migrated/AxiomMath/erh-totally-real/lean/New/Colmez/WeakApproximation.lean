
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Weak approximation at the infinite places and finitely many finite places

For a number field `K` and a finite set `S` of finite places, `K` is dense in
`PlaceRing K S = K∞ × ∏_{v ∈ S} K_v` (`denseRange_toPlaceRing`). The proof applies the
Artin–Whaples approximation theorem of Mathlib (`AbsoluteValue.denseRange_algebraMap_pi`) to the
absolute values of the infinite places and the `v`-adic absolute values for `v ∈ S`, which are
nontrivial and pairwise inequivalent, and passes to the completions.

This is the approximation used in the proof of Yuan–Zhang, *On the averaged Colmez conjecture*,
Lemma 6.1 ("`GL₂(F) GL₂(A_f^S)` is dense in `GL₂(A)`").
-/

noncomputable section

namespace ERH.Colmez

open NumberField IsDedekindDomain Topology

variable (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The product of the completions of `K` at the infinite places and at the finite places of
`S`. -/
abbrev PlaceRing : Type _ :=
  InfiniteAdeleRing K × ((v : S) → (v : HeightOneSpectrum (𝓞 K)).adicCompletion K)

/-- The diagonal embedding of `K` in `PlaceRing K S`. -/
def toPlaceRing : K →+* PlaceRing K S where
  toFun x := (algebraMap K (InfiniteAdeleRing K) x,
    fun v ↦ algebraMap K ((v : HeightOneSpectrum (𝓞 K)).adicCompletion K) x)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The absolute values of the places in `∞ ∪ S`. -/
def placeAbv : InfinitePlace K ⊕ S → AbsoluteValue K ℝ :=
  Sum.elim (fun w ↦ w.1) (fun v ↦ NumberField.HeightOneSpectrum.adicAbv K v.1)

/-- The rational integer `N v` lies in `v` and is not zero. -/
lemma adicAbv_absNorm_lt_one (v : HeightOneSpectrum (𝓞 K)) :
    NumberField.HeightOneSpectrum.adicAbv K v ((Ideal.absNorm v.asIdeal : ℕ) : K) < 1 := by
  have h : NumberField.HeightOneSpectrum.adicAbv K v
      (algebraMap (𝓞 K) K ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K)) < 1 :=
    (v.adicAbv_coe_lt_one_iff (K := K)
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
      ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K)).2 (Ideal.absNorm_mem v.asIdeal)
  simpa using h

lemma placeAbv_isNontrivial (i : InfinitePlace K ⊕ S) : (placeAbv K S i).IsNontrivial := by
  rcases i with w | v
  · exact w.isNontrivial
  · refine ⟨((Ideal.absNorm v.1.asIdeal : ℕ) : K), ?_, (adicAbv_absNorm_lt_one K v.1).ne⟩
    have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v.1
    exact_mod_cast (by omega : Ideal.absNorm v.1.asIdeal ≠ 0)

lemma placeAbv_not_isEquiv : Pairwise fun i j ↦ ¬(placeAbv K S i).IsEquiv (placeAbv K S j) := by
  -- an infinite place and a finite place are not equivalent
  have key (w : InfinitePlace K) (v : S) :
      ¬(NumberField.HeightOneSpectrum.adicAbv K v.1).IsEquiv w.1 := by
    intro h
    have h1 := h.lt_one_iff.1 (adicAbv_absNorm_lt_one K v.1)
    have h2 : w.1 ((Ideal.absNorm v.1.asIdeal : ℕ) : K) = (Ideal.absNorm v.1.asIdeal : ℕ) :=
      w.map_natCast _
    rw [h2] at h1
    have h3 := NumberField.HeightOneSpectrum.one_lt_absNorm v.1
    have h4 : (1 : ℝ) < (Ideal.absNorm v.1.asIdeal : ℕ) := by exact_mod_cast h3
    linarith
  rintro (w | v) (w' | v') hne
  · exact fun h ↦ hne (congrArg Sum.inl ((InfinitePlace.eq_iff_isEquiv (K := K)).2 h))
  · exact fun h ↦ key w v' h.symm
  · exact fun h ↦ key w' v h
  · intro h
    -- two distinct maximal ideals: an element of the first outside the second
    have hvv' : v.1 ≠ v'.1 := fun h' ↦ hne (congrArg Sum.inr (Subtype.ext h'))
    have hnle : ¬ v.1.asIdeal ≤ v'.1.asIdeal := fun hle ↦
      hvv' (HeightOneSpectrum.ext (v.1.isMaximal.eq_of_le v'.1.isPrime.ne_top hle))
    obtain ⟨x, hxv, hxv'⟩ := Set.not_subset.1 hnle
    have h1 : NumberField.HeightOneSpectrum.adicAbv K v.1 (algebraMap (𝓞 K) K x) < 1 :=
      (v.1.adicAbv_coe_lt_one_iff (K := K)
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.1) x).2 hxv
    have h2 := h.lt_one_iff.1 h1
    exact hxv' ((v'.1.adicAbv_coe_lt_one_iff (K := K)
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v'.1) x).1 h2)

/-- The map from `K` with the `v`-adic absolute value to the completion at `v`. -/
def adicCoe (v : HeightOneSpectrum (𝓞 K)) :
    WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) →+* v.adicCompletion K :=
  (algebraMap K (v.adicCompletion K)).comp (WithAbs.equiv _).toRingHom

lemma isometry_adicCoe (v : HeightOneSpectrum (𝓞 K)) : Isometry (adicCoe K v) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    change ‖FinitePlace.embedding v x.ofAbs‖ = _
    rw [FinitePlace.norm_embedding]
    rfl

lemma denseRange_adicCoe (v : HeightOneSpectrum (𝓞 K)) : DenseRange (adicCoe K v) := by
  have h : Set.range (adicCoe K v) = Set.range (algebraMap K (v.adicCompletion K)) := by
    change Set.range ((algebraMap K (v.adicCompletion K)) ∘
      (WithAbs.equiv (NumberField.HeightOneSpectrum.adicAbv K v))) = _
    exact (WithAbs.equiv (NumberField.HeightOneSpectrum.adicAbv K v)).surjective.range_comp _
  rw [DenseRange, h]
  exact HeightOneSpectrum.denseRange_algebraMap K v

/-- **Weak approximation**: `K` is dense in `K∞ × ∏_{v ∈ S} K_v`. -/
theorem denseRange_toPlaceRing : DenseRange (toPlaceRing K S) := by
  have h0 := AbsoluteValue.denseRange_algebraMap_pi (placeAbv_isNontrivial K S)
    (placeAbv_not_isEquiv K S)
  -- the map from the product of the copies of `K` to the product of the completions
  let Φ₁ : ((w : InfinitePlace K) → WithAbs w.1) → InfiniteAdeleRing K :=
    Pi.map fun w x ↦ (x : w.Completion)
  let Φ₂ : ((v : S) → WithAbs (NumberField.HeightOneSpectrum.adicAbv K v.1)) →
      ((v : S) → (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) :=
    Pi.map fun v ↦ adicCoe K v.1
  have hΦ₁ : DenseRange Φ₁ := DenseRange.piMap fun w ↦ AbsoluteValue.Completion.denseRange_coe w.1
  have hΦ₂ : DenseRange Φ₂ := DenseRange.piMap fun v ↦ denseRange_adicCoe K v.1
  have hΦ₁c : Continuous Φ₁ :=
    continuous_pi fun w ↦ (AbsoluteValue.Completion.continuous_coe w.1).comp (continuous_apply w)
  have hΦ₂c : Continuous Φ₂ :=
    continuous_pi fun v ↦ (isometry_adicCoe K v.1).continuous.comp (continuous_apply v)
  let ρ := Homeomorph.sumPiEquivProdPi (InfinitePlace K) S fun i ↦ WithAbs (placeAbv K S i)
  have hcomp : DenseRange ((Prod.map Φ₁ Φ₂) ∘ ρ ∘ algebraMap K _) :=
    (hΦ₁.prodMap hΦ₂).comp (ρ.surjective.denseRange.comp h0 ρ.continuous)
      (hΦ₁c.prodMap hΦ₂c)
  have heq : (Prod.map Φ₁ Φ₂) ∘ ρ ∘ algebraMap K _ = toPlaceRing K S := by
    funext x
    refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
    · exact (InfiniteAdeleRing.algebraMap_apply K x w).symm
    · rfl
  rwa [heq] at hcomp

end ERH.Colmez
