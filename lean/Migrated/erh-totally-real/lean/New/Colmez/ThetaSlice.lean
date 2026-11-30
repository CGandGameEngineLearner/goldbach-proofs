import New.Colmez.AdelicThetaWeyl
import New.Colmez.LocalWeilWeyl

/-!
# The theta series and the Weyl element on families of slices

For a rational point `(x, u)`, `u ∈ K^×` fixed, the value of a pure tensor `⊗ φ_v` of
`S(V(𝔸) × 𝔸^×)` and of `r(w) (⊗ φ_v)` (`w` the rational Weyl element) depends only on the
*slices* `ψ_v = φ_v(·, u)`, which are vectors of the Schwartz–Bruhat space of `K_w^n` (finite
places) and of the span of Gaussians (real places):

* `AdelicWeilDatum.pt_ratPoint`: `(⊗ φ_v)(x, u) = ∏_v ψ_v(x)` (`tval`);
* `AdelicWeilDatum.weilRep_ratW_ptVec_ratPoint`: `(r(w) ⊗ φ_v)(x, u) = ∏_v (r_{u,v}(w) ψ_v)(x)`,
  where `r_{u,v}` is the Weil representation of `SL₂(K_v)` for the form `u q` (`sliceW`).

`AdelicWeilDatum.PoissonAt u c ψ` is the statement, for a family of slices: both sums over
`x ∈ K^n` converge absolutely and `∑_x ∏_v (r_{u,v}(w) ψ_v)(x) = c ∑_x ∏_v ψ_v(x)`.
It is additive in each slot (`poissonAt_update_add`, `poissonAt_update_smul`), hence it holds for
all families as soon as it holds for families of generators
(`poissonAt_of_generators`, by `multi_span_induction`), and then
`thetaVal u (r(w) Φ) = c · thetaVal u Φ` for all `Φ` together with the absolute convergence of
the theta series (`thetaVal_ratW_of_slices`).

This is the multilinear part of the proof of the invariance of the theta series of
Yuan–Zhang §6.1 under the rational Weyl element (Poisson summation).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function

section Multi

/-- **Induction on the slots of a family**: a property of families `ψ` of vectors that is
additive and homogeneous in each slot, and holds for all families of generators, holds for the
families whose entries are in the spans of the generators at finitely many slots and are
generators at the others. -/
theorem multi_span_induction {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ v, AddCommMonoid (M v)]
    [∀ v, Module ℂ (M v)] (P : (∀ v, M v) → Prop)
    (hzero : ∀ ψ v, P (update ψ v 0))
    (hadd : ∀ ψ v f g, P (update ψ v f) → P (update ψ v g) → P (update ψ v (f + g)))
    (hsmul : ∀ ψ v (t : ℂ) f, P (update ψ v f) → P (update ψ v (t • f)))
    (G : ∀ v, Set (M v)) (hbase : ∀ ψ, (∀ v, ψ v ∈ G v) → P ψ) (S : Finset ι) :
    ∀ ψ, (∀ v, v ∉ S → ψ v ∈ G v) → (∀ v ∈ S, ψ v ∈ Submodule.span ℂ (G v)) → P ψ := by
  induction S using Finset.induction_on with
  | empty => exact fun ψ h _ ↦ hbase ψ fun v ↦ h v (Finset.notMem_empty v)
  | insert v S hv ih =>
    intro ψ hG hspan
    let N : Submodule ℂ (M v) :=
      { carrier := {f | P (update ψ v f)}
        add_mem' := fun {f g} hf hg ↦ hadd ψ v f g hf hg
        zero_mem' := hzero ψ v
        smul_mem' := fun t f hf ↦ hsmul ψ v t f hf }
    have hle : Submodule.span ℂ (G v) ≤ N := by
      refine Submodule.span_le.2 fun f hf ↦ ih (update ψ v f) (fun v' hv' ↦ ?_) fun v' hv' ↦ ?_
      · by_cases h : v' = v
        · subst h
          rw [update_self]
          exact hf
        · rw [update_of_ne h]
          exact hG v' (by simp [h, hv'])
      · have h : v' ≠ v := fun h ↦ hv (h ▸ hv')
        rw [update_of_ne h]
        exact hspan v' (Finset.mem_insert_of_mem hv')
    have h := hle (hspan v (Finset.mem_insert_self v S))
    change P (update ψ v (ψ v)) at h
    rwa [update_eq_self] at h

end Multi

section PureTensor

variable {ι : Type*}

/-- Two pure tensors whose factors have the same values at two points have the same value. -/
lemma pureTensor_eq_of_apply_eq {X X' : ι → Type*} {φ : ∀ v, X v → ℂ} {φ' : ∀ v, X' v → ℂ}
    {x : ∀ v, X v} {x' : ∀ v, X' v} (h : ∀ v, φ v (x v) = φ' v (x' v)) :
    pureTensor φ x = pureTensor φ' x' := by
  unfold pureTensor
  rw [show (fun v ↦ φ v (x v)) = fun v ↦ φ' v (x' v) from funext h]

/-- If the factors of two pure tensors, at the points `x'` and `x`, differ by scalars `c v`,
almost all equal to `1`, the values differ by the product of the scalars. -/
lemma pureTensor_eq_mul_of_mul {X X' : ι → Type*} {φ : ∀ v, X v → ℂ} {φ' : ∀ v, X' v → ℂ}
    {x : ∀ v, X v} {x' : ∀ v, X' v} (c : ι → ℂ)
    (h : ∀ v, φ' v (x' v) = c v * φ v (x v)) (hc : (mulSupport c).Finite) :
    pureTensor φ' x' = (∏ᶠ v, c v) * pureTensor φ x := by
  unfold pureTensor
  have hfun : (fun v ↦ φ' v (x' v)) = fun v ↦ c v * φ v (x v) := funext h
  by_cases hf : (mulSupport fun v ↦ φ v (x v)).Finite
  · have hf' : (mulSupport fun v ↦ φ' v (x' v)).Finite := by
      rw [hfun]
      exact (hc.union hf).subset (mulSupport_mul c fun v ↦ φ v (x v))
    simp only [hf, hf', ↓reduceIte]
    rw [hfun, finprod_mul_distrib hc hf]
  · have hf' : ¬ (mulSupport fun v ↦ φ' v (x' v)).Finite := fun hf' ↦ hf <| by
      refine (hc.union hf').subset fun v hv ↦ ?_
      by_cases hcv : c v = 1
      · right
        rw [mem_mulSupport, h v, hcv, one_mul]
        exact hv
      · left
        exact hcv
    simp only [hf, hf', ↓reduceIte, mul_zero]

/-- A pure tensor vanishes at a point where one factor vanishes. -/
lemma pureTensor_eq_zero {X : ι → Type*} {φ : ∀ v, X v → ℂ} {x : ∀ v, X v} (w : ι)
    (h : φ w (x w) = 0) : pureTensor φ x = 0 := by
  rw [pureTensor_eq_mul_rest φ w, h, zero_mul]

end PureTensor

section Rational

variable (K : Type) [Field K] [NumberField K]

lemma evalFiniteGL_ratW (w : FinPlace K) :
    evalFiniteGL K w (ratW K) = SpecialLinearGroup.toGL sl2W := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  have key : ∀ y : K, evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) y) =
      algebraMap K (LocField w) y := fun _ ↦ rfl
  change evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K)
    ((sl2W : SpecialLinearGroup (Fin 2) K).1 i j)) =
      (sl2W : SpecialLinearGroup (Fin 2) (LocField w)).1 i j
  rw [key, sl2W_val, sl2W_val]
  fin_cases i <;> fin_cases j <;> simp

lemma realGL_ratW [NumberField.IsTotallyReal K] (v : InfinitePlace K) :
    realGL K v (ratW K) = SpecialLinearGroup.toGL sl2W := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal v)
      (evalInfinite K v (algebraMap K (AdeleRing (𝓞 K) K)
        ((sl2W : SpecialLinearGroup (Fin 2) K).1 i j))) =
    (sl2W : SpecialLinearGroup (Fin 2) ℝ).1 i j
  rw [extensionEmbedding_evalInfinite_algebraMap, sl2W_val, sl2W_val]
  fin_cases i <;> fin_cases j <;> simp

end Rational

variable (K : Type) [Field K] [NumberField K] (n : Type) [Fintype n]

/-- The variable space of the slices at a place: `K_v^n`. -/
def sliceVar : Place K → Type
  | .inl w => n → LocField w
  | .inr _ => n → ℝ

variable {K n}

/-- The rational vector `x ∈ K^n` in `∏_v K_v^n`. -/
def ratVec [NumberField.IsTotallyReal K] (x : n → K) : ∀ v : Place K, sliceVar K n v
  | .inl w => fun i ↦ algebraMap K (LocField w) (x i)
  | .inr v => fun i ↦ realEmb K v (x i)

namespace AdelicWeilDatum

variable (𝒟 : AdelicWeilDatum K n)

/-- The space of the slices at a place: the Schwartz–Bruhat space of `K_w^n` at a finite place,
the span of the Gaussians at a real place. -/
def sliceSp : ∀ v : Place K, Submodule ℂ (sliceVar K n v → ℂ)
  | .inl w => schwartzSpace K w n
  | .inr v => (𝒟.real v).gaussSpace

variable [NumberField.IsTotallyReal K]

/-- The Weyl element of the Weil representation of the form `u q` at a place, on the slices. -/
def sliceW (u : Kˣ) : ∀ v : Place K, Module.End ℂ (𝒟.sliceSp v)
  | .inl w => ((𝒟.fin w).scale (locUnit w u)).weilRep sl2W
  | .inr v => (𝒟.real v).realScaleRep (realUnit K v u) sl2W

/-- The slices at `u` of a family of local vectors. -/
def sliceOf (u : Kˣ) (φ : ∀ v, 𝒟.space v) : ∀ v, 𝒟.sliceSp v
  | .inl w => simSlice (φ (.inl w)) (locUnit w u)
  | .inr v => (𝒟.real v).slice (φ (.inr v)) (realUnit K v u)

/-- The value `∏_v ψ_v(x)` of a family of slices at a rational vector. -/
def tval (ψ : ∀ v, 𝒟.sliceSp v) (x : n → K) : ℂ :=
  pureTensor (fun v ↦ (ψ v : sliceVar K n v → ℂ)) (ratVec x)

/-- The value of a pure tensor at a rational point is the product of the values of the slices. -/
theorem pt_ratPoint (φ : ∀ v, 𝒟.space v) (x : n → K) (u : Kˣ) :
    pt 𝒟.space φ (ratPoint x u) = 𝒟.tval (𝒟.sliceOf u φ) x := by
  refine pureTensor_eq_of_apply_eq fun v ↦ ?_
  rcases v with w | v <;> rfl

omit [NumberField.IsTotallyReal K] in
lemma finRep_ratW_apply {w : FinPlace K} (D : WeilDatum K w n) (x : n → K) (u : Kˣ)
    (φ : simSpace K w n) :
    (D.simRepGL (evalFiniteGL K w (ratW K)) φ : (n → LocField w) × (LocField w)ˣ → ℂ)
        (fun i ↦ algebraMap K (LocField w) (x i), locUnit w u) =
      ((D.scale (locUnit w u)).weilRep sl2W (simSlice φ (locUnit w u)) : (n → LocField w) → ℂ)
        fun i ↦ algebraMap K (LocField w) (x i) := by
  rw [evalFiniteGL_ratW, WeilDatum.simRepGL_toGL]
  rfl

lemma realRep_ratW_apply (v : InfinitePlace K) (D : RealWeilDatum n) (x : n → K) (u : Kˣ)
    (φ : D.simSpace) :
    (D.simRepGL (realGL K v (ratW K)) φ : (n → ℝ) × ℝˣ → ℂ)
        (fun i ↦ realEmb K v (x i), realUnit K v u) =
      (D.realScaleRep (realUnit K v u) sl2W (D.slice φ (realUnit K v u)) : (n → ℝ) → ℂ)
        fun i ↦ realEmb K v (x i) := by
  rw [realGL_ratW, RealWeilDatum.simRepGL_toGL]
  rfl

/-- At every place the local operator of the Weyl element at a rational point is the Weyl
element of the form `u q` applied to the slice. -/
theorem locRep_ratW_apply (x : n → K) (u : Kˣ) (v : Place K) (φ : ∀ v, 𝒟.space v) :
    (𝒟.locRep v (placeProj K v (ratW K)) (φ v) : placeVar K n v → ℂ) (ratPoint x u v) =
      (𝒟.sliceW u v (𝒟.sliceOf u φ v) : sliceVar K n v → ℂ) (ratVec x v) := by
  rcases v with w | v
  · exact finRep_ratW_apply (𝒟.fin w) x u (φ (.inl w))
  · exact realRep_ratW_apply v (𝒟.real v) x u (φ (.inr v))

/-- The value of `r(w) (⊗ φ_v)` at a rational point is the product of the values of the Weyl
transforms of the slices. -/
theorem weilRep_ratW_ptVec_ratPoint {φ : ∀ v, 𝒟.space v}
    (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v) (x : n → K) (u : Kˣ) :
    (𝒟.weilRep (ratW K) (ptVec hφ) : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      𝒟.tval (fun v ↦ 𝒟.sliceW u v (𝒟.sliceOf u φ v)) x := by
  rw [𝒟.weilRep_ptVec (ratW K) hφ]
  exact pureTensor_eq_of_apply_eq fun v ↦ 𝒟.locRep_ratW_apply x u v φ

/-- **The Poisson summation property of a family of slices**, with the constant `c`: both sums
over the rational vectors converge absolutely and
`∑_x ∏_v (r_{u,v}(w) ψ_v)(x) = c ∑_x ∏_v ψ_v(x)`. -/
def PoissonAt (u : Kˣ) (c : ℂ) (ψ : ∀ v, 𝒟.sliceSp v) : Prop :=
  Summable (𝒟.tval ψ) ∧ Summable (𝒟.tval fun v ↦ 𝒟.sliceW u v (ψ v)) ∧
    ∑' x, 𝒟.tval (fun v ↦ 𝒟.sliceW u v (ψ v)) x = c * ∑' x, 𝒟.tval ψ x

section Update

variable [DecidableEq (Place K)]

lemma tval_update (ψ : ∀ v, 𝒟.sliceSp v) (v : Place K)
    (f : 𝒟.sliceSp v) (x : n → K) :
    𝒟.tval (update ψ v f) x = (f : sliceVar K n v → ℂ) (ratVec x v) *
      rest (fun v ↦ (ψ v : sliceVar K n v → ℂ)) v (ratVec x) := by
  unfold tval
  have h : (fun v' ↦ (update ψ v f v' : sliceVar K n v' → ℂ)) =
      update (fun v' ↦ (ψ v' : sliceVar K n v' → ℂ)) v f := by
    funext v'
    exact apply_update (fun v (a : 𝒟.sliceSp v) ↦ (a : sliceVar K n v → ℂ)) ψ v f v'
  rw [h]
  obtain rfl : ‹DecidableEq (Place K)› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  exact pureTensor_update_left _ _ _ _

lemma tval_sliceW_update (u : Kˣ) (ψ : ∀ v, 𝒟.sliceSp v) (v : Place K) (f : 𝒟.sliceSp v)
    (x : n → K) :
    𝒟.tval (fun v' ↦ 𝒟.sliceW u v' (update ψ v f v')) x =
      (𝒟.sliceW u v f : sliceVar K n v → ℂ) (ratVec x v) *
        rest (fun v ↦ (𝒟.sliceW u v (ψ v) : sliceVar K n v → ℂ)) v (ratVec x) := by
  have h : (fun v' ↦ 𝒟.sliceW u v' (update ψ v f v')) =
      update (fun v' ↦ 𝒟.sliceW u v' (ψ v')) v (𝒟.sliceW u v f) := by
    funext v'
    exact apply_update (fun v (a : 𝒟.sliceSp v) ↦ 𝒟.sliceW u v a) ψ v f v'
  rw [h, tval_update]

/-- The Poisson property in one slot, the others fixed. -/
lemma poissonAt_update_iff (u : Kˣ) (c : ℂ) (ψ : ∀ v, 𝒟.sliceSp v) (v : Place K)
    (f : 𝒟.sliceSp v) :
    𝒟.PoissonAt u c (update ψ v f) ↔
      Summable (fun x : n → K ↦ (f : sliceVar K n v → ℂ) (ratVec x v) *
        rest (fun v ↦ (ψ v : sliceVar K n v → ℂ)) v (ratVec x)) ∧
      Summable (fun x : n → K ↦ (𝒟.sliceW u v f : sliceVar K n v → ℂ) (ratVec x v) *
        rest (fun v ↦ (𝒟.sliceW u v (ψ v) : sliceVar K n v → ℂ)) v (ratVec x)) ∧
      ∑' x : n → K, (𝒟.sliceW u v f : sliceVar K n v → ℂ) (ratVec x v) *
          rest (fun v ↦ (𝒟.sliceW u v (ψ v) : sliceVar K n v → ℂ)) v (ratVec x) =
        c * ∑' x : n → K, (f : sliceVar K n v → ℂ) (ratVec x v) *
          rest (fun v ↦ (ψ v : sliceVar K n v → ℂ)) v (ratVec x) := by
  unfold PoissonAt
  rw [show 𝒟.tval (update ψ v f) = _ from funext (𝒟.tval_update ψ v f),
    show 𝒟.tval (fun v' ↦ 𝒟.sliceW u v' (update ψ v f v')) = _ from
      funext (𝒟.tval_sliceW_update u ψ v f)]

lemma poissonAt_update_zero (u : Kˣ) (c : ℂ) (ψ : ∀ v, 𝒟.sliceSp v) (v : Place K) :
    𝒟.PoissonAt u c (update ψ v 0) := by
  rw [poissonAt_update_iff]
  simp only [map_zero, Submodule.coe_zero, Pi.zero_apply, zero_mul, tsum_zero, mul_zero]
  exact ⟨summable_zero, summable_zero, trivial⟩

lemma poissonAt_update_add (u : Kˣ) (c : ℂ) (ψ : ∀ v, 𝒟.sliceSp v) (v : Place K)
    (f g : 𝒟.sliceSp v) (hf : 𝒟.PoissonAt u c (update ψ v f))
    (hg : 𝒟.PoissonAt u c (update ψ v g)) : 𝒟.PoissonAt u c (update ψ v (f + g)) := by
  rw [poissonAt_update_iff] at hf hg ⊢
  simp only [map_add, Submodule.coe_add, Pi.add_apply, add_mul]
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  rw [hf.2.1.tsum_add hg.2.1, hf.1.tsum_add hg.1, hf.2.2, hg.2.2, mul_add]

lemma poissonAt_update_smul (u : Kˣ) (c : ℂ) (ψ : ∀ v, 𝒟.sliceSp v) (v : Place K) (t : ℂ)
    (f : 𝒟.sliceSp v) (hf : 𝒟.PoissonAt u c (update ψ v f)) :
    𝒟.PoissonAt u c (update ψ v (t • f)) := by
  rw [poissonAt_update_iff] at hf ⊢
  simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨hf.1.mul_left t, hf.2.1.mul_left t, ?_⟩
  rw [tsum_mul_left, tsum_mul_left, hf.2.2]
  ring

end Update

/-- **Reduction to generators**: the Poisson property holds for a family of slices whose entries
are generators outside a finite set of places and in the span of the generators there, as soon as
it holds for all families of generators. -/
theorem poissonAt_of_generators (u : Kˣ) (c : ℂ) (G : ∀ v, Set (𝒟.sliceSp v))
    (hbase : ∀ ψ : ∀ v, 𝒟.sliceSp v, (∀ v, ψ v ∈ G v) → 𝒟.PoissonAt u c ψ)
    (S : Finset (Place K)) (ψ : ∀ v, 𝒟.sliceSp v) (h1 : ∀ v, v ∉ S → ψ v ∈ G v)
    (h2 : ∀ v ∈ S, ψ v ∈ Submodule.span ℂ (G v)) : 𝒟.PoissonAt u c ψ := by
  classical
  exact multi_span_induction (𝒟.PoissonAt u c) (𝒟.poissonAt_update_zero u c)
    (𝒟.poissonAt_update_add u c) (𝒟.poissonAt_update_smul u c) G hbase S ψ h1 h2

/-- For `Ψ ∈ S(V(𝔸) × 𝔸^×)`: the theta series of `Ψ` and of `r(w) Ψ` converge absolutely and
`thetaVal u (r(w) Ψ) = c · thetaVal u Ψ`. -/
def PoissonFn (u : Kˣ) (c : ℂ) (Φ : 𝒟.schwartz) : Prop :=
  Summable (fun x : n → K ↦ (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)) ∧
    Summable (fun x : n → K ↦
      (𝒟.weilRep (ratW K) Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)) ∧
    ∑' x : n → K, (𝒟.weilRep (ratW K) Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      c * ∑' x : n → K, (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u)

lemma poissonFn_zero (u : Kˣ) (c : ℂ) : 𝒟.PoissonFn u c 0 := by
  have e1 : ∀ x : n → K, ((0 : 𝒟.schwartz) : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = 0 := fun _ ↦ rfl
  have e2 : ∀ x : n → K, (𝒟.weilRep (ratW K) (0 : 𝒟.schwartz) :
      (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) = 0 := fun x ↦ by
    rw [map_zero]
    rfl
  refine ⟨summable_zero.congr fun x ↦ (e1 x).symm, summable_zero.congr fun x ↦ (e2 x).symm, ?_⟩
  rw [tsum_congr e1, tsum_congr e2, tsum_zero, mul_zero]

lemma poissonFn_add (u : Kˣ) (c : ℂ) {Φ Φ' : 𝒟.schwartz} (h1 : 𝒟.PoissonFn u c Φ)
    (h2 : 𝒟.PoissonFn u c Φ') : 𝒟.PoissonFn u c (Φ + Φ') := by
  have e1 : ∀ x : n → K, ((Φ + Φ' : 𝒟.schwartz) : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) +
        (Φ' : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) := fun _ ↦ rfl
  have e2 : ∀ x : n → K, (𝒟.weilRep (ratW K) (Φ + Φ') :
      (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      (𝒟.weilRep (ratW K) Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) +
        (𝒟.weilRep (ratW K) Φ' : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) :=
    fun x ↦ by
      rw [map_add]
      rfl
  refine ⟨(h1.1.add h2.1).congr fun x ↦ (e1 x).symm,
    (h1.2.1.add h2.2.1).congr fun x ↦ (e2 x).symm, ?_⟩
  rw [tsum_congr e1, tsum_congr e2, h1.2.1.tsum_add h2.2.1, h1.1.tsum_add h2.1, h1.2.2, h2.2.2,
    mul_add]

lemma poissonFn_smul (u : Kˣ) (c t : ℂ) {Φ : 𝒟.schwartz} (h1 : 𝒟.PoissonFn u c Φ) :
    𝒟.PoissonFn u c (t • Φ) := by
  have e1 : ∀ x : n → K, ((t • Φ : 𝒟.schwartz) : (∀ v : Place K, placeVar K n v) → ℂ)
      (ratPoint x u) = t * (Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) :=
    fun _ ↦ rfl
  have e2 : ∀ x : n → K, (𝒟.weilRep (ratW K) (t • Φ) :
      (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
      t * (𝒟.weilRep (ratW K) Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) :=
    fun x ↦ by
      rw [map_smul]
      rfl
  refine ⟨(h1.1.mul_left t).congr fun x ↦ (e1 x).symm,
    (h1.2.1.mul_left t).congr fun x ↦ (e2 x).symm, ?_⟩
  rw [tsum_congr e1, tsum_congr e2, tsum_mul_left, tsum_mul_left, h1.2.2]
  ring

/-- The functions `Ψ` of `S(V(𝔸) × 𝔸^×)` with the property `PoissonFn`. -/
def poissonSub (u : Kˣ) (c : ℂ) : Submodule ℂ 𝒟.schwartz where
  carrier := {Φ | 𝒟.PoissonFn u c Φ}
  add_mem' := fun h1 h2 ↦ 𝒟.poissonFn_add u c h1 h2
  zero_mem' := 𝒟.poissonFn_zero u c
  smul_mem' := fun t _ h1 ↦ 𝒟.poissonFn_smul u c t h1

/-- **From the slices to `S(V(𝔸) × 𝔸^×)`**: if the Poisson property with the constant `c` holds
for the slices of every pure tensor, then for every `Φ` the theta series of `Φ` and of `r(w) Φ`
converge absolutely and `thetaVal u (r(w) Φ) = c · thetaVal u Φ`. -/
theorem thetaVal_ratW_of_slices (u : Kˣ) (c : ℂ)
    (h : ∀ φ : ∀ v, 𝒟.space v, (∀ᶠ v in cofinite, φ v = 𝒟.std v) →
      𝒟.PoissonAt u c (𝒟.sliceOf u φ)) (Φ : 𝒟.schwartz) : 𝒟.PoissonFn u c Φ := by
  have hpt : ∀ (φ : ∀ v, 𝒟.space v) (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v),
      𝒟.PoissonFn u c (ptVec hφ) := by
    intro φ hφ
    have h1 : ∀ x : n → K, ((ptVec hφ : 𝒟.schwartz) : (∀ v : Place K, placeVar K n v) → ℂ)
        (ratPoint x u) = 𝒟.tval (𝒟.sliceOf u φ) x := fun x ↦ 𝒟.pt_ratPoint φ x u
    have h2 : ∀ x : n → K, (𝒟.weilRep (ratW K) (ptVec hφ) :
        (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) =
        𝒟.tval (fun v ↦ 𝒟.sliceW u v (𝒟.sliceOf u φ v)) x :=
      fun x ↦ 𝒟.weilRep_ratW_ptVec_ratPoint hφ x u
    obtain ⟨s1, s2, s3⟩ := h φ hφ
    refine ⟨s1.congr fun x ↦ (h1 x).symm, s2.congr fun x ↦ (h2 x).symm, ?_⟩
    rw [tsum_congr h1, tsum_congr h2]
    exact s3
  have hle : Submodule.span ℂ {Φ : 𝒟.schwartz | ∃ (φ : ∀ v, 𝒟.space v)
      (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v), Φ = ptVec hφ} ≤ 𝒟.poissonSub u c := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact hpt φ hφ
  refine hle ?_
  obtain ⟨Φ, hΦ⟩ := Φ
  refine Submodule.span_induction (p := fun Ψ hΨ ↦ (⟨Ψ, hΨ⟩ : 𝒟.schwartz) ∈
    Submodule.span ℂ {Φ : 𝒟.schwartz | ∃ (φ : ∀ v, 𝒟.space v)
      (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v), Φ = ptVec hφ}) ?_ ?_ ?_ ?_ hΦ
  · rintro Ψ ⟨φ, hφ, rfl⟩
    exact Submodule.subset_span ⟨φ, hφ, rfl⟩
  · exact Submodule.zero_mem _
  · intro Ψ Ψ' hΨ hΨ' h1 h2
    exact Submodule.add_mem _ h1 h2
  · intro t Ψ hΨ h1
    exact Submodule.smul_mem _ t h1

end AdelicWeilDatum

end ERH.Colmez
