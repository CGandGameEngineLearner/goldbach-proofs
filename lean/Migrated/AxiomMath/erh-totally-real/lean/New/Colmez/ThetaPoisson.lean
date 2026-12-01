import New.Colmez.ThetaGenerators
import New.Colmez.CosetSpan

/-!
# The theta series is invariant under the rational Weyl element

For a rational adelic Weil datum `𝒟` with a discriminant over a totally real field `K` (a positive
definite diagonal form of even dimension), `u ∈ K^×` and every `Φ ∈ S(V(𝔸) × 𝔸^×)`:

* **`AdelicWeilDatum.summable_theta`**: the theta series `∑_{x ∈ K^n} r(g) Φ(x, u)` converges
  absolutely;
* **`AdelicWeilDatum.thetaVal_ratW`**: `∑_x r(w) Φ(x, u) = ∑_x Φ(x, u)` — the Poisson summation
  formula on `S(V(𝔸) × 𝔸^×)`;
* **`AdelicWeilDatum.theta_ratW_mul`**: `θ(w g, u, Φ) = θ(g, u, Φ)` for the rational Weyl element
  `w = (0 1; -1 0)`.

With `theta_ratN_mul` and `theta_ratM_mul` this is the invariance of the theta series of
Yuan–Zhang §6.1 under the generators `n(b)`, `m(a)`, `w` of `SL₂(K)`, hence under `SL₂(K)`
(**`theta_ratSL_mul`**); `exists_theta_sl2_invariant` is the statement for the positive definite
diagonal forms of dimension four, with no hypothesis left.

Proof.  `exists_const_poissonAt`: every family of slices of a pure tensor is, in each slot, in
the span of the generators of `ThetaGenerators.lean` for a common `a ∈ K^×` (local refinement
`exists_coset_refinement`, a global multiple `exists_global_multiple`, strong approximation
`exists_global_approx` for the centres), so `poissonAt_of_generators` and `exists_const_genFam`
give Poisson summation up to ONE constant `c ≠ 0`.  The constant is `1` by the relations of
`SL₂` (`thetaVal_ratW_of_const`), because the theta series is not identically zero
(`exists_thetaVal_ne_zero`: a sum of positive terms).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function

open scoped Classical

/-- A vector of a submodule whose underlying vector is in the span of the underlying vectors of
a family is in the span of the family. -/
lemma mem_span_subtype {M : Type*} [AddCommGroup M] [Module ℂ M] (N : Submodule ℂ M)
    {ι' : Type*} (f : ι' → N) (x : N)
    (h : (x : M) ∈ Submodule.span ℂ (Set.range fun i ↦ (f i : M))) :
    x ∈ Submodule.span ℂ (Set.range f) := by
  have h1 : Submodule.span ℂ (Set.range fun i ↦ (f i : M)) =
      (Submodule.span ℂ (Set.range f)).map N.subtype := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h1] at h
  obtain ⟨x', hx', e⟩ := h
  rwa [← Subtype.ext e]

section Local

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]

/-- The indicator of `y + c O_w^n` depends on `y` modulo `c O_w^n` only. -/
lemma cosetVec_eq_of_sub_mem {y y' : n → LocField w} {c : (LocField w)ˣ}
    (h : ∀ i, ((c⁻¹ : (LocField w)ˣ) : LocField w) * (y i - y' i) ∈ LocInt w) :
    WeilDatum.cosetVec K w y c = WeilDatum.cosetVec K w y' c := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [WeilDatum.cosetVec_apply, WeilDatum.cosetVec_apply]
  refine if_congr ?_ rfl rfl
  rw [mem_piCoset, mem_piCoset]
  refine forall_congr' fun i ↦ ?_
  rw [mem_latticeCoset, mem_latticeCoset]
  have e : ((c⁻¹ : (LocField w)ˣ) : LocField w) * (x i - y' i) =
      ((c⁻¹ : (LocField w)ˣ) : LocField w) * (x i - y i) +
        ((c⁻¹ : (LocField w)ˣ) : LocField w) * (y i - y' i) := by ring
  rw [e]
  exact ⟨fun h1 ↦ add_mem h1 (h i), fun h1 ↦ by
    have := sub_mem h1 (h i)
    rwa [add_sub_cancel_right] at this⟩

/-- The standard function is the indicator of `y + c O_w^n` for a unit `c` and integral `y`. -/
lemma stdVec_eq_cosetVec {y : n → LocField w} {c : (LocField w)ˣ}
    (hc : Valued.v (c : LocField w) = 1) (hy : ∀ i, y i ∈ LocInt w) :
    WeilDatum.stdVec K w n = WeilDatum.cosetVec K w y c := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [WeilDatum.cosetVec_apply]
  change stdSchwartz K w n x = _
  rw [stdSchwartz_apply]
  refine if_congr ?_ rfl rfl
  rw [mem_piCoset]
  refine forall_congr' fun i ↦ ?_
  rw [mem_latticeCoset, mem_LocInt, mem_LocInt, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hc,
    inv_one, one_mul, ← mem_LocInt, ← mem_LocInt]
  exact ⟨fun h1 ↦ sub_mem h1 (hy i), fun h1 ↦ by
    have := add_mem h1 (hy i)
    rwa [sub_add_cancel] at this⟩

/-- The function of `(x, u)` that is a given Schwartz–Bruhat function of `x` for every `u`. -/
def constSim (ψ : schwartzSpace K w n) : simSpace K w n :=
  ⟨fun p ↦ (ψ : (n → LocField w) → ℂ) p.1, fun _ ↦ ψ.2⟩

lemma simSlice_constSim (ψ : schwartzSpace K w n) (u : (LocField w)ˣ) :
    simSlice (constSim ψ) u = ψ := rfl

end Local

/-- The function of `(x, u)` that is a given element of the span of Gaussians for every `u`. -/
def RealWeilDatum.constSim {ι : Type*} [Fintype ι] (D : RealWeilDatum ι) (ψ : D.gaussSpace) :
    D.simSpace :=
  ⟨fun p ↦ (ψ : (ι → ℝ) → ℂ) p.1, fun _ ↦ ψ.2⟩

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n : Type}
  [Fintype n] (𝒟 : AdelicWeilDatum K n) {s : n → Kˣ}

/-- The generators of the slice spaces for a common `a ∈ K^×` and a finite set `S` of finite
places: the indicators of the cosets of `a O_w^n` at the places of `S`, the standard function at
the other finite places, the Gaussians at the real places. -/
def genSet (a : Kˣ) (S : Finset (FinPlace K)) : ∀ v : Place K, Set (𝒟.sliceSp v)
  | .inl w => if w ∈ S then
      Set.range fun y : n → LocField w ↦ WeilDatum.cosetVec K w y (locUnit w a)
    else {WeilDatum.stdVec K w n}
  | .inr v => Set.range fun α : {a : ℂ // 0 < a.re} ↦ (𝒟.real v).gvec α α.2

omit [NumberField.IsTotallyReal K] in
lemma genSet_inl_of_mem {a : Kˣ} {S : Finset (FinPlace K)} {w : FinPlace K} (hw : w ∈ S) :
    𝒟.genSet a S (.inl w) =
      Set.range fun y : n → LocField w ↦ WeilDatum.cosetVec K w y (locUnit w a) :=
  ite_eq_left_of_eq_true _ _ (eq_true hw)

omit [NumberField.IsTotallyReal K] in
lemma genSet_inl_of_notMem {a : Kˣ} {S : Finset (FinPlace K)} {w : FinPlace K} (hw : w ∉ S) :
    𝒟.genSet a S (.inl w) = {WeilDatum.stdVec K w n} :=
  ite_eq_right_of_eq_false _ _ (eq_false hw)

/-- **Poisson summation for the generators of `genSet`**: every family of generators is a
generator family `genFam a y α` for a global `y ∈ K^n` (strong approximation). -/
theorem poissonAt_of_mem_genSet {u : Kˣ} {c : ℂ}
    (hc : ∀ (a : Kˣ) (y : n → K) (α : InfinitePlace K → {a : ℂ // 0 < a.re}),
      𝒟.PoissonAt u c (𝒟.genFam a y α))
    (a : Kˣ) (S : Finset (FinPlace K))
    (hS : ∀ w, w ∉ S → Valued.v (algebraMap K (LocField w) (a : K)) = 1)
    (ψ : ∀ v, 𝒟.sliceSp v) (hψ : ∀ v, ψ v ∈ 𝒟.genSet a S v) : 𝒟.PoissonAt u c ψ := by
  have hy : ∀ w : FinPlace K, ∃ yw : n → LocField w,
      w ∈ S → ψ (.inl w) = WeilDatum.cosetVec K w yw (locUnit w a) := fun w ↦ by
    by_cases hw : w ∈ S
    · have h := hψ (.inl w)
      rw [genSet_inl_of_mem 𝒟 hw] at h
      obtain ⟨yw, h⟩ := h
      exact ⟨yw, fun _ ↦ h.symm⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose yloc hyloc using hy
  have hα : ∀ v : InfinitePlace K, ∃ α : {a : ℂ // 0 < a.re},
      ψ (.inr v) = (𝒟.real v).gvec α α.2 := fun v ↦ by
    obtain ⟨α, h⟩ := hψ (.inr v)
    exact ⟨α, h.symm⟩
  choose α hα using hα
  choose t ht1 ht2 using fun i ↦ exists_global_approx K S
    (fun w ↦ (((locUnit w a)⁻¹ : (LocField w)ˣ) : LocField w) * yloc w i)
  have hfam : ψ = 𝒟.genFam a (fun i ↦ (a : K) * t i) α := by
    funext v
    rcases v with w | v
    · by_cases hw : w ∈ S
      · rw [hyloc w hw]
        refine cosetVec_eq_of_sub_mem fun i ↦ ?_
        have e : (((locUnit w a)⁻¹ : (LocField w)ˣ) : LocField w) *
            (yloc w i - algebraMap K (LocField w) ((a : K) * t i)) =
            -(algebraMap K (LocField w) (t i) -
              (((locUnit w a)⁻¹ : (LocField w)ˣ) : LocField w) * yloc w i) := by
          have ha : algebraMap K (LocField w) (a : K) ≠ 0 :=
            (map_ne_zero (algebraMap K (LocField w))).2 a.ne_zero
          rw [Units.val_inv_eq_inv_val, coe_locUnit, map_mul]
          field_simp
          ring
        rw [e]
        exact neg_mem (ht1 i w hw)
      · have h := hψ (.inl w)
        rw [genSet_inl_of_notMem 𝒟 hw] at h
        have h' : ψ (.inl w) = WeilDatum.stdVec K w n := h
        rw [h']
        refine stdVec_eq_cosetVec (hS w hw) fun i ↦ ?_
        rw [map_mul]
        exact mul_mem (mem_LocInt.2 (hS w hw).le) (ht2 i w hw)
    · exact hα v
  rw [hfam]
  exact hc a _ α

/-- **Poisson summation for the slices of all pure tensors, up to one constant.** -/
theorem exists_const_poissonAt (hrat : 𝒟.IsRational s) (u : Kˣ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ φ : ∀ v, 𝒟.space v, (∀ᶠ v in cofinite, φ v = 𝒟.std v) →
      𝒟.PoissonAt u c (𝒟.sliceOf u φ) := by
  obtain ⟨c, hc0, hc⟩ := 𝒟.exists_const_genFam hrat u
  refine ⟨c, hc0, fun φ hφ ↦ ?_⟩
  have hfinφ : {w : FinPlace K | φ (.inl w) ≠ 𝒟.std (.inl w)}.Finite :=
    Set.Finite.preimage Sum.inl_injective.injOn (Filter.eventually_cofinite.1 hφ)
  set S₀ : Finset (FinPlace K) := hfinφ.toFinset ∪ (finite_valued_ne_one K u).toFinset with hS₀
  have hstd : ∀ w, w ∉ S₀ → 𝒟.sliceOf u φ (.inl w) = WeilDatum.stdVec K w n := by
    intro w hw
    rw [hS₀, Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hw
    have h1 : φ (.inl w) = stdSim K w n := not_not.1 hw.1
    have h2 : Valued.v ((locUnit w u : (LocField w)ˣ) : LocField w) = 1 := not_not.1 hw.2
    change simSlice (φ (.inl w)) (locUnit w u) = _
    rw [h1, simSlice_stdSim_of_unit h2]
  choose c₀ hc₀ using fun w : FinPlace K ↦
    exists_coset_refinement K w (simSlice (φ (.inl w)) (locUnit w u)).2
  obtain ⟨a, ha_int, ha⟩ := exists_global_multiple K S₀ c₀
  set S' : Finset (FinPlace K) := S₀ ∪ (finite_valued_ne_one K a).toFinset with hS'
  have hunit : ∀ w, w ∉ S' → Valued.v (algebraMap K (LocField w) (a : K)) = 1 := by
    intro w hw
    rw [hS', Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
    exact not_not.1 hw.2
  refine 𝒟.poissonAt_of_generators u c (𝒟.genSet a S')
    (𝒟.poissonAt_of_mem_genSet hc a S' hunit)
    (S'.disjSum (Finset.univ : Finset (InfinitePlace K))) _ ?_ ?_
  · rintro (w | v) hv
    · have hw : w ∉ S' := fun h ↦ hv (Finset.inl_mem_disjSum.2 h)
      rw [genSet_inl_of_notMem 𝒟 hw]
      exact hstd w fun h ↦ hw (Finset.mem_union_left _ h)
    · exact absurd (Finset.inr_mem_disjSum.2 (Finset.mem_univ v)) hv
  · rintro (w | v) hv
    · have hw : w ∈ S' := Finset.inl_mem_disjSum.1 hv
      rw [genSet_inl_of_mem 𝒟 hw]
      refine mem_span_subtype (schwartzSpace K w n) _ _ ?_
      by_cases hw0 : w ∈ S₀
      · refine hc₀ w (locUnit w a) ?_
        rw [Units.val_mul, coe_locUnit]
        exact ha w hw0
      · rw [hstd w hw0]
        refine cosetFn_mem_span K w 0 0 1 (locUnit w a) ?_ fun i ↦ ?_
        · rw [inv_one, one_mul, coe_locUnit]
          exact mem_LocInt.2 (ha_int w)
        · rw [Pi.zero_apply, zero_mul]
          exact zero_mem _
    · exact mem_span_subtype (𝒟.real v).gaussSpace _ _ (𝒟.sliceOf u φ (.inr v)).2

/-- **Poisson summation on `S(V(𝔸) × 𝔸^×)` up to one constant**, with the absolute convergence of
the theta series. -/
theorem exists_const_poissonFn (hrat : 𝒟.IsRational s) (u : Kˣ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ Φ : 𝒟.schwartz, 𝒟.PoissonFn u c Φ := by
  obtain ⟨c, hc0, hc⟩ := 𝒟.exists_const_poissonAt hrat u
  exact ⟨c, hc0, 𝒟.thetaVal_ratW_of_slices u c hc⟩

/-- The local vectors of a function whose theta series is a sum of positive terms: the standard
function at the finite places (constant in `u` where `u` is not a unit), the Gaussian
`exp(-q)` at the real places. -/
def posFam (u : Kˣ) : ∀ v : Place K, 𝒟.space v
  | .inl w => if Valued.v (algebraMap K (LocField w) (u : K)) = 1 then stdSim K w n
      else constSim (WeilDatum.stdVec K w n)
  | .inr v => (𝒟.real v).constSim ((𝒟.real v).gvec 1 (by simp))

omit [NumberField.IsTotallyReal K] in
lemma posFam_eventually (u : Kˣ) : ∀ᶠ v in cofinite, 𝒟.posFam u v = 𝒟.std v := by
  rw [Filter.eventually_cofinite]
  refine (((finite_valued_ne_one K u).image Sum.inl).union
    (Set.finite_range (Sum.inr : InfinitePlace K → Place K))).subset ?_
  rintro (w | v) hv
  · left
    refine ⟨w, ?_, rfl⟩
    by_contra hu
    rw [Set.mem_ofPred_eq, not_not] at hu
    refine hv ?_
    change (if Valued.v (algebraMap K (LocField w) (u : K)) = 1 then stdSim K w n
      else constSim (WeilDatum.stdVec K w n)) = stdSim K w n
    simp only [hu, ↓reduceIte]
  · right
    exact ⟨v, rfl⟩

/-- The slices of `posFam` are a generator family. -/
lemma sliceOf_posFam (u : Kˣ) :
    𝒟.sliceOf u (𝒟.posFam u) = 𝒟.genFam 1 0 fun _ ↦ ⟨1, by simp⟩ := by
  funext v
  rcases v with w | v
  · have h1 : simSlice (𝒟.posFam u (.inl w)) (locUnit w u) = WeilDatum.stdVec K w n := by
      by_cases hu : Valued.v (algebraMap K (LocField w) (u : K)) = 1
      · have h2 : 𝒟.posFam u (.inl w) = stdSim K w n := by
          change (if Valued.v (algebraMap K (LocField w) (u : K)) = 1 then stdSim K w n
            else constSim (WeilDatum.stdVec K w n)) = stdSim K w n
          simp only [hu, ↓reduceIte]
        rw [h2]
        exact simSlice_stdSim_of_unit hu
      · have h2 : 𝒟.posFam u (.inl w) = constSim (WeilDatum.stdVec K w n) := by
          change (if Valued.v (algebraMap K (LocField w) (u : K)) = 1 then stdSim K w n
            else constSim (WeilDatum.stdVec K w n)) = constSim (WeilDatum.stdVec K w n)
          simp only [hu, ↓reduceIte]
        rw [h2]
        rfl
    change simSlice (𝒟.posFam u (.inl w)) (locUnit w u) = _
    rw [h1]
    refine stdVec_eq_cosetVec ?_ fun i ↦ ?_
    · rw [coe_locUnit, Units.val_one, map_one, map_one]
    · rw [Pi.zero_apply, map_zero]
      exact zero_mem _
  · rfl

/-- **The theta series is not identically zero.** -/
theorem exists_thetaVal_ne_zero (hrat : 𝒟.IsRational s) (u : Kˣ) :
    ∃ Φ : 𝒟.schwartz, 𝒟.thetaVal u Φ ≠ 0 := by
  obtain ⟨c, -, hc⟩ := 𝒟.exists_const_poissonFn hrat u
  refine ⟨ptVec (𝒟.posFam_eventually u), ?_⟩
  have hsum := (hc (ptVec (𝒟.posFam_eventually u))).1
  -- the terms are nonnegative reals, and the term at `x = 0` is `1`
  obtain ⟨r, hr⟩ : ∃ r : (n → K) → ℝ, r = fun x ↦
      if ∀ i, IsIntegral ℤ ((x i - (0 : n → K) i) / ((1 : Kˣ) : K)) then
        ∏ v : InfinitePlace K, Real.exp (-(𝒟.real v).q fun i ↦ realEmb K v (x i)) else 0 :=
    ⟨_, rfl⟩
  have hterm : ∀ x : n → K, ((ptVec (𝒟.posFam_eventually u) : 𝒟.schwartz) :
      (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) = ((r x : ℝ) : ℂ) := by
    intro x
    change pt 𝒟.space (𝒟.posFam u) (ratPoint x u) = _
    have hrx : r x = if ∀ i, IsIntegral ℤ ((x i - (0 : n → K) i) / ((1 : Kˣ) : K)) then
        ∏ v : InfinitePlace K, Real.exp (-(𝒟.real v).q fun i ↦ realEmb K v (x i)) else 0 := by
      rw [hr]
    rw [𝒟.pt_ratPoint, sliceOf_posFam, tval_genFam, hrx]
    by_cases hx : ∀ i, IsIntegral ℤ ((x i - (0 : n → K) i) / ((1 : Kˣ) : K))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), ite_eq_left_of_eq_true _ _ (eq_true hx),
        Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [RealWeilDatum.gauss, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), ite_eq_right_of_eq_false _ _ (eq_false hx),
        Complex.ofReal_zero]
  have hr0 : ∀ x, 0 ≤ r x := fun x ↦ by
    have hrx : r x = if ∀ i, IsIntegral ℤ ((x i - (0 : n → K) i) / ((1 : Kˣ) : K)) then
        ∏ v : InfinitePlace K, Real.exp (-(𝒟.real v).q fun i ↦ realEmb K v (x i)) else 0 := by
      rw [hr]
    rw [hrx]
    split_ifs
    · exact Finset.prod_nonneg fun v _ ↦ (Real.exp_pos _).le
    · exact le_rfl
  have hr1 : r 0 = 1 := by
    have hrx : r 0 = if ∀ i, IsIntegral ℤ (((0 : n → K) i - (0 : n → K) i) / ((1 : Kˣ) : K))
        then ∏ v : InfinitePlace K,
          Real.exp (-(𝒟.real v).q fun i ↦ realEmb K v ((0 : n → K) i)) else 0 := by
      rw [hr]
    rw [hrx]
    have h0 : ∀ i : n, IsIntegral ℤ (((0 : n → K) i - (0 : n → K) i) / ((1 : Kˣ) : K)) :=
      fun i ↦ by
        rw [sub_self, zero_div]
        exact isIntegral_zero
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have hq : (𝒟.real v).q (fun i ↦ realEmb K v ((0 : n → K) i)) = 0 := by
      unfold RealWeilDatum.q
      simp
    rw [hq, neg_zero, Real.exp_zero]
  have hsr : Summable r := Complex.summable_ofReal.1 (hsum.congr hterm)
  have hpos : 0 < ∑' x, r x := lt_of_lt_of_le (by rw [hr1]; exact one_pos)
    (hsr.le_tsum 0 fun x _ ↦ hr0 x)
  unfold thetaVal
  rw [tsum_congr hterm, ← Complex.ofReal_tsum]
  exact Complex.ofReal_ne_zero.2 hpos.ne'

/-- **The theta series converges absolutely**: for every `g ∈ GL₂(𝔸_K)`, `u ∈ K^×` and
`Φ ∈ S(V(𝔸) × 𝔸^×)` the family `r(g) Φ(x, u)`, `x ∈ K^n`, is summable. -/
theorem summable_theta (hrat : 𝒟.IsRational s) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ)
    (Φ : 𝒟.schwartz) :
    Summable fun x : n → K ↦
      (𝒟.weilRep g Φ : (∀ v : Place K, placeVar K n v) → ℂ) (ratPoint x u) := by
  obtain ⟨c, -, hc⟩ := 𝒟.exists_const_poissonFn hrat u
  exact (hc (𝒟.weilRep g Φ)).1

variable [Algebra K Ω]

/-- **Poisson summation on `S(V(𝔸) × 𝔸^×)`**: `∑_{x ∈ K^n} r(w) Φ(x, u) = ∑_{x ∈ K^n} Φ(x, u)`
for the rational Weyl element `w`. -/
theorem thetaVal_ratW {m : ℕ} {δ : Kˣ} (hrat : 𝒟.IsRational s) (hdisc : 𝒟.HasDisc m δ) (u : Kˣ)
    (Φ : 𝒟.schwartz) : 𝒟.thetaVal u (𝒟.weilRep (ratW K) Φ) = 𝒟.thetaVal u Φ := by
  obtain ⟨c, hc0, hc⟩ := 𝒟.exists_const_poissonFn hrat u
  exact thetaVal_ratW_of_const hrat hdisc u c hc0 (fun Φ ↦ (hc Φ).2.2)
    (𝒟.exists_thetaVal_ne_zero hrat u) Φ

/-- **The partial theta series is invariant under the rational Weyl element**:
`θ(w g, u, Φ) = θ(g, u, Φ)`. -/
theorem theta_ratW_mul {m : ℕ} {δ : Kˣ} (hrat : 𝒟.IsRational s) (hdisc : 𝒟.HasDisc m δ)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ) (Φ : 𝒟.schwartz) :
    𝒟.theta (ratW K * g) u Φ = 𝒟.theta g u Φ := by
  rw [theta_eq_thetaVal, theta_eq_thetaVal, map_mul, mul_apply_eq_comp]
  exact 𝒟.thetaVal_ratW hrat hdisc u _

/-- **The partial theta series is invariant under `SL₂(K)`**:
`θ(γ g, u, Φ) = θ(g, u, Φ)` for every `γ ∈ SL₂(K)`. -/
theorem theta_ratSL_mul {m : ℕ} {δ : Kˣ} (hrat : 𝒟.IsRational s) (hdisc : 𝒟.HasDisc m δ)
    (γ : SpecialLinearGroup (Fin 2) K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ)
    (Φ : 𝒟.schwartz) : 𝒟.theta (ratSL K γ * g) u Φ = 𝒟.theta g u Φ := by
  rcases exists_sl2_normal_form γ with ⟨x, y, rfl⟩ | ⟨x, y, z, rfl⟩
  · rw [map_mul, ← ratN_eq, ← ratM_eq, mul_assoc, theta_ratN_mul hrat, theta_ratM_mul hdisc]
  · rw [map_mul, map_mul, map_mul, ← ratN_eq, ← ratN_eq, ← ratM_eq, mul_assoc, mul_assoc,
      mul_assoc, theta_ratN_mul hrat, theta_ratM_mul hdisc]
    change 𝒟.theta (ratW K * (ratN K z * g)) u Φ = _
    rw [𝒟.theta_ratW_mul hrat hdisc, theta_ratN_mul hrat]

/-- **The theta series of a positive definite diagonal form of dimension four is automorphic
for `SL₂(K)`**: for totally positive `s₁, …, s₄ ∈ K^×` (as for a quaternion algebra `E ⊕ E j`)
there is an adelic Weil datum of the form `s₁ x₁² + s₂ x₂² + s₃ x₃² + s₄ x₄²` whose partial theta
series converge absolutely and are invariant under `SL₂(K)`; no hypothesis is left to supply. -/
theorem exists_theta_sl2_invariant (s₁ s₂ s₃ s₄ : Kˣ) (h₁ : IsTotallyPositive s₁.val)
    (h₂ : IsTotallyPositive s₂.val) (h₃ : IsTotallyPositive s₃.val)
    (h₄ : IsTotallyPositive s₄.val) :
    ∃ 𝒟 : AdelicWeilDatum K (Fin 2 ⊕ Fin 2),
      𝒟.IsRational (Sum.elim ![s₁, s₂] ![s₃, s₄]) ∧
      (∀ (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ) (Φ : 𝒟.schwartz),
        Summable fun x : Fin 2 ⊕ Fin 2 → K ↦
          (𝒟.weilRep g Φ : (∀ v : Place K, placeVar K (Fin 2 ⊕ Fin 2) v) → ℂ) (ratPoint x u)) ∧
      ∀ (γ : SpecialLinearGroup (Fin 2) K) (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (u : Kˣ)
        (Φ : 𝒟.schwartz), 𝒟.theta (ratSL K γ * g) u Φ = 𝒟.theta g u Φ := by
  have hrat := (isRational_ofPosPair s₁ s₂ h₁ h₂).sum (isRational_ofPosPair s₃ s₄ h₃ h₄)
    fun _ ↦ rfl
  have hdisc := (hasDisc_ofPosPair s₁ s₂ h₁ h₂).sum (hasDisc_ofPosPair s₃ s₄ h₃ h₄) fun _ ↦ rfl
  exact ⟨_, hrat, fun g u Φ ↦ summable_theta _ hrat g u Φ,
    fun γ g u Φ ↦ theta_ratSL_mul _ hrat hdisc γ g u Φ⟩

end AdelicWeilDatum

end ERH.Colmez
