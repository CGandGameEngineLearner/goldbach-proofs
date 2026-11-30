import New.Colmez.ThetaSlice
import New.Colmez.IntegerPoisson
import New.Colmez.GlobalLocal

/-!
# Poisson summation for the generators of the theta series

Setting of `ThetaSlice.lean`: a rational adelic Weil datum `𝒟` (form `∑ s i x i²`, `s i ∈ K^×`
totally positive), `u ∈ K^×`.  The *generator families* of slices are
`genFam a y α`: the indicator function of `y + a O_w^n` at every finite place (`a ∈ K^×`,
`y ∈ K^n`) and the Gaussian `exp(-α_v q_v)` at every real place (`Re α_v > 0`).

* `tval_genFam`: `∏_v ψ_v(x) = 1_{y + (a 𝓞_K)^n}(x) · ∏_v exp(-α_v q_v(x))`;
* `tval_sliceW_genFam`: the product of the Weyl transforms at `ξ ∈ K^n` is a constant times
  `e(Tr(y · 2usξ)) · 1[2 u s_i a ξ_i ∈ 𝔡⁻¹] · ∏_v exp(-(4π² u_v² / α_v) q_v(ξ))`
  (local formulas of `LocalWeilWeyl.lean`, the product formula for the additive character, and
  the description of the trace dual of `𝓞_K` by the local characters);
* **`exists_const_genFam`**: there is ONE constant `c ≠ 0` such that the Poisson property
  `PoissonAt u c` holds for all generator families — Poisson summation on the lattice `𝓞_K^n`
  (`Poisson.integer_poisson`) after the substitutions `x = a x' + y`, `ξ_i = η_i / (2 u s_i a)`,
  with the product formula `∏_w |a|_w · |N a| = 1` for the Jacobians.

Source: the Poisson summation formula behind the automorphy of the theta series of
Yuan–Zhang §6.1; the constant is not evaluated (it is shown to be `1` in `ThetaPoisson.lean`
by the relations of `SL₂`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function

open scoped Classical

/-- A pure tensor over the places whose factors at the finite places are `0` or `1`: it is the
product of the factors at the infinite places if all finite factors are `1`, and `0` otherwise. -/
lemma pureTensor_fin_indicator {K : Type} [Field K] [NumberField K] {X : Place K → Type*}
    {φ : ∀ v, X v → ℂ} {x : ∀ v, X v} (p : FinPlace K → Prop)
    (h : ∀ w, φ (.inl w) (x (.inl w)) = if p w then 1 else 0) :
    pureTensor φ x =
      if ∀ w, p w then ∏ v : InfinitePlace K, φ (.inr v) (x (.inr v)) else 0 := by
  by_cases hp : ∀ w, p w
  · have hsub : mulSupport (fun v ↦ φ v (x v)) ⊆
        (((∅ : Finset (FinPlace K)).disjSum (Finset.univ : Finset (InfinitePlace K)) :
          Finset (Place K)) : Set (Place K)) := by
      intro v hv
      rcases v with w | v
      · have h1 : φ (.inl w) (x (.inl w)) = 1 := by rw [h w]; simp [hp w]
        exact absurd h1 hv
      · rw [Finset.mem_coe, Finset.inr_mem_disjSum]
        exact Finset.mem_univ v
    have hfin : (mulSupport fun v ↦ φ v (x v)).Finite := (Finset.finite_toSet _).subset hsub
    unfold pureTensor
    simp only [hfin, hp, implies_true, ↓reduceIte]
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_disjSum, Finset.prod_empty,
      one_mul]
  · obtain ⟨w, hw⟩ := not_forall.1 hp
    simp only [hp, ↓reduceIte]
    exact pureTensor_eq_zero (.inl w) (by rw [h w]; simp [hw])

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n : Type}
  [Fintype n] (𝒟 : AdelicWeilDatum K n) {s : n → Kˣ}

/-- The generator family of slices: the indicator of `y + a O_w^n` at the finite places, the
Gaussian `exp(-α_v q_v)` at the real places. -/
def genFam (a : Kˣ) (y : n → K) (α : InfinitePlace K → {a : ℂ // 0 < a.re}) :
    ∀ v, 𝒟.sliceSp v
  | .inl w => WeilDatum.cosetVec K w (fun i ↦ algebraMap K (LocField w) (y i)) (locUnit w a)
  | .inr v => (𝒟.real v).gvec (α v) (α v).2

/-- **The value of a generator family at a rational vector**:
`1_{y + (a 𝓞_K)^n}(x) · ∏_v exp(-α_v q_v(x))`. -/
theorem tval_genFam (a : Kˣ) (y : n → K) (α : InfinitePlace K → {a : ℂ // 0 < a.re})
    (x : n → K) :
    𝒟.tval (𝒟.genFam a y α) x =
      if ∀ i, IsIntegral ℤ ((x i - y i) / (a : K)) then
        ∏ v : InfinitePlace K, (𝒟.real v).gauss (α v) (fun i ↦ realEmb K v (x i)) else 0 := by
  have h := pureTensor_fin_indicator
    (φ := fun v ↦ (𝒟.genFam a y α v : sliceVar K n v → ℂ)) (x := ratVec x)
    (fun w ↦ (fun i ↦ algebraMap K (LocField w) (x i)) ∈
      piCoset K w (fun i ↦ algebraMap K (LocField w) (y i)) (locUnit w a))
    (fun w ↦ WeilDatum.cosetVec_apply _ _ _)
  unfold tval
  rw [h]
  refine if_congr ?_ rfl rfl
  simp only [mem_piCoset]
  rw [forall_comm]
  refine forall_congr' fun i ↦ ?_
  rw [isIntegral_iff_forall_valued_le_one]
  refine forall_congr' fun w ↦ ?_
  rw [mem_latticeCoset, mem_LocInt]
  have he : (((locUnit w a)⁻¹ : (LocField w)ˣ) : LocField w) *
      (algebraMap K (LocField w) (x i) - algebraMap K (LocField w) (y i)) =
      algebraMap K (LocField w) ((x i - y i) / (a : K)) := by
    rw [Units.val_inv_eq_inv_val, coe_locUnit, ← map_sub, ← map_inv₀, ← map_mul, div_eq_inv_mul]
  rw [he]

omit [NumberField.IsTotallyReal K] in
/-- The finite places where the constant `κ` of the Weyl element for `u q` is not `1`. -/
lemma finite_kap_ne_one (u : Kˣ) :
    {w : FinPlace K | ((𝒟.fin w).scale (locUnit w u)).kap ≠ 1}.Finite := by
  refine (𝒟.unram.union (finite_valued_ne_one K u)).subset fun w hw ↦ ?_
  by_cases h1 : (𝒟.fin w).IsUnramified
  · by_cases h2 : Valued.v (algebraMap K (LocField w) (u : K)) = 1
    · have h3 : Valued.v ((locUnit w u : (LocField w)ˣ) : LocField w) = 1 := h2
      exact absurd (h1.scale h3).kap_eq_one hw
    · exact Or.inr h2
  · exact Or.inl h1

/-- The product of the constants `κ_w(u)` of the Weyl element over the finite places. -/
def kapProd (u : Kˣ) : ℂ := ∏ᶠ w : FinPlace K, ((𝒟.fin w).scale (locUnit w u)).kap

variable (K) in
/-- The product of the moduli `|a|_w` over the finite places. -/
def modProd (a : Kˣ) : ℝ := ∏ᶠ w : FinPlace K, haarMod K w (locUnit w a)

/-- The product of the archimedean scalars `(-2πi u_v / α_v)^m` of the Weyl element. -/
def realConst (u : Kˣ) (α : InfinitePlace K → {a : ℂ // 0 < a.re}) : ℂ :=
  ∏ v : InfinitePlace K,
    (-(2 * Real.pi * I * ((realEmb K v (u : K) : ℝ) : ℂ)) / (α v : ℂ)) ^ (𝒟.real v).m

/-- The local scalars of the Weyl transform of a generator family. -/
def weylScalar (u a : Kˣ) (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (t : K) : Place K → ℂ
  | .inl w => ((𝒟.fin w).scale (locUnit w u)).kap *
      (((haarMod K w (locUnit w a) : ℝ) : ℂ) ^ Fintype.card n *
        ((localAddChar K w (algebraMap K (LocField w) t) : Circle) : ℂ))
  | .inr v => (-(2 * Real.pi * I * ((realEmb K v (u : K) : ℝ) : ℂ)) / (α v : ℂ)) ^ (𝒟.real v).m

/-- The local dual condition at a finite place: `2 u s_i a ξ_i` is in the dual lattice of `O_w`
for every `i`. -/
def dualCond (s : n → Kˣ) (u a : Kˣ) (ξ : n → K) (w : FinPlace K) : Prop :=
  ∀ i, ∀ y' ∈ LocInt w, localAddChar K w
    (algebraMap K (LocField w) ((a : K) * (2 * u * s i * ξ i)) * y') = 1

/-- The values at `ξ` of the dual family: the indicator of the local dual condition at the
finite places, the transformed Gaussian at the real places. -/
def dualVal (s : n → Kˣ) (u a : Kˣ) (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (ξ : n → K) :
    Place K → ℂ
  | .inl w => if dualCond s u a ξ w then 1 else 0
  | .inr v => (𝒟.real v).gauss
      (4 * (Real.pi : ℂ) ^ 2 * ((realEmb K v (u : K) : ℝ) : ℂ) ^ 2 / (α v : ℂ))
      (fun i ↦ realEmb K v (ξ i))

omit [NumberField.IsTotallyReal K] in
/-- Finite place: the Weyl transform of the indicator of `y + a O_w^n` at a rational vector. -/
lemma fin_sliceW_genFam {w : FinPlace K} (D : WeilDatum K w n)
    (hs : ∀ i, D.s i = locUnit w (s i)) (u a : Kˣ) (y ξ : n → K) :
    ((D.scale (locUnit w u)).weilRep sl2W
        (WeilDatum.cosetVec K w (fun i ↦ algebraMap K (LocField w) (y i)) (locUnit w a)) :
        (n → LocField w) → ℂ) (fun i ↦ algebraMap K (LocField w) (ξ i)) =
      (D.scale (locUnit w u)).kap * (((haarMod K w (locUnit w a) : ℝ) : ℂ) ^ Fintype.card n *
        ((localAddChar K w (algebraMap K (LocField w) (∑ i, y i * (2 * u * s i * ξ i))) :
          Circle) : ℂ)) *
      (if dualCond s u a ξ w then 1 else 0) := by
  rw [WeilDatum.weilRep_sl2W, WeilDatum.rW_cosetVec_apply, mul_assoc, mul_assoc]
  congr 2
  have hz : ∀ i, ((twoUnit K w * (D.scale (locUnit w u)).s i : (LocField w)ˣ) : LocField w) *
      algebraMap K (LocField w) (ξ i) = algebraMap K (LocField w) (2 * u * s i * ξ i) := by
    intro i
    change ((twoUnit K w * (locUnit w u * D.s i) : (LocField w)ˣ) : LocField w) * _ = _
    rw [hs i]
    simp only [Units.val_mul, coe_locUnit, coe_twoUnit, map_mul, map_ofNat]
    ring
  simp only [hz]
  have hmem : (fun i ↦ algebraMap K (LocField w) (2 * u * s i * ξ i)) ∈
      piCoset K w (0 : n → LocField w) ((locUnit w a)⁻¹ * (D.scale (locUnit w u)).d) ↔
      dualCond s u a ξ w := by
    rw [mem_piCoset]
    refine forall_congr' fun i ↦ ?_
    rw [mem_latticeCoset, D.hd (algebraMap K (LocField w) ((a : K) * (2 * u * s i * ξ i)))]
    have he : ((((locUnit w a)⁻¹ * (D.scale (locUnit w u)).d)⁻¹ : (LocField w)ˣ) : LocField w) *
        (algebraMap K (LocField w) (2 * u * s i * ξ i) - (0 : n → LocField w) i) =
        ((D.d⁻¹ : (LocField w)ˣ) : LocField w) *
          algebraMap K (LocField w) ((a : K) * (2 * u * s i * ξ i)) := by
      change ((((locUnit w a)⁻¹ * D.d)⁻¹ : (LocField w)ˣ) : LocField w) * _ = _
      rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, coe_locUnit, Pi.zero_apply, sub_zero,
        map_mul (algebraMap K (LocField w)) (a : K), mul_assoc]
    rw [he]
  unfold cosetFn
  by_cases hq : dualCond s u a ξ w
  · have e : ∑ i, algebraMap K (LocField w) (y i) *
        algebraMap K (LocField w) (2 * u * s i * ξ i) =
        algebraMap K (LocField w) (∑ i, y i * (2 * u * s i * ξ i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_mul _ _ _).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true (hmem.2 hq)), e,
      mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hq),
      ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hq (hmem.1 h)), mul_zero]

/-- Real place: the Weyl transform of a Gaussian. -/
lemma real_sliceW_genFam (D : RealWeilDatum n) (u : ℝˣ) (a : ℂ) (ha : 0 < a.re) (x : n → ℝ) :
    (D.realScaleRep u sl2W (D.gvec a ha) : (n → ℝ) → ℂ) x =
      (-(2 * Real.pi * I * ((u : ℝ) : ℂ)) / a) ^ D.m *
        D.gauss (4 * (Real.pi : ℂ) ^ 2 * ((u : ℝ) : ℂ) ^ 2 / a) x := by
  rw [RealWeilDatum.realScaleRep_sl2W_gvec]
  rfl

/-- At every place: the Weyl transform of the generator at a rational vector is the local scalar
times the value of the dual family. -/
theorem sliceW_genFam_apply (hrat : 𝒟.IsRational s) (u a : Kˣ) (y : n → K)
    (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (ξ : n → K) (v : Place K) :
    (𝒟.sliceW u v (𝒟.genFam a y α v) : sliceVar K n v → ℂ) (ratVec ξ v) =
      𝒟.weylScalar u a α (∑ i, y i * (2 * u * s i * ξ i)) v * 𝒟.dualVal s u a α ξ v := by
  rcases v with w | v
  · exact fin_sliceW_genFam (𝒟.fin w) (hrat.fin w) u a y ξ
  · exact real_sliceW_genFam (𝒟.real v) (realUnit K v u) (α v) (α v).2 _

/-- The finite places where one of the local scalars is not `1`. -/
def weylBad (u a : Kˣ) (t : K) : Finset (FinPlace K) :=
  (𝒟.finite_kap_ne_one u).toFinset ∪ (finite_mulSupport_haarMod a).toFinset ∪ badPlaces t

lemma mulSupport_weylScalar (u a : Kˣ) (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (t : K) :
    mulSupport (𝒟.weylScalar u a α t) ⊆
      (((𝒟.weylBad u a t).disjSum (Finset.univ : Finset (InfinitePlace K)) :
        Finset (Place K)) : Set (Place K)) := by
  intro v hv
  rcases v with w | v
  · rw [Finset.mem_coe, Finset.inl_mem_disjSum]
    by_contra hw
    simp only [weylBad, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      mem_mulSupport, not_or, not_not] at hw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hw
    refine hv ?_
    change ((𝒟.fin w).scale (locUnit w u)).kap *
      (((haarMod K w (locUnit w a) : ℝ) : ℂ) ^ Fintype.card n *
        ((localAddChar K w (algebraMap K (LocField w) t) : Circle) : ℂ)) = 1
    rw [h1, h2, localAddChar_eq_one_of_mem K w
      (mem_LocInt.2 (valued_le_one_of_notMem_badPlaces h3))]
    simp
  · rw [Finset.mem_coe, Finset.inr_mem_disjSum]
    exact Finset.mem_univ v

/-- **The product of the local scalars**:
`∏_w κ_w · (∏_w |a|_w)^n · e(Tr t) · ∏_v (-2πi u_v / α_v)^m`. -/
theorem finprod_weylScalar (u a : Kˣ) (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (t : K) :
    ∏ᶠ v, 𝒟.weylScalar u a α t v =
      𝒟.kapProd u * ((modProd K a : ℝ) : ℂ) ^ Fintype.card n *
        cexp (2 * Real.pi * I * ((Algebra.trace ℚ K t : ℚ) : ℂ)) * 𝒟.realConst u α := by
  set F := 𝒟.weylBad u a t with hF
  rw [finprod_eq_prod_of_mulSupport_subset _ (𝒟.mulSupport_weylScalar u a α t),
    Finset.prod_disjSum]
  change (∏ w ∈ F, (((𝒟.fin w).scale (locUnit w u)).kap *
      (((haarMod K w (locUnit w a) : ℝ) : ℂ) ^ Fintype.card n *
        ((localAddChar K w (algebraMap K (LocField w) t) : Circle) : ℂ)))) *
    𝒟.realConst u α = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  have h1 : ∏ w ∈ F, ((𝒟.fin w).scale (locUnit w u)).kap = 𝒟.kapProd u := by
    refine (finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ ?_).symm
    rw [Finset.mem_coe, hF, weylBad, Finset.mem_union, Finset.mem_union,
      Set.Finite.mem_toFinset]
    exact Or.inl (Or.inl hw)
  have h2 : ∏ w ∈ F, ((haarMod K w (locUnit w a) : ℝ) : ℂ) = ((modProd K a : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod]
    congr 1
    refine (finprod_eq_prod_of_mulSupport_subset _ fun w hw ↦ ?_).symm
    rw [Finset.mem_coe, hF, weylBad, Finset.mem_union, Finset.mem_union,
      Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr hw)
  have h3 : ∏ w ∈ F, ((localAddChar K w (algebraMap K (LocField w) t) : Circle) : ℂ) =
      cexp (2 * Real.pi * I * ((Algebra.trace ℚ K t : ℚ) : ℂ)) := by
    have hp := prod_localAddChar_mul_real K t F fun w hw ↦
      valued_le_one_of_notMem_badPlaces fun h ↦ hw (by
        rw [hF, weylBad, Finset.mem_union]
        exact Or.inr h)
    have he : ∏ v : InfinitePlace K, cexp (-(2 * Real.pi * I * (realEmb K v t : ℂ))) =
        cexp (-(2 * Real.pi * I * ((Algebra.trace ℚ K t : ℚ) : ℂ))) := by
      rw [← Complex.exp_sum]
      congr 1
      have htr : (((Algebra.trace ℚ K t : ℚ) : ℝ) : ℂ) =
          ((∑ v : InfinitePlace K, realEmb K v t : ℝ) : ℂ) := by
        rw [trace_eq_sum_realEmb]
      have htr' : ((Algebra.trace ℚ K t : ℚ) : ℂ) = ∑ v : InfinitePlace K,
          ((realEmb K v t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, ← htr]
        norm_cast
      rw [htr', Finset.mul_sum, Finset.sum_neg_distrib]
    rw [he, Complex.exp_neg] at hp
    exact eq_of_mul_inv_eq_one (by rwa [inv_inv]) |>.trans (by rw [inv_inv])
  rw [h1, h2, h3]
  ring

/-- **The value of the Weyl transform of a generator family at a rational vector `ξ`**: a
constant times `e(Tr(y · 2usξ)) · 1[2 u s_i a ξ_i ∈ 𝔡⁻¹] · ∏_v exp(-(4π² u_v² / α_v) q_v(ξ))`. -/
theorem tval_sliceW_genFam (hrat : 𝒟.IsRational s) (u a : Kˣ) (y : n → K)
    (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (ξ : n → K) :
    𝒟.tval (fun v ↦ 𝒟.sliceW u v (𝒟.genFam a y α v)) ξ =
      𝒟.kapProd u * ((modProd K a : ℝ) : ℂ) ^ Fintype.card n * 𝒟.realConst u α *
        (if ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ,
            Algebra.trace ℚ K ((a : K) * (2 * u * s i * ξ i) * (z : K)) = k then
          cexp (2 * Real.pi * I *
              ((Algebra.trace ℚ K (∑ i, y i * (2 * u * s i * ξ i)) : ℚ) : ℂ)) *
            ∏ v : InfinitePlace K, (𝒟.real v).gauss
              (4 * (Real.pi : ℂ) ^ 2 * ((realEmb K v (u : K) : ℝ) : ℂ) ^ 2 / (α v : ℂ))
              (fun i ↦ realEmb K v (ξ i))
        else 0) := by
  have h1 : 𝒟.tval (fun v ↦ 𝒟.sliceW u v (𝒟.genFam a y α v)) ξ =
      (∏ᶠ v, 𝒟.weylScalar u a α (∑ i, y i * (2 * u * s i * ξ i)) v) *
        pureTensor (fun v (_ : Unit) ↦ 𝒟.dualVal s u a α ξ v) (fun _ ↦ ()) := by
    unfold tval
    exact pureTensor_eq_mul_of_mul _ (fun v ↦ 𝒟.sliceW_genFam_apply hrat u a y α ξ v)
      ((Finset.finite_toSet _).subset (𝒟.mulSupport_weylScalar u a α _))
  have h2 : pureTensor (fun v (_ : Unit) ↦ 𝒟.dualVal s u a α ξ v) (fun _ ↦ ()) =
      if ∀ w : FinPlace K, dualCond s u a ξ w then
        ∏ v : InfinitePlace K, (𝒟.real v).gauss
          (4 * (Real.pi : ℂ) ^ 2 * ((realEmb K v (u : K) : ℝ) : ℂ) ^ 2 / (α v : ℂ))
          (fun i ↦ realEmb K v (ξ i))
      else 0 :=
    pureTensor_fin_indicator _ fun w ↦ rfl
  have hiff : (∀ w : FinPlace K, dualCond s u a ξ w) ↔
      ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ,
        Algebra.trace ℚ K ((a : K) * (2 * u * s i * ξ i) * (z : K)) = k := by
    unfold dualCond
    rw [forall_comm]
    exact forall_congr' fun i ↦ forall_localAddChar_eq_one_iff_trace K _
  rw [h1, h2, finprod_weylScalar]
  by_cases hc : ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ,
      Algebra.trace ℚ K ((a : K) * (2 * u * s i * ξ i) * (z : K)) = k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hc))]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
      ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hc (hiff.1 h))]
    ring

/-- The parameters `α_v σ_v(s_i a²)` of the Gaussian on `𝓞_K^n`. -/
def genParam (s : n → Kˣ) (a : Kˣ) (α : InfinitePlace K → {a : ℂ // 0 < a.re}) :
    n × InfinitePlace K → ℂ :=
  fun p ↦ (α p.2 : ℂ) * ((realEmb K p.2 ((s p.1 : K) * (a : K) ^ 2) : ℝ) : ℂ)

include 𝒟 in
lemma realEmb_coeff_pos (hrat : 𝒟.IsRational s) (v : InfinitePlace K) (i : n) :
    0 < realEmb K v (s i : K) := by
  rw [← hrat.real v i]
  exact (𝒟.real v).pos i

include 𝒟 in
lemma genParam_re_pos (hrat : 𝒟.IsRational s) (a : Kˣ)
    (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (p : n × InfinitePlace K) :
    0 < (genParam s a α p).re := by
  rw [genParam, Complex.re_mul_ofReal]
  refine mul_pos (α p.2).2 ?_
  rw [map_mul, map_pow]
  exact mul_pos (𝒟.realEmb_coeff_pos hrat p.2 p.1)
    (sq_pos_of_ne_zero ((map_ne_zero (realEmb K p.2)).2 a.ne_zero))

/-- The product of the Gaussians at the real places is one exponential. -/
lemma prod_gauss (hrat : 𝒟.IsRational s) (β : InfinitePlace K → ℂ) (x : n → K) :
    ∏ v : InfinitePlace K, (𝒟.real v).gauss (β v) (fun i ↦ realEmb K v (x i)) =
      cexp (-∑ p : n × InfinitePlace K, β p.2 * ((realEmb K p.2 (s p.1 : K) : ℝ) : ℂ) *
        ((realEmb K p.2 (x p.1) : ℝ) : ℂ) ^ 2) := by
  rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib, Complex.exp_sum]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  unfold RealWeilDatum.gauss RealWeilDatum.q
  congr 1
  simp only [hrat.real v]
  push_cast
  rw [neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The substitution `x = a x' + y`. -/
def shiftEquiv (a : Kˣ) (y : n → K) : (n → K) ≃ (n → K) where
  toFun x i := (a : K) * x i + y i
  invFun x i := (x i - y i) / (a : K)
  left_inv x := by
    funext i
    change ((a : K) * x i + y i - y i) / (a : K) = x i
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ a.ne_zero]
  right_inv x := by
    funext i
    change (a : K) * ((x i - y i) / (a : K)) + y i = x i
    rw [mul_div_cancel₀ _ a.ne_zero, sub_add_cancel]

/-- The substitution `ξ_i = η_i / (2 u s_i a)`. -/
def dualEquiv (s : n → Kˣ) (u a : Kˣ) : (n → K) ≃ (n → K) where
  toFun η i := η i / ((a : K) * (2 * u * s i))
  invFun ξ i := (a : K) * (2 * u * s i) * ξ i
  left_inv η := by
    funext i
    have h : (a : K) * (2 * u * s i) ≠ 0 :=
      mul_ne_zero a.ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero u.ne_zero) (s i).ne_zero)
    change (a : K) * (2 * u * s i) * (η i / ((a : K) * (2 * u * s i))) = η i
    rw [mul_div_cancel₀ _ h]
  right_inv ξ := by
    funext i
    have h : (a : K) * (2 * u * s i) ≠ 0 :=
      mul_ne_zero a.ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero u.ne_zero) (s i).ne_zero)
    change (a : K) * (2 * u * s i) * ξ i / ((a : K) * (2 * u * s i)) = ξ i
    rw [mul_div_cancel_left₀ _ h]

/-- The generator family after the substitution `x = a x' + y`: a Gaussian on `𝓞_K^n`. -/
theorem tval_genFam_shift (hrat : 𝒟.IsRational s) (a : Kˣ) (y : n → K)
    (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (x' : n → K) :
    𝒟.tval (𝒟.genFam a y α) (shiftEquiv a y x') =
      if ∀ i, IsIntegral ℤ (x' i) then
        cexp (-∑ p : n × InfinitePlace K, genParam s a α p *
          ((realEmb K p.2 (x' p.1 + y p.1 / (a : K)) : ℝ) : ℂ) ^ 2) else 0 := by
  rw [tval_genFam]
  refine if_congr (forall_congr' fun i ↦ ?_) ?_ rfl
  · change IsIntegral ℤ (((a : K) * x' i + y i - y i) / (a : K)) ↔ _
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ a.ne_zero]
  · rw [𝒟.prod_gauss hrat]
    congr 2
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have e : shiftEquiv a y x' p.1 = (a : K) * (x' p.1 + y p.1 / (a : K)) := by
      change (a : K) * x' p.1 + y p.1 = _
      rw [mul_add, mul_div_cancel₀ _ a.ne_zero]
    rw [e, genParam]
    simp only [map_mul, map_pow]
    push_cast
    ring

/-- The Weyl transform of the generator family after the substitution
`ξ_i = η_i / (2 u s_i a)`: a constant times a Gaussian on the trace dual of `𝓞_K^n`, times the
character `e(Tr(η · y / a))`. -/
theorem tval_sliceW_genFam_dual (hrat : 𝒟.IsRational s) (u a : Kˣ) (y : n → K)
    (α : InfinitePlace K → {a : ℂ // 0 < a.re}) (η : n → K) :
    𝒟.tval (fun v ↦ 𝒟.sliceW u v (𝒟.genFam a y α v)) (dualEquiv s u a η) =
      𝒟.kapProd u * ((modProd K a : ℝ) : ℂ) ^ Fintype.card n * 𝒟.realConst u α *
        (if ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ, Algebra.trace ℚ K (η i * (z : K)) = k then
          (∏ p : n × InfinitePlace K,
              cexp (-((Real.pi : ℂ) ^ 2 * ((realEmb K p.2 (η p.1) : ℝ) : ℂ) ^ 2) /
                genParam s a α p)) *
            cexp (2 * Real.pi * I *
              ((Algebra.trace ℚ K (∑ i, η i * (y i / (a : K))) : ℚ) : ℂ))
        else 0) := by
  have hne : ∀ i, (a : K) * (2 * u * s i) ≠ 0 := fun i ↦
    mul_ne_zero a.ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero u.ne_zero) (s i).ne_zero)
  have h1 : ∀ i, (a : K) * (2 * u * s i * dualEquiv s u a η i) = η i := fun i ↦ by
    change (a : K) * (2 * u * s i * (η i / ((a : K) * (2 * u * s i)))) = η i
    rw [← mul_assoc, mul_div_cancel₀ _ (hne i)]
  have h2 : ∑ i, y i * (2 * u * s i * dualEquiv s u a η i) = ∑ i, η i * (y i / (a : K)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change y i * (2 * u * s i * (η i / ((a : K) * (2 * u * s i)))) = _
    have h3 := hne i
    have h4 : (a : K) ≠ 0 := a.ne_zero
    field_simp
  rw [tval_sliceW_genFam 𝒟 hrat, h2]
  simp only [h1]
  congr 1
  refine if_congr Iff.rfl ?_ rfl
  rw [mul_comm]
  congr 1
  rw [𝒟.prod_gauss hrat, ← Finset.sum_neg_distrib, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  congr 1
  change -(4 * (Real.pi : ℂ) ^ 2 * ((realEmb K p.2 (u : K) : ℝ) : ℂ) ^ 2 / (α p.2 : ℂ) *
      ((realEmb K p.2 (s p.1 : K) : ℝ) : ℂ) *
      ((realEmb K p.2 (η p.1 / ((a : K) * (2 * u * s p.1))) : ℝ) : ℂ) ^ 2) = _
  rw [genParam]
  simp only [map_div₀, map_mul, map_pow, map_ofNat]
  have hu : ((realEmb K p.2 (u : K) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 ((map_ne_zero (realEmb K p.2)).2 u.ne_zero)
  have ha : ((realEmb K p.2 (a : K) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 ((map_ne_zero (realEmb K p.2)).2 a.ne_zero)
  have hs : ((realEmb K p.2 (s p.1 : K) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 ((map_ne_zero (realEmb K p.2)).2 (s p.1).ne_zero)
  have hα : (α p.2 : ℂ) ≠ 0 := fun h ↦ by
    have := (α p.2).2
    rw [h] at this
    simp at this
  push_cast
  field_simp
  ring

/-- The Gaussian on `K^n` of the generator family after the substitution `x = a x' + y`. -/
def gaussA (s : n → Kˣ) (a : Kˣ) (y : n → K) (α : InfinitePlace K → {a : ℂ // 0 < a.re})
    (x : n → K) : ℂ :=
  cexp (-∑ p : n × InfinitePlace K, genParam s a α p *
    ((realEmb K p.2 (x p.1 + y p.1 / (a : K)) : ℝ) : ℂ) ^ 2)

/-- The dual Gaussian on `K^n` with the character `e(Tr(η · y / a))`. -/
def gaussB (s : n → Kˣ) (a : Kˣ) (y : n → K) (α : InfinitePlace K → {a : ℂ // 0 < a.re})
    (η : n → K) : ℂ :=
  (∏ p : n × InfinitePlace K,
      cexp (-((Real.pi : ℂ) ^ 2 * ((realEmb K p.2 (η p.1) : ℝ) : ℂ) ^ 2) / genParam s a α p)) *
    cexp (2 * Real.pi * I * ((Algebra.trace ℚ K (∑ i, η i * (y i / (a : K))) : ℚ) : ℂ))

variable (K n) in
/-- The integral vectors `𝓞_K^n ⊂ K^n`. -/
def intSet : Set (n → K) := {x | ∀ i, IsIntegral ℤ (x i)}

variable (K n) in
/-- The vectors of `K^n` with all components in the trace dual of `𝓞_K`. -/
def dualSet : Set (n → K) :=
  {η | ∀ i, ∀ z : 𝓞 K, ∃ k : ℤ, Algebra.trace ℚ K (η i * (z : K)) = k}

omit [NumberField.IsTotallyReal K] in
/-- The product formula for the Jacobians: `(∏_w |a|_w)^N · (∏_v σ_v(a))^N = 1` for even `N`. -/
lemma modProd_pow_mul [NumberField.IsTotallyReal K] (a : Kˣ) {N : ℕ} (hN : Even N) :
    ((modProd K a : ℝ) : ℂ) ^ N *
      (∏ v : InfinitePlace K, ((realEmb K v (a : K) : ℝ) : ℂ)) ^ N = 1 := by
  have h := finprod_haarMod_mul_abs_norm a
  rw [norm_eq_prod_realEmb] at h
  have h2 : (modProd K a * ∏ v : InfinitePlace K, realEmb K v (a : K)) ^ N = 1 := by
    rw [mul_pow, ← hN.pow_abs (∏ v : InfinitePlace K, realEmb K v (a : K)), ← mul_pow]
    unfold modProd
    rw [h, one_pow]
  rw [← mul_pow, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_pow, h2,
    Complex.ofReal_one]

omit [NumberField.IsTotallyReal K] in
lemma fin_kap_ne_zero {w : FinPlace K} (D : WeilDatum K w n) : D.kap ≠ 0 := by
  unfold WeilDatum.kap
  have h := D.chiC_mul_self (-1)
  refine mul_ne_zero (fun h0 ↦ ?_) (inv_ne_zero D.gam_ne_zero)
  rw [h0, mul_zero] at h
  exact zero_ne_one h

omit [NumberField.IsTotallyReal K] [NumberField K] [Field K] in
lemma real_kap_ne_zero (D : RealWeilDatum n) : D.kap ≠ 0 := by
  unfold RealWeilDatum.kap
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 I_ne_zero))
    (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_)
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (mul_pos two_pos (D.pos i)))

/-- **Poisson summation for the generator families, with one constant**: there is `c ≠ 0` such
that for all `a ∈ K^×`, `y ∈ K^n` and Gaussian parameters `α`, the sums over `K^n` of the
generator family and of its Weyl transform converge absolutely and
`∑_ξ ∏_v (r_{u,v}(w) ψ_v)(ξ) = c ∑_x ∏_v ψ_v(x)`. -/
theorem exists_const_genFam (hrat : 𝒟.IsRational s) (u : Kˣ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (a : Kˣ) (y : n → K) (α : InfinitePlace K → {a : ℂ // 0 < a.re}),
      𝒟.PoissonAt u c (𝒟.genFam a y α) := by
  obtain ⟨C, hC0, hC⟩ := Poisson.integer_poisson K n
  have hCc : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC0
  obtain ⟨R, hR⟩ : ∃ R : ℂ, R = ∏ v : InfinitePlace K,
      ((realEmb K v (u : K) : ℝ) : ℂ) ^ (𝒟.real v).m * (𝒟.real v).kap := ⟨_, rfl⟩
  have hκ : 𝒟.kapProd u ≠ 0 := by
    unfold kapProd
    rw [finprod_eq_prod_of_mulSupport_subset (s := (𝒟.finite_kap_ne_one u).toFinset) _
      (fun w hw ↦ by simpa using hw)]
    exact Finset.prod_ne_zero_iff.2 fun w _ ↦ fin_kap_ne_zero _
  have hR0 : R ≠ 0 := by
    rw [hR]
    exact Finset.prod_ne_zero_iff.2 fun v _ ↦ mul_ne_zero (pow_ne_zero _
      (Complex.ofReal_ne_zero.2 ((map_ne_zero (realEmb K v)).2 u.ne_zero))) (real_kap_ne_zero _)
  have hN : Even (Fintype.card n) := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rw [(𝒟.real v₀).card]
    exact even_two_mul _
  refine ⟨𝒟.kapProd u * R / C, div_ne_zero (mul_ne_zero hκ hR0) hCc, fun a y α ↦ ?_⟩
  obtain ⟨S1, S2, S3⟩ := hC (genParam s a α) (𝒟.genParam_re_pos hrat a α) (fun i ↦ y i / (a : K))
  have S1' : Summable ((intSet K n).indicator (gaussA s a y α)) :=
    summable_subtype_iff_indicator.1 S1
  have S2' : Summable ((dualSet K n).indicator (gaussB s a y α)) :=
    summable_subtype_iff_indicator.1 S2
  have S3' : ∑' x : intSet K n, gaussA s a y α x =
      (C : ℂ) * ((∏ p : n × InfinitePlace K, ((Real.pi : ℂ) / genParam s a α p) ^ (1 / 2 : ℂ)) *
        ∑' η : dualSet K n, gaussB s a y α η) := S3
  -- the two sides after the substitutions
  have hA : ∀ x', 𝒟.tval (𝒟.genFam a y α) (shiftEquiv a y x') =
      (intSet K n).indicator (gaussA s a y α) x' := fun x' ↦ by
    rw [tval_genFam_shift 𝒟 hrat, Set.indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  have hB : ∀ η, 𝒟.tval (fun v ↦ 𝒟.sliceW u v (𝒟.genFam a y α v)) (dualEquiv s u a η) =
      𝒟.kapProd u * ((modProd K a : ℝ) : ℂ) ^ Fintype.card n * 𝒟.realConst u α *
        (dualSet K n).indicator (gaussB s a y α) η := fun η ↦ by
    rw [tval_sliceW_genFam_dual 𝒟 hrat, Set.indicator_apply]
    congr 1
    exact if_congr Iff.rfl rfl rfl
  have sumA : Summable (𝒟.tval (𝒟.genFam a y α)) :=
    (shiftEquiv a y).summable_iff.1 (S1'.congr fun x' ↦ (hA x').symm)
  have sumB : Summable (𝒟.tval fun v ↦ 𝒟.sliceW u v (𝒟.genFam a y α v)) :=
    (dualEquiv s u a).summable_iff.1 ((S2'.mul_left _).congr fun η ↦ (hB η).symm)
  have tsumA : ∑' x, 𝒟.tval (𝒟.genFam a y α) x = ∑' x : intSet K n, gaussA s a y α x := by
    rw [← (shiftEquiv a y).tsum_eq, tsum_congr hA, tsum_subtype]
  have tsumB : ∑' ξ, 𝒟.tval (fun v ↦ 𝒟.sliceW u v (𝒟.genFam a y α v)) ξ =
      𝒟.kapProd u * ((modProd K a : ℝ) : ℂ) ^ Fintype.card n * 𝒟.realConst u α *
        ∑' η : dualSet K n, gaussB s a y α η := by
    rw [← (dualEquiv s u a).tsum_eq, tsum_congr hB, tsum_mul_left, tsum_subtype]
  -- the constants
  have hv : ∀ v : InfinitePlace K,
      ((realEmb K v (u : K) : ℝ) : ℂ) ^ (𝒟.real v).m * (𝒟.real v).kap *
        ∏ i, ((Real.pi : ℂ) / genParam s a α (i, v)) ^ (1 / 2 : ℂ) =
      (-(2 * Real.pi * I * ((realEmb K v (u : K) : ℝ) : ℂ)) / (α v : ℂ)) ^ (𝒟.real v).m *
        (((realEmb K v (a : K) : ℝ) : ℂ) ^ Fintype.card n)⁻¹ := by
    intro v
    have hα0 : (α v : ℂ) ≠ 0 := fun h ↦ by
      have := (α v).2
      rw [h] at this
      simp at this
    have hσa : ((realEmb K v (a : K) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 ((map_ne_zero (realEmb K v)).2 a.ne_zero)
    have hk := (𝒟.real v).kap_mul_prod (a := (α v : ℂ) * ((realEmb K v (a : K) : ℝ) : ℂ) ^ 2)
      (mul_ne_zero hα0 (pow_ne_zero 2 hσa))
    have hprod : ∏ i, ((Real.pi : ℂ) / genParam s a α (i, v)) ^ (1 / 2 : ℂ) =
        ∏ i, ((Real.pi : ℂ) / ((α v : ℂ) * ((realEmb K v (a : K) : ℝ) : ℂ) ^ 2 *
          (((𝒟.real v).s i : ℝ) : ℂ))) ^ (1 / 2 : ℂ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 2
      rw [genParam, hrat.real v i]
      simp only [map_mul, map_pow]
      push_cast
      ring
    rw [hprod, mul_assoc, hk, (𝒟.real v).card, pow_mul, ← mul_pow, ← inv_pow, ← mul_pow]
    congr 1
    field_simp
  have hRP : R * ∏ p : n × InfinitePlace K, ((Real.pi : ℂ) / genParam s a α p) ^ (1 / 2 : ℂ) =
      𝒟.realConst u α *
        ((∏ v : InfinitePlace K, ((realEmb K v (a : K) : ℝ) : ℂ)) ^ Fintype.card n)⁻¹ := by
    rw [Fintype.prod_prod_type_right, hR, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun v _ ↦ hv v, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Finset.prod_pow]
    rfl
  have hmod := eq_inv_of_mul_eq_one_left (modProd_pow_mul a hN)
  refine ⟨sumA, sumB, ?_⟩
  rw [tsumB, tsumA, S3', hmod]
  have hfin : 𝒟.kapProd u * R / (C : ℂ) * ((C : ℂ) *
      ((∏ p : n × InfinitePlace K, ((Real.pi : ℂ) / genParam s a α p) ^ (1 / 2 : ℂ)) *
        ∑' η : dualSet K n, gaussB s a y α η)) =
      𝒟.kapProd u * (R * ∏ p : n × InfinitePlace K,
        ((Real.pi : ℂ) / genParam s a α p) ^ (1 / 2 : ℂ)) *
        ∑' η : dualSet K n, gaussB s a y α η := by
    field_simp
  rw [hfin, hRP]
  ring

end AdelicWeilDatum

end ERH.Colmez
