import New.Colmez.KeyLemmaPseudoTheta

/-!
# The Weil representation of the centre of `GL₂`

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.1: "`φ(αx, α⁻²u) = r(α⁻¹) φ(x, u)`". For the
central element `z(a) = a · 1` of `GL₂`:

* finite place (`WeilDatum.simRepGL_gl2Z_apply`):
  `r(z(a)) Φ (x, u) = χ(a) |a|^m |a²|^{-m/2} Φ(a x, a⁻² u)`;
* real place (`RealWeilDatum.simRepGL_gl2Z_apply`): `r(z(a)) Φ (x, u) = a^m |a²|^{-m/2} Φ(a x, a⁻² u)`;
* adelic (`AdelicWeilDatum.weilRep_ratGL_gl2Z_ptVec`): for `α ∈ K^×`, a datum with a discriminant,
  and a pure tensor `Φ = ⊗ φ_v` each of whose factors is invariant under
  `(x, u) ↦ (αx, α⁻²u)`: `r(z(α)) Φ = Φ` (the local scalars multiply to `1`: Hilbert reciprocity
  and the product formula).

Consumer: the hypothesis `center` of `PseudoThetaDatum.Admissible`
(`PseudoThetaDatum.center_of_invariant`).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function

/-- `a · 1 = m(a) d(a²)` in `GL₂(F)`. -/
lemma gl2Z_eq_sl2M_mul_gl2D {F : Type*} [Field F] (a : Fˣ) :
    gl2Z a = SpecialLinearGroup.toGL (sl2M a) * gl2D (a * a) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  have h : ((SpecialLinearGroup.toGL (sl2M a) * gl2D (a * a) : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = (sl2M a).1 * (gl2D (a * a)).1 := rfl
  rw [h, gl2Z_val, sl2M_val, gl2D_val]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- `r(d(a)) Φ (x, u) = |a|^{-m/2} Φ(x, a⁻¹ u)` at a finite place. -/
lemma simRepGL_gl2D_apply (a : (LocField w)ˣ) (Φ : simSpace K w n)
    (p : (n → LocField w) × (LocField w)ˣ) :
    (D.simRepGL (gl2D a) Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p =
      D.simScalar a * (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) (p.1, a⁻¹ * p.2) := by
  rw [simRepGL_apply, gl2ToSL_gl2D, det_gl2D, RS_one, one_mul]
  rfl

/-- **`r(a · 1) Φ (x, u) = χ(a) |a|^m |a²|^{-m/2} Φ(a x, a⁻² u)`** at a finite place. -/
theorem simRepGL_gl2Z_apply (a : (LocField w)ˣ) (Φ : simSpace K w n)
    (p : (n → LocField w) × (LocField w)ˣ) :
    (D.simRepGL (gl2Z a) Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p =
      D.chiC a * modC (K := K) a ^ D.m * (D.simScalar (a * a) *
        (Φ : (n → LocField w) × (LocField w)ˣ → ℂ)
          (fun i ↦ (a : LocField w) * p.1 i, (a * a)⁻¹ * p.2)) := by
  rw [gl2Z_eq_sl2M_mul_gl2D, map_mul, mul_apply_eq_comp, simRepGL_sl2M_apply,
    simRepGL_gl2D_apply]

end WeilDatum

namespace RealWeilDatum

variable {ι : Type*} [Fintype ι] (D : RealWeilDatum ι)

/-- `r(d(a)) Φ (x, u) = |a|^{-m/2} Φ(x, a⁻¹ u)` at a real place. -/
lemma simRepGL_gl2D_apply (a : ℝˣ) (Φ : D.simSpace) (p : (ι → ℝ) × ℝˣ) :
    (D.simRepGL (gl2D a) Φ : (ι → ℝ) × ℝˣ → ℂ) p =
      D.simScalar a * (Φ : (ι → ℝ) × ℝˣ → ℂ) (p.1, a⁻¹ * p.2) := by
  rw [simRepGL_apply, gl2ToSL_gl2D, det_gl2D, RS_one, one_mul]
  rfl

/-- **`r(a · 1) Φ (x, u) = a^m |a²|^{-m/2} Φ(a x, a⁻² u)`** at a real place. -/
theorem simRepGL_gl2Z_apply (a : ℝˣ) (Φ : D.simSpace) (p : (ι → ℝ) × ℝˣ) :
    (D.simRepGL (gl2Z a) Φ : (ι → ℝ) × ℝˣ → ℂ) p =
      (((a : ℝ) : ℂ)) ^ D.m * (D.simScalar (a * a) *
        (Φ : (ι → ℝ) × ℝˣ → ℂ) (fun i ↦ (a : ℝ) * p.1 i, (a * a)⁻¹ * p.2)) := by
  rw [gl2Z_eq_sl2M_mul_gl2D, map_mul, mul_apply_eq_comp, simRepGL_sl2M_apply,
    simRepGL_gl2D_apply]

end RealWeilDatum

section Proj

variable (K : Type) [Field K] [NumberField K]

lemma evalFiniteGL_ratGL_gl2Z (w : FinPlace K) (a : Kˣ) :
    evalFiniteGL K w (ratGL K (gl2Z a)) = gl2Z (locUnit w a) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  have key : ∀ y : K, evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) y) =
      algebraMap K (LocField w) y := fun _ ↦ rfl
  change evalFinite K w (algebraMap K (AdeleRing (𝓞 K) K) ((gl2Z a).1 i j)) =
    (gl2Z (locUnit w a)).1 i j
  rw [key, gl2Z_val, gl2Z_val]
  fin_cases i <;> fin_cases j <;> simp [coe_locUnit]

lemma realGL_ratGL_gl2Z [NumberField.IsTotallyReal K] (v : InfinitePlace K) (a : Kˣ) :
    realGL K v (ratGL K (gl2Z a)) = gl2Z (realUnit K v a) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  change InfinitePlace.Completion.extensionEmbeddingOfIsReal (NumberField.IsTotallyReal.isReal v)
      (evalInfinite K v (algebraMap K (AdeleRing (𝓞 K) K) ((gl2Z a).1 i j))) =
    (gl2Z (realUnit K v a)).1 i j
  rw [extensionEmbedding_evalInfinite_algebraMap, gl2Z_val, gl2Z_val]
  fin_cases i <;> fin_cases j <;> simp [coe_realUnit]

end Proj

namespace AdelicWeilDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] [Algebra K Ω]
  {n : Type} [Fintype n] {𝒟 : AdelicWeilDatum K n} {m : ℕ} {δ : Kˣ}

/-- **The central element `α · 1`, `α ∈ K^×`, fixes a pure tensor whose factors are invariant
under `(x, u) ↦ (αx, α⁻²u)`**: `r(α · 1) Φ = Φ`. The local scalars `χ_w(α)` and the signs
`sgn(σ_v(α))^m` multiply to `1`. -/
theorem weilRep_ratGL_gl2Z_ptVec (hd : 𝒟.HasDisc m δ) (α : Kˣ) {φ : ∀ v, 𝒟.space v}
    (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v)
    (hfin : ∀ (w : FinPlace K) (p : (n → LocField w) × (LocField w)ˣ),
      (φ (.inl w)).1
          (fun i ↦ (locUnit w α : LocField w) * p.1 i, (locUnit w α * locUnit w α)⁻¹ * p.2) =
        (φ (.inl w)).1 p)
    (hreal : ∀ (v : InfinitePlace K) (p : (n → ℝ) × ℝˣ),
      (φ (.inr v)).1
          (fun i ↦ (realUnit K v α : ℝ) * p.1 i, (realUnit K v α * realUnit K v α)⁻¹ * p.2) =
        (φ (.inr v)).1 p) :
    𝒟.weilRep (ratGL K (gl2Z α)) (ptVec hφ) = ptVec hφ := by
  rw [weilRep_ptVec]
  refine Subtype.ext (funext fun x ↦ ?_)
  set c : Place K → ℂ := fun v ↦ diagFactor m δ α v * simFactor m (α * α) v with hc
  have hd' : (mulSupport (diagFactor m δ α)).Finite :=
    (Finset.finite_toSet _).subset (mulSupport_diagFactor m δ α)
  have hs' : (mulSupport (simFactor (K := K) m (α * α))).Finite :=
    (Finset.finite_toSet _).subset (mulSupport_simFactor m (α * α))
  have hcfin : (mulSupport c).Finite := (hd'.union hs').subset (mulSupport_mul _ _)
  have hprod : ∏ᶠ v, c v = 1 := by
    rw [hc, finprod_mul_distrib hd' hs', finprod_diagFactor m δ α hd.pos, finprod_simFactor,
      one_mul]
  have key := RestrictedTensor.pureTensor_eq_finprod_mul
    (φ := fun v ↦ (φ v : placeVar K n v → ℂ))
    (φ' := fun v ↦ ((𝒟.locRep v (placeProj K v (ratGL K (gl2Z α))) (φ v) : 𝒟.space v) :
      placeVar K n v → ℂ)) (x := x) (x' := x) c ?_ hcfin
  · rw [hprod, one_mul] at key
    exact key
  rintro (w | v)
  · change ((𝒟.fin w).simRepGL (evalFiniteGL K w (ratGL K (gl2Z α))) (φ (.inl w)) :
        (n → LocField w) × (LocField w)ˣ → ℂ) (x (.inl w)) =
      (((hilbertSymbol w δ (locUnit w α) : ℤˣ) : ℤ) : ℂ) *
          ((haarMod K w (locUnit w α) : ℝ) : ℂ) ^ m *
        ((haarMod K w (locUnit w (α * α)) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        (φ (.inl w)).1 (x (.inl w))
    have hloc : locUnit w (α * α) = locUnit w α * locUnit w α := by
      unfold locUnit
      rw [map_mul]
    rw [evalFiniteGL_ratGL_gl2Z]
    refine ((𝒟.fin w).simRepGL_gl2Z_apply (locUnit w α) (φ (.inl w)) (x (.inl w))).trans ?_
    have hinv := hfin w (x (.inl w))
    change (φ (.inl w)).1 _ = (φ (.inl w)).1 _ at hinv
    change _ * (_ * (φ (.inl w)).1 _) = _ * (φ (.inl w)).1 _
    rw [hinv, WeilDatum.chiC, hd.chi w, hd.fin_m w, hloc]
    unfold WeilDatum.simScalar WeilDatum.modC
    rw [hd.fin_m w]
    ring
  · change ((𝒟.real v).simRepGL (realGL K v (ratGL K (gl2Z α))) (φ (.inr v)) :
        (n → ℝ) × ℝˣ → ℂ) (x (.inr v)) =
      ((realEmb K v (α : K) : ℝ) : ℂ) ^ m *
        ((|realEmb K v ((α * α : Kˣ) : K)| ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        (φ (.inr v)).1 (x (.inr v))
    rw [realGL_ratGL_gl2Z]
    refine ((𝒟.real v).simRepGL_gl2Z_apply (realUnit K v α) (φ (.inr v)) (x (.inr v))).trans ?_
    have hinv := hreal v (x (.inr v))
    change (φ (.inr v)).1 _ = (φ (.inr v)).1 _ at hinv
    change _ * (_ * (φ (.inr v)).1 _) = _ * (φ (.inr v)).1 _
    rw [hinv, hd.real_m v]
    unfold RealWeilDatum.simScalar
    rw [hd.real_m v]
    have hval : (((realUnit K v α * realUnit K v α : ℝˣ)) : ℝ) =
        realEmb K v ((α * α : Kˣ) : K) := by
      rw [Units.val_mul, Units.val_mul, map_mul]
      rfl
    rw [hval]
    change ((realEmb K v (α : K) : ℝ) : ℂ) ^ m * _ = _
    ring

end AdelicWeilDatum

/-- The standard function at a finite place is invariant under `(x, u) ↦ (a x, a⁻² u)` for a
unit `a`. -/
lemma stdSim_scale_invariant {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*}
    [Fintype n] (a : (LocField w)ˣ) (ha : Valued.v (a : LocField w) = 1)
    (p : (n → LocField w) × (LocField w)ˣ) :
    (stdSim K w n : (n → LocField w) × (LocField w)ˣ → ℂ)
        (fun i ↦ (a : LocField w) * p.1 i, (a * a)⁻¹ * p.2) =
      (stdSim K w n : (n → LocField w) × (LocField w)ˣ → ℂ) p := by
  classical
  change (if Valued.v ((((a * a)⁻¹ * p.2 : (LocField w)ˣ)) : LocField w) = 1 then
      stdSchwartz K w n (fun i ↦ (a : LocField w) * p.1 i) else 0) =
    (if Valued.v (p.2 : LocField w) = 1 then stdSchwartz K w n p.1 else 0)
  have hv : Valued.v ((((a * a)⁻¹ * p.2 : (LocField w)ˣ)) : LocField w) =
      Valued.v (p.2 : LocField w) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul, map_mul, map_inv₀, map_mul, ha,
      one_mul, inv_one, one_mul]
  have hx : stdSchwartz K w n (fun i ↦ (a : LocField w) * p.1 i) = stdSchwartz K w n p.1 := by
    rw [stdSchwartz_apply, stdSchwartz_apply]
    have hiff : (∀ i, (a : LocField w) * p.1 i ∈ LocInt w) ↔ ∀ i, p.1 i ∈ LocInt w := by
      refine forall_congr' fun i ↦ ?_
      change Valued.v ((a : LocField w) * p.1 i) ≤ 1 ↔ Valued.v (p.1 i) ≤ 1
      rw [map_mul, ha, one_mul]
    simp only [hiff]
  rw [hv, hx]

/-- The standard function at a real place is invariant under `(x, u) ↦ (a x, a⁻² u)`. -/
lemma RealWeilDatum.stdSim_scale_invariant {ι : Type} [Fintype ι] (D : RealWeilDatum ι) (a : ℝˣ)
    (p : (ι → ℝ) × ℝˣ) :
    (D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (fun i ↦ (a : ℝ) * p.1 i, (a * a)⁻¹ * p.2) =
      (D.stdSim : (ι → ℝ) × ℝˣ → ℂ) p := by
  obtain ⟨x, u⟩ := p
  have ha2 : (0 : ℝ) < (a : ℝ) * (a : ℝ) := mul_self_pos.2 a.ne_zero
  have hval : ((((a * a)⁻¹ * u : ℝˣ)) : ℝ) = ((a : ℝ) * (a : ℝ))⁻¹ * (u : ℝ) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mul]
  change (if 0 < ((((a * a)⁻¹ * u : ℝˣ)) : ℝ) then
      (D.stdSlice ((a * a)⁻¹ * u) : (ι → ℝ) → ℂ) (fun i ↦ (a : ℝ) * x i) else 0) =
    (if 0 < (u : ℝ) then (D.stdSlice u : (ι → ℝ) → ℂ) x else 0)
  have hsign : 0 < ((((a * a)⁻¹ * u : ℝˣ)) : ℝ) ↔ 0 < (u : ℝ) := by
    rw [hval]
    exact mul_pos_iff_of_pos_left (inv_pos.2 ha2)
  have hq : D.q (fun i ↦ (a : ℝ) * x i) = (a : ℝ) * (a : ℝ) * D.q x := by
    unfold RealWeilDatum.q
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hslice : (D.stdSlice ((a * a)⁻¹ * u) : (ι → ℝ) → ℂ) (fun i ↦ (a : ℝ) * x i) =
      (D.stdSlice u : (ι → ℝ) → ℂ) x := by
    rw [RealWeilDatum.stdSlice_eq_gvec, RealWeilDatum.stdSlice_eq_gvec]
    change D.gauss _ _ = D.gauss _ _
    unfold RealWeilDatum.gauss
    rw [hq]
    have habs : (((absU ((a * a)⁻¹ * u) : ℝˣ)) : ℝ) = ((a : ℝ) * (a : ℝ))⁻¹ * |(u : ℝ)| := by
      change |((((a * a)⁻¹ * u : ℝˣ)) : ℝ)| = _
      rw [hval, abs_mul, abs_of_pos (inv_pos.2 ha2)]
    have habs' : ((absU u : ℝˣ) : ℝ) = |(u : ℝ)| := rfl
    rw [habs, habs']
    congr 1
    have hne : (((a : ℝ) * (a : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha2.ne'
    push_cast at hne ⊢
    field_simp
  simp only [hsign, hslice]

section Criterion

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K] [Algebra K Ω]

omit [NumberField.IsTotallyReal K] [Algebra K Ω] in
/-- A unit of `𝓞 K` has valuation `1` at every finite place. -/
lemma valued_unit_eq_one (w : FinPlace K) (e : (𝓞 K)ˣ) :
    Valued.v ((locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) : (LocField w)ˣ) :
      LocField w) = 1 := by
  have h : ∀ r : 𝓞 K, Valued.v (algebraMap K (LocField w) (algebraMap (𝓞 K) K r)) ≤ 1 := fun r ↦ by
    have h1 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (algebraMap (𝓞 K) K r)
    exact h1 ▸ w.valuation_le_one r
  have h1 := h (e : 𝓞 K)
  have h2 := h ((e⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  have hmul : Valued.v (algebraMap K (LocField w) (algebraMap (𝓞 K) K (e : 𝓞 K))) *
      Valued.v (algebraMap K (LocField w) (algebraMap (𝓞 K) K ((e⁻¹ : (𝓞 K)ˣ) : 𝓞 K))) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := hmul.symm
    _ ≤ _ := mul_le_of_le_one_right' h2

namespace AdelicWeilDatum

variable {n : Type} [Fintype n] {𝒟 : AdelicWeilDatum K n} {m : ℕ} {δ : Kˣ}

/-- **A unit `α` of `𝓞 K` acts trivially through the centre** on a pure tensor that is standard
at the real places and at the finite places outside `S`, and invariant under
`(x, u) ↦ (αx, α⁻²u)` at the places of `S`. -/
theorem weilRep_center_ptVec_of_std (hd : 𝒟.HasDisc m δ) (S : Finset (FinPlace K))
    {φ : ∀ v, 𝒟.space v} (hφ : ∀ᶠ v in cofinite, φ v = 𝒟.std v)
    (hstd : ∀ w, w ∉ S → φ (.inl w) = stdSim K w n)
    (hreal : ∀ v, φ (.inr v) = (𝒟.real v).stdSim) (e : (𝓞 K)ˣ)
    (hS : ∀ w ∈ S, ∀ p : (n → LocField w) × (LocField w)ˣ,
      (φ (.inl w)).1
          (fun i ↦ (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) : LocField w) * p.1 i,
            (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) *
              locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))⁻¹ * p.2) =
        (φ (.inl w)).1 p) :
    𝒟.weilRep (ratGL K (gl2Z (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))) (ptVec hφ) =
      ptVec hφ := by
  classical
  refine weilRep_ratGL_gl2Z_ptVec hd _ hφ (fun w p ↦ ?_) fun v p ↦ ?_
  · by_cases hw : w ∈ S
    · exact hS w hw p
    · rw [hstd w hw]
      exact stdSim_scale_invariant _ (valued_unit_eq_one w e) p
  · rw [hreal v]
    exact (𝒟.real v).stdSim_scale_invariant _ p

end AdelicWeilDatum

namespace PseudoThetaDatum

variable (A : PseudoThetaDatum K)

/-- **The hypothesis `center` of `Admissible` from the pointwise invariance of the extensions**
under `(x, u) ↦ (αx, α⁻²u)`, `α ∈ μ`. -/
theorem center_of_invariant {m : ℕ} {δ : Kˣ} (hd : A.𝒟₁.HasDisc m δ)
    (h : ∀ e ∈ A.μ, ∀ w ∈ A.S, ∀ p : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ,
      (A.ext w : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ)
          (fun i ↦ (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) : LocField w) * p.1 i,
            (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) *
              locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))⁻¹ * p.2) =
        (A.ext w : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ → ℂ) p) :
    ∀ e ∈ A.μ, A.𝒟₁.weilRep
      (ratGL K (gl2Z (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))) A.Φ₁ = A.Φ₁ := fun e he ↦
  AdelicWeilDatum.weilRep_center_ptVec_of_std hd A.S A.eventually_loc₁
    (fun _ hw ↦ A.loc₁_inl_of_notMem hw) (fun _ ↦ rfl) e fun w hw p ↦ by
      rw [A.loc₁_inl_of_mem hw]
      exact h e he w hw p

/-- The hypothesis `center₀` of `Admissible` from the pointwise invariance of the extensions on
`V₀`. -/
theorem center₀_of_invariant {m : ℕ} {δ : Kˣ} (hd : A.𝒟a.HasDisc m δ)
    (h : ∀ e ∈ A.μ, ∀ w ∈ A.S, ∀ p : (A.a → LocField w) × (LocField w)ˣ,
      (A.ext₀ w : (A.a → LocField w) × (LocField w)ˣ → ℂ)
          (fun i ↦ (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) : LocField w) * p.1 i,
            (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) *
              locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))⁻¹ * p.2) =
        (A.ext₀ w : (A.a → LocField w) × (LocField w)ˣ → ℂ) p) :
    ∀ e ∈ A.μ, A.𝒟a.weilRep
      (ratGL K (gl2Z (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))) A.Φ₀ = A.Φ₀ := fun e he ↦
  AdelicWeilDatum.weilRep_center_ptVec_of_std hd A.S A.eventually_loc₀
    (fun _ hw ↦ A.loc₀_inl_of_notMem hw) (fun _ ↦ rfl) e fun w hw p ↦ by
      rw [A.loc₀_inl_of_mem hw]
      exact h e he w hw p

end PseudoThetaDatum

end Criterion

end ERH.Colmez
