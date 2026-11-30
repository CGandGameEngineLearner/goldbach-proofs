import New.Colmez.ThetaCentral

/-!
# A pseudo-theta series does not depend on the representatives of `u ∈ μ² \ K^×`

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.1–6.2: the sums over `u ∈ μ² \ K^×` are
"well-defined since `φ(αx, α⁻²u) = φ(x, u)` for `α ∈ μ`".

* `WeilDatum.simRepGL_scale_invariant`, `RealWeilDatum.simRepGL_scale_invariant`: if `Φ` is
  invariant under `(x, u) ↦ (a x, a⁻² u)` then so is `r(g) Φ` for every `g` (the centre commutes
  with `g`);
* `PseudoThetaDatum.term_scale_invariant`: a term of a pseudo-theta series is invariant under
  `(x, u) ↦ (αx, α⁻²u)`, `α` a unit of `𝓞 K`, if the coefficients at the places of `S` are;
* **`PseudoThetaDatum.series_eq_of_section`**: the series can be computed with any choice of
  representatives of `K^× ⧸ μ²`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain Matrix Filter RestrictedTensor Complex Function

/-- The central element `a · 1` commutes with `GL₂(F)`. -/
lemma gl2Z_mul_comm {F : Type*} [Field F] (a : Fˣ) (g : GL (Fin 2) F) :
    gl2Z a * g = g * gl2Z a := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, gl2Z_val]
  exact (Matrix.scalar_commute _ (fun r' ↦ Commute.all _ r') g.1).eq

namespace WeilDatum

variable {K : Type*} [Field K] [NumberField K] {w : FinPlace K} {n : Type*} [Fintype n]
  (D : WeilDatum K w n)

/-- **If `Φ` is invariant under `(x, u) ↦ (a x, a⁻² u)`, so is `r(g) Φ`** (finite place). -/
theorem simRepGL_scale_invariant (a : (LocField w)ˣ) (Φ : simSpace K w n)
    (hΦ : ∀ p : (n → LocField w) × (LocField w)ˣ,
      (Φ : (n → LocField w) × (LocField w)ˣ → ℂ)
          (fun i ↦ (a : LocField w) * p.1 i, (a * a)⁻¹ * p.2) =
        (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p)
    (g : GL (Fin 2) (LocField w)) (p : (n → LocField w) × (LocField w)ˣ) :
    (D.simRepGL g Φ : (n → LocField w) × (LocField w)ˣ → ℂ)
        (fun i ↦ (a : LocField w) * p.1 i, (a * a)⁻¹ * p.2) =
      (D.simRepGL g Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p := by
  set c : ℂ := D.chiC a * modC (K := K) a ^ D.m * D.simScalar (a * a) with hc
  have hc0 : c ≠ 0 := by
    have h1 : D.chiC a ≠ 0 := by
      unfold chiC
      rcases Int.units_eq_one_or (D.χ a) with h | h <;> rw [h] <;> simp
    have h2 : modC (K := K) a ≠ 0 := by
      unfold modC
      exact_mod_cast (haarMod_pos K w a).ne'
    have h3 : D.simScalar (a * a) ≠ 0 := by
      unfold simScalar
      exact_mod_cast (Real.rpow_pos_of_pos (haarMod_pos K w (a * a)) _).ne'
    exact mul_ne_zero (mul_ne_zero h1 (pow_ne_zero _ h2)) h3
  have hz : D.simRepGL (gl2Z a) Φ = c • Φ := by
    refine Subtype.ext (funext fun q ↦ ?_)
    rw [simRepGL_gl2Z_apply, hΦ q]
    change _ = c * (Φ : (n → LocField w) × (LocField w)ˣ → ℂ) q
    rw [hc]
    ring
  have h1 : D.simRepGL (gl2Z a) (D.simRepGL g Φ) = c • D.simRepGL g Φ := by
    rw [← mul_apply_eq_comp, ← map_mul, gl2Z_mul_comm, map_mul, mul_apply_eq_comp, hz, map_smul]
  have h2 := congrArg (fun Ψ : simSpace K w n ↦
    (Ψ : (n → LocField w) × (LocField w)ˣ → ℂ) p) h1
  rw [simRepGL_gl2Z_apply] at h2
  change _ = c * (D.simRepGL g Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p at h2
  have h3 : c * (D.simRepGL g Φ : (n → LocField w) × (LocField w)ˣ → ℂ)
      (fun i ↦ (a : LocField w) * p.1 i, (a * a)⁻¹ * p.2) =
      c * (D.simRepGL g Φ : (n → LocField w) × (LocField w)ˣ → ℂ) p := by
    rw [← h2, hc]
    ring
  exact mul_left_cancel₀ hc0 h3

end WeilDatum

namespace RealWeilDatum

variable {ι : Type*} [Fintype ι] (D : RealWeilDatum ι)

/-- **If `Φ` is invariant under `(x, u) ↦ (a x, a⁻² u)`, so is `r(g) Φ`** (real place). -/
theorem simRepGL_scale_invariant (a : ℝˣ) (Φ : D.simSpace)
    (hΦ : ∀ p : (ι → ℝ) × ℝˣ,
      (Φ : (ι → ℝ) × ℝˣ → ℂ) (fun i ↦ (a : ℝ) * p.1 i, (a * a)⁻¹ * p.2) =
        (Φ : (ι → ℝ) × ℝˣ → ℂ) p)
    (g : GL (Fin 2) ℝ) (p : (ι → ℝ) × ℝˣ) :
    (D.simRepGL g Φ : (ι → ℝ) × ℝˣ → ℂ) (fun i ↦ (a : ℝ) * p.1 i, (a * a)⁻¹ * p.2) =
      (D.simRepGL g Φ : (ι → ℝ) × ℝˣ → ℂ) p := by
  set c : ℂ := (((a : ℝ) : ℂ)) ^ D.m * D.simScalar (a * a) with hc
  have hc0 : c ≠ 0 := by
    have h2 : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast a.ne_zero
    have h3 : D.simScalar (a * a) ≠ 0 := by
      unfold simScalar
      exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.2 (a * a).ne_zero) _).ne'
    exact mul_ne_zero (pow_ne_zero _ h2) h3
  have hz : D.simRepGL (gl2Z a) Φ = c • Φ := by
    refine Subtype.ext (funext fun q ↦ ?_)
    rw [simRepGL_gl2Z_apply, hΦ q]
    change _ = c * (Φ : (ι → ℝ) × ℝˣ → ℂ) q
    rw [hc]
    ring
  have h1 : D.simRepGL (gl2Z a) (D.simRepGL g Φ) = c • D.simRepGL g Φ := by
    rw [← mul_apply_eq_comp, ← map_mul, gl2Z_mul_comm, map_mul, mul_apply_eq_comp, hz, map_smul]
  have h2 := congrArg (fun Ψ : D.simSpace ↦ (Ψ : (ι → ℝ) × ℝˣ → ℂ) p) h1
  rw [simRepGL_gl2Z_apply] at h2
  change _ = c * (D.simRepGL g Φ : (ι → ℝ) × ℝˣ → ℂ) p at h2
  have h3 : c * (D.simRepGL g Φ : (ι → ℝ) × ℝˣ → ℂ)
      (fun i ↦ (a : ℝ) * p.1 i, (a * a)⁻¹ * p.2) =
      c * (D.simRepGL g Φ : (ι → ℝ) × ℝˣ → ℂ) p := by
    rw [← h2, hc]
    ring
  exact mul_left_cancel₀ hc0 h3

end RealWeilDatum

namespace PseudoThetaDatum

variable {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
  (A : PseudoThetaDatum K)

omit [NumberField.IsTotallyReal K] in
lemma locUnit_scale (w : FinPlace K) (α u : Kˣ) :
    locUnit w ((α * α)⁻¹ * u) = (locUnit w α * locUnit w α)⁻¹ * locUnit w u := by
  unfold locUnit
  rw [map_mul, map_inv, map_mul]

omit [NumberField.IsTotallyReal K] in
lemma sumElim_scale {F : Type*} [Field F] {ι₁ ι₂ : Type*} (c : F) (y : ι₁ → F) :
    (Sum.elim (fun i ↦ c * y i) 0 : ι₁ ⊕ ι₂ → F) = fun k ↦ c * (Sum.elim y 0 : ι₁ ⊕ ι₂ → F) k := by
  funext k
  rcases k with i | j
  · rfl
  · simp

open scoped Classical in
/-- The factor at a finite place of a term is invariant under `(x, u) ↦ (αx, α⁻²u)`. -/
lemma termFactor_scale_inl (α : Kˣ) (w : FinPlace K)
    (hα : w ∉ A.S → Valued.v ((locUnit w α : (LocField w)ˣ) : LocField w) = 1)
    (hcoef : w ∈ A.S → ∀ (κ : GL (Fin 2) (LocField w))
      (p : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ),
      A.coef w κ (fun i ↦ (locUnit w α : LocField w) * p.1 i,
          (locUnit w α * locUnit w α)⁻¹ * p.2) = A.coef w κ p)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ) :
    A.termFactor g (fun i ↦ (α : K) * x i) ((α * α)⁻¹ * u) (.inl w) =
      A.termFactor g x u (.inl w) := by
  have hx : (fun i ↦ algebraMap K (LocField w) ((α : K) * x i)) =
      fun i ↦ (locUnit w α : LocField w) * algebraMap K (LocField w) (x i) := by
    funext i
    rw [map_mul]
    rfl
  by_cases hw : w ∈ A.S
  · have h1 : A.termFactor g (fun i ↦ (α : K) * x i) ((α * α)⁻¹ * u) (.inl w) =
        A.coef w (evalFiniteGL K w g)
          ((fun i ↦ algebraMap K (LocField w) ((α : K) * x i)), locUnit w ((α * α)⁻¹ * u)) :=
      ite_eq_left hw
    have h2 : A.termFactor g x u (.inl w) = A.coef w (evalFiniteGL K w g)
        ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u) := ite_eq_left hw
    rw [h1, h2, hx, locUnit_scale]
    exact hcoef hw _ ((fun i ↦ algebraMap K (LocField w) (x i)), locUnit w u)
  · have h1 : A.termFactor g (fun i ↦ (α : K) * x i) ((α * α)⁻¹ * u) (.inl w) =
        (((A.𝒟₁.fin w).sum (A.𝒟c.fin w) (A.hdc w)).simRepGL (evalFiniteGL K w g)
          (stdSim K w ((A.a ⊕ A.b) ⊕ A.c)) :
            ((A.a ⊕ A.b) ⊕ A.c → LocField w) × (LocField w)ˣ → ℂ)
          (Sum.elim (fun i ↦ algebraMap K (LocField w) ((α : K) * x i)) 0,
            locUnit w ((α * α)⁻¹ * u)) := ite_eq_right hw
    have h2 : A.termFactor g x u (.inl w) =
        (((A.𝒟₁.fin w).sum (A.𝒟c.fin w) (A.hdc w)).simRepGL (evalFiniteGL K w g)
          (stdSim K w ((A.a ⊕ A.b) ⊕ A.c)) :
            ((A.a ⊕ A.b) ⊕ A.c → LocField w) × (LocField w)ˣ → ℂ)
          (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u) :=
      ite_eq_right hw
    rw [h1, h2, hx, locUnit_scale, sumElim_scale]
    exact WeilDatum.simRepGL_scale_invariant _ (locUnit w α) _
      (stdSim_scale_invariant _ (hα hw)) (evalFiniteGL K w g)
      (Sum.elim (fun i ↦ algebraMap K (LocField w) (x i)) 0, locUnit w u)

/-- The factor at a real place of a term is invariant under `(x, u) ↦ (αx, α⁻²u)`. -/
lemma termFactor_scale_inr (α : Kˣ) (v : InfinitePlace K)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ) :
    A.termFactor g (fun i ↦ (α : K) * x i) ((α * α)⁻¹ * u) (.inr v) =
      A.termFactor g x u (.inr v) := by
  have hx : (fun i ↦ realEmb K v ((α : K) * x i)) =
      fun i ↦ (realUnit K v α : ℝ) * realEmb K v (x i) := by
    funext i
    rw [map_mul]
    rfl
  have hu : Units.map (realEmb K v).toMonoidHom ((α * α)⁻¹ * u) =
      (realUnit K v α * realUnit K v α)⁻¹ * Units.map (realEmb K v).toMonoidHom u := by
    unfold realUnit
    rw [map_mul, map_inv, map_mul]
  have h1 : A.termFactor g (fun i ↦ (α : K) * x i) ((α * α)⁻¹ * u) (.inr v) =
      (((A.𝒟₁.real v).sum (A.𝒟c.real v)).simRepGL (realGL K v g)
        ((A.𝒟₁.real v).sum (A.𝒟c.real v)).stdSim : ((A.a ⊕ A.b) ⊕ A.c → ℝ) × ℝˣ → ℂ)
        (Sum.elim (fun i ↦ realEmb K v ((α : K) * x i)) 0,
          Units.map (realEmb K v).toMonoidHom ((α * α)⁻¹ * u)) := rfl
  have h2 : A.termFactor g x u (.inr v) =
      (((A.𝒟₁.real v).sum (A.𝒟c.real v)).simRepGL (realGL K v g)
        ((A.𝒟₁.real v).sum (A.𝒟c.real v)).stdSim : ((A.a ⊕ A.b) ⊕ A.c → ℝ) × ℝˣ → ℂ)
        (Sum.elim (fun i ↦ realEmb K v (x i)) 0, Units.map (realEmb K v).toMonoidHom u) := rfl
  rw [h1, h2, hx, hu, sumElim_scale]
  exact RealWeilDatum.simRepGL_scale_invariant _ (realUnit K v α) _
    (RealWeilDatum.stdSim_scale_invariant _ _) (realGL K v g)
    (Sum.elim (fun i ↦ realEmb K v (x i)) 0, Units.map (realEmb K v).toMonoidHom u)

/-- **A term of a pseudo-theta series is invariant under `(x, u) ↦ (αx, α⁻²u)`** for `α ∈ K^×`
that is a unit at the finite places outside `S`, if the coefficients at the places of `S` are. -/
theorem term_scale_invariant' (α : Kˣ)
    (hα : ∀ w, w ∉ A.S → Valued.v ((locUnit w α : (LocField w)ˣ) : LocField w) = 1)
    (hcoef : ∀ w ∈ A.S, ∀ (κ : GL (Fin 2) (LocField w))
      (p : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ),
      A.coef w κ (fun i ↦ (locUnit w α : LocField w) * p.1 i,
          (locUnit w α * locUnit w α)⁻¹ * p.2) = A.coef w κ p)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ) :
    A.term g (fun i ↦ (α : K) * x i) ((α * α)⁻¹ * u) = A.term g x u := by
  have h : A.termFactor g (fun i ↦ (α : K) * x i) ((α * α)⁻¹ * u) = A.termFactor g x u := by
    funext v
    rcases v with w | v
    · exact A.termFactor_scale_inl α w (hα w) (hcoef w) g x u
    · exact A.termFactor_scale_inr α v g x u
  unfold term
  rw [h]

/-- **A term of a pseudo-theta series is invariant under `(x, u) ↦ (αx, α⁻²u)`** for a unit `α`
of `𝓞 K`, if the coefficients at the places of `S` are. -/
theorem term_scale_invariant (e : (𝓞 K)ˣ)
    (hcoef : ∀ w ∈ A.S, ∀ (κ : GL (Fin 2) (LocField w))
      (p : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ),
      A.coef w κ
          (fun i ↦ (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) : LocField w) * p.1 i,
            (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) *
              locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))⁻¹ * p.2) =
        A.coef w κ p)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ) :
    A.term g (fun i ↦ ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e : Kˣ) : K) * x i)
        ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e *
          Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e)⁻¹ * u) =
      A.term g x u :=
  A.term_scale_invariant' _ (fun w _ ↦ valued_unit_eq_one w e) hcoef g x u

/-- Scaling by `α ∈ K^×` on the points of `V₁ - V₀`. -/
def ptsScale (α : Kˣ) : A.Pts ≃ A.Pts where
  toFun x := ⟨fun i ↦ (α : K) * x.1 i, fun ht ↦ by
    obtain ⟨j, hj⟩ := x.2 ht
    exact ⟨j, mul_ne_zero α.ne_zero hj⟩⟩
  invFun x := ⟨fun i ↦ ((α⁻¹ : Kˣ) : K) * x.1 i, fun ht ↦ by
    obtain ⟨j, hj⟩ := x.2 ht
    exact ⟨j, mul_ne_zero (α⁻¹).ne_zero hj⟩⟩
  left_inv x := by
    refine Subtype.ext (funext fun i ↦ ?_)
    change ((α⁻¹ : Kˣ) : K) * ((α : K) * x.1 i) = x.1 i
    rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by
    refine Subtype.ext (funext fun i ↦ ?_)
    change (α : K) * (((α⁻¹ : Kˣ) : K) * x.1 i) = x.1 i
    rw [← mul_assoc, Units.mul_inv, one_mul]

/-- The sum over `x ∈ V₁ - V₀` of the terms depends on `u` only modulo `μ²`, if the terms are
invariant under `(x, u) ↦ (αx, α⁻²u)`, `α ∈ μ`. -/
theorem tsum_term_congr_class
    (hinv : ∀ e ∈ A.μ, ∀ (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ),
      A.term g (fun i ↦ ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e : Kˣ) : K) * x i)
          ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e *
            Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e)⁻¹ * u) =
        A.term g x u)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) {u u' : Kˣ}
    (h : (QuotientGroup.mk u : Kˣ ⧸ unitSquares K A.μ) = QuotientGroup.mk u') :
    ∑' x : A.Pts, A.term g x.1 u = ∑' x : A.Pts, A.term g x.1 u' := by
  rw [QuotientGroup.eq] at h
  obtain ⟨_, ⟨e, he, rfl⟩, hsq⟩ := h
  set α : Kˣ := Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e with hα
  have hu' : u' = α * α * u := by
    have h2 : α ^ 2 = u⁻¹ * u' := hsq
    rw [← pow_two, h2, mul_comm]
    exact (mul_inv_cancel_left u u').symm
  have h1 : ∀ x : A.Pts, A.term g x.1 u' = A.term g (A.ptsScale α x).1 u := by
    intro x
    have h3 := hinv e he g x.1 (α * α * u)
    rw [inv_mul_cancel_left] at h3
    rw [hu', ← h3]
    rfl
  rw [tsum_congr h1]
  exact ((A.ptsScale α).tsum_eq fun x : A.Pts ↦ A.term g x.1 u).symm

/-- **A pseudo-theta series can be computed with any representatives of `K^× ⧸ μ²`**, if its
terms are invariant under `(x, u) ↦ (αx, α⁻²u)`, `α ∈ μ`. -/
theorem series_eq_of_section
    (hinv : ∀ e ∈ A.μ, ∀ (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) (x : A.a ⊕ A.b → K) (u : Kˣ),
      A.term g (fun i ↦ ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e : Kˣ) : K) * x i)
          ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e *
            Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e)⁻¹ * u) =
        A.term g x u)
    (σ : Kˣ ⧸ unitSquares K A.μ → Kˣ)
    (hσ : ∀ q, (QuotientGroup.mk (σ q) : Kˣ ⧸ unitSquares K A.μ) = q)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    A.series g = ∑' q : Kˣ ⧸ unitSquares K A.μ, ∑' x : A.Pts, A.term g x.1 (σ q) :=
  tsum_congr fun q ↦ A.tsum_term_congr_class hinv g (by rw [QuotientGroup.out_eq', hσ])

/-- **A pseudo-theta series whose coefficients at the places of `S` are invariant under
`(x, u) ↦ (αx, α⁻²u)`, `α ∈ μ`, can be computed with any representatives of `K^× ⧸ μ²`.** -/
theorem series_eq_of_section_of_coef
    (hcoef : ∀ e ∈ A.μ, ∀ w ∈ A.S, ∀ (κ : GL (Fin 2) (LocField w))
      (p : (A.a ⊕ A.b → LocField w) × (LocField w)ˣ),
      A.coef w κ
          (fun i ↦ (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) : LocField w) * p.1 i,
            (locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e) *
              locUnit w (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) e))⁻¹ * p.2) =
        A.coef w κ p)
    (σ : Kˣ ⧸ unitSquares K A.μ → Kˣ)
    (hσ : ∀ q, (QuotientGroup.mk (σ q) : Kˣ ⧸ unitSquares K A.μ) = q)
    (g : GL (Fin 2) (AdeleRing (𝓞 K) K)) :
    A.series g = ∑' q : Kˣ ⧸ unitSquares K A.μ, ∑' x : A.Pts, A.term g x.1 (σ q) :=
  A.series_eq_of_section (fun e he g x u ↦ A.term_scale_invariant e (hcoef e he) g x u) σ hσ g

end PseudoThetaDatum

end ERH.Colmez
