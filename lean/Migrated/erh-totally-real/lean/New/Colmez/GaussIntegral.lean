import New.Colmez.SchwartzSpace
import New.Colmez.StandardInvariance

/-!
# Gauss integrals over lattices of a local field

For a number field `K`, a finite place `w`, the local additive character `ψ_w` with values in
`ℂ` (`localAddCharC`) and the Haar measure of `K_w` with `vol(O_w) = 1`:

* `gaussInt K w s c = ∫_{c O_w} ψ_w(s x²) dx`, the Gauss integral of the character of second
  degree `x ↦ ψ_w(s x²)` over the lattice `c O_w`;
* `gaussInt_mul_conj`: if `d` generates the dual lattice of `O_w` and `c` is large for `s`
  (`d / (4 s c²) ∈ O_w`), then `|gaussInt s c|² = haarMod c · haarMod (d / (2 s c))`
  (`= haarMod d / haarMod (2 s)`, independent of `c`);
* `gaussInt_eq_of_large`: for such `c`, `gaussInt s c' = gaussInt s c` for every lattice
  `c' O_w ⊇ c O_w` (the Gauss integrals stabilise).

This is the first step towards the Weil index `γ(s)` of the quadratic form `s x²` (Weil, *Sur
certains groupes d'opérateurs unitaires*, n° 14; the constant `γ(V, u)` of Yuan–Zhang–Zhang
§2.1.3 in `r(w) φ = γ φ̂`), for a diagonal quadratic form one variable at a time.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

lemma continuous_localAddCharC : Continuous (localAddCharC K w) := by
  have h : Continuous fun x : LocField w ↦ ((localAddChar K w x : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_localAddChar K w)
  exact h

@[simp]
lemma norm_localAddCharC (x : LocField w) : ‖localAddCharC K w x‖ = 1 := by
  rw [localAddCharC_apply]
  exact Circle.norm_coe _

lemma localAddCharC_neg (x : LocField w) :
    localAddCharC K w (-x) = conj (localAddCharC K w x) := by
  rw [localAddCharC_apply, localAddCharC_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- The lattice `c O_w`. -/
abbrev lattice (c : (LocField w)ˣ) : Set (LocField w) := latticeCoset K w 0 c

variable {K w} in
lemma mem_lattice {c : (LocField w)ˣ} {x : LocField w} :
    x ∈ lattice K w c ↔ ((c⁻¹ : (LocField w)ˣ) : LocField w) * x ∈ LocInt w := by
  rw [mem_latticeCoset, sub_zero]

variable {K w} in
lemma add_mem_lattice_iff {c : (LocField w)ˣ} {u y : LocField w} (hy : y ∈ lattice K w c) :
    u + y ∈ lattice K w c ↔ u ∈ lattice K w c := by
  rw [mem_lattice, mem_lattice, mul_add]
  constructor
  · intro h
    simpa using sub_mem h (mem_lattice.1 hy)
  · intro h
    exact add_mem h (mem_lattice.1 hy)

/-- The integral of `ψ_w(a y)` over the lattice `c O_w`. -/
lemma integral_lattice_localAddCharC (a : LocField w) (c : (LocField w)ˣ)
    [Decidable (∀ y ∈ LocInt w, localAddChar K w (a * (c : LocField w) * y) = 1)] :
    ∫ y in lattice K w c, localAddCharC K w (a * y) = (haarMod K w c : ℝ) *
      if ∀ y ∈ LocInt w, localAddChar K w (a * (c : LocField w) * y) = 1 then 1 else 0 := by
  have h := integral_latticeCoset_localAddChar K w a 0 c
  simp only [mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul] at h
  exact h

/-- The volume of the lattice `c O_w`, as an integral. -/
lemma integral_lattice_one (c : (LocField w)ˣ) :
    ∫ _y in lattice K w c, (1 : ℂ) = (haarMod K w c : ℝ) := by
  classical
  have h := integral_lattice_localAddCharC K w 0 c
  simp only [zero_mul, AddChar.map_zero_eq_one, implies_true, ite_true, mul_one] at h
  exact h

/-- The Gauss integral `∫_{c O_w} ψ_w(s x²) dx`. -/
def gaussInt (s c : (LocField w)ˣ) : ℂ :=
  ∫ x in lattice K w c, localAddCharC K w ((s : LocField w) * x * x)

variable {K w} in
/-- `ψ_w` is trivial on `d O_w` for a generator `d` of the dual lattice. -/
lemma localAddCharC_dualGen_mul {d : (LocField w)ˣ} (hd : IsDualGen K w d) {y : LocField w}
    (hy : y ∈ LocInt w) : localAddCharC K w ((d : LocField w) * y) = 1 := by
  have h1 : ((d⁻¹ : (LocField w)ˣ) : LocField w) * (d : LocField w) ∈ LocInt w := by
    rw [Units.inv_mul]
    exact one_mem _
  rw [localAddCharC_apply, ((hd (d : LocField w)).2 h1) y hy]
  rfl

variable {K w} in
/-- For `c` large for `s`, the dual lattice `(d / (2 s c)) O_w` of `c O_w` lies in `c O_w`. -/
lemma mem_lattice_of_mem_dual {d s c two : (LocField w)ˣ} (h2 : (two : LocField w) = 2)
    (hlarge : ((d * (two * two * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w)
    {u : LocField w} (hu' : u ∈ lattice K w ((two * s * c)⁻¹ * d)) : u ∈ lattice K w c := by
  have h2mem : (two : LocField w) ∈ LocInt w := by
    rw [h2, ← one_add_one_eq_two]
    exact add_mem (one_mem _) (one_mem _)
  have ho : ((d⁻¹ : (LocField w)ˣ) : LocField w) * ((two : LocField w) * s * c * u) ∈
      LocInt w := by
    have := mem_lattice.1 hu'
    simpa only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc] using this
  have hd0 : (d : LocField w) ≠ 0 := d.ne_zero
  have hs0 : (s : LocField w) ≠ 0 := s.ne_zero
  have hc0 : (c : LocField w) ≠ 0 := c.ne_zero
  have ht0 : (two : LocField w) ≠ 0 := two.ne_zero
  rw [mem_lattice]
  have h1 : ((c⁻¹ : (LocField w)ˣ) : LocField w) * u =
      ((d * (two * two * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) * two *
        (((d⁻¹ : (LocField w)ˣ) : LocField w) * ((two : LocField w) * s * c * u)) := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  rw [h1]
  exact mul_mem (mul_mem hlarge h2mem) ho

variable {K w} in
/-- For `c` large for `s`, the character `ψ_w(s x²)` is trivial on the dual lattice of
`c O_w`. -/
lemma localAddCharC_sq_eq_one_of_mem_dual {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    {s c two : (LocField w)ˣ}
    (hlarge : ((d * (two * two * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w)
    {u : LocField w} (hu' : u ∈ lattice K w ((two * s * c)⁻¹ * d)) :
    localAddCharC K w ((s : LocField w) * u * u) = 1 := by
  have ho : ((d⁻¹ : (LocField w)ˣ) : LocField w) * ((two : LocField w) * s * c * u) ∈
      LocInt w := by
    have := mem_lattice.1 hu'
    simpa only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc] using this
  have hd0 : (d : LocField w) ≠ 0 := d.ne_zero
  have hs0 : (s : LocField w) ≠ 0 := s.ne_zero
  have hc0 : (c : LocField w) ≠ 0 := c.ne_zero
  have ht0 : (two : LocField w) ≠ 0 := two.ne_zero
  have h1 : (s : LocField w) * u * u = (d : LocField w) *
      (((d * (two * two * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) *
        (((d⁻¹ : (LocField w)ˣ) : LocField w) * ((two : LocField w) * s * c * u)) *
        (((d⁻¹ : (LocField w)ˣ) : LocField w) * ((two : LocField w) * s * c * u))) := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  rw [h1]
  exact localAddCharC_dualGen_mul hd (mul_mem (mul_mem hlarge ho) ho)

variable {K w} in
/-- Membership in the dual lattice `(d / (2 s c)) O_w` of `c O_w` for the pairing
`ψ_w(2 s x y)`. -/
lemma forall_localAddChar_eq_one_iff_mem_dual {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (s c two : (LocField w)ˣ) (u : LocField w) :
    (∀ y ∈ LocInt w,
        localAddChar K w ((two : LocField w) * s * u * (c : LocField w) * y) = 1) ↔
      u ∈ lattice K w ((two * s * c)⁻¹ * d) := by
  rw [hd, mem_lattice]
  have h1 : ((d⁻¹ : (LocField w)ˣ) : LocField w) * ((two : LocField w) * s * u * c) =
      ((((two * s * c)⁻¹ * d)⁻¹ : (LocField w)ˣ) : LocField w) * u := by
    simp only [mul_inv_rev, inv_inv, Units.val_mul]
    ring
  rw [h1]

variable {K w} in
/-- **The absolute value of a Gauss integral.** If `d` generates the dual lattice of `O_w` and
`d / (4 s c²)` is integral, then `|∫_{c O_w} ψ_w(s x²) dx|² = vol(c O_w) · vol((d / (2 s c)) O_w)`. -/
theorem gaussInt_mul_conj {d : (LocField w)ˣ} (hd : IsDualGen K w d) (s c two : (LocField w)ˣ)
    (h2 : (two : LocField w) = 2)
    (hlarge : ((d * (two * two * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w) :
    gaussInt K w s c * conj (gaussInt K w s c) =
      (haarMod K w c : ℝ) * (haarMod K w ((two * s * c)⁻¹ * d) : ℝ) := by
  classical
  have hmL : MeasurableSet (lattice K w c) := measurableSet_latticeCoset K w 0 c
  have hmL' : MeasurableSet (lattice K w ((two * s * c)⁻¹ * d)) :=
    measurableSet_latticeCoset K w 0 _
  let E : LocField w → ℂ := fun u ↦ localAddCharC K w ((s : LocField w) * u * u)
  let G : LocField w × LocField w → ℂ := fun p ↦
    E p.2 * localAddCharC K w ((two : LocField w) * s * p.2 * p.1)
  let F : LocField w → LocField w → ℂ := fun y u ↦
    (lattice K w c ×ˢ lattice K w c).indicator G (y, u)
  have hF_mem {y u : LocField w} (hy : y ∈ lattice K w c) (hu : u ∈ lattice K w c) :
      F y u = E u * localAddCharC K w ((two : LocField w) * s * u * y) :=
    Set.indicator_of_mem (Set.mk_mem_prod hy hu) G
  have hF_not {y u : LocField w} (h : ¬ (y ∈ lattice K w c ∧ u ∈ lattice K w c)) : F y u = 0 :=
    Set.indicator_of_notMem (fun hc ↦ h (Set.mem_prod.1 hc)) G
  -- Step A: the product of the two integrals as a double integral
  have hA : gaussInt K w s c * conj (gaussInt K w s c) = ∫ y, ∫ u, F y u := by
    have h1 : conj (gaussInt K w s c) =
        ∫ y, (lattice K w c).indicator (fun y ↦ conj (E y)) y := by
      rw [integral_indicator hmL, gaussInt, ← integral_conj]
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ lattice K w c
    · have h3 : gaussInt K w s c = ∫ u, (lattice K w c).indicator E (u + y) := by
        rw [integral_add_right_eq_self ((lattice K w c).indicator E) y, integral_indicator hmL]
        rfl
      change gaussInt K w s c * (lattice K w c).indicator (fun y ↦ conj (E y)) y = ∫ u, F y u
      rw [Set.indicator_of_mem hy, h3, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ lattice K w c
      · have hu' : u + y ∈ lattice K w c := (add_mem_lattice_iff hy).2 hu
        change (lattice K w c).indicator E (u + y) * conj (E y) = F y u
        rw [Set.indicator_of_mem hu', hF_mem hy hu]
        simp only [E]
        rw [← localAddCharC_neg, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        rw [h2]
        ring
      · have hu' : u + y ∉ lattice K w c := fun h ↦ hu ((add_mem_lattice_iff hy).1 h)
        change (lattice K w c).indicator E (u + y) * conj (E y) = F y u
        rw [Set.indicator_of_notMem hu', hF_not (fun hc ↦ hu hc.2), zero_mul]
    · change gaussInt K w s c * (lattice K w c).indicator (fun y ↦ conj (E y)) y = ∫ u, F y u
      rw [Set.indicator_of_notMem hy, mul_zero]
      have h0 : ∀ u, F y u = 0 := fun u ↦ hF_not (fun hc ↦ hy hc.1)
      simp only [h0, integral_zero]
  -- Step B: Fubini
  have hG : Continuous G := by
    have h1 : Continuous fun p : LocField w × LocField w ↦ (s : LocField w) * p.2 * p.2 := by
      fun_prop
    have h2' : Continuous fun p : LocField w × LocField w ↦
        (two : LocField w) * s * p.2 * p.1 := by fun_prop
    exact ((continuous_localAddCharC K w).comp h1).mul ((continuous_localAddCharC K w).comp h2')
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Function.uncurry F = (lattice K w c ×ˢ lattice K w c).indicator G :=
      funext fun p ↦ rfl
    rw [h1, integrable_indicator_iff (hmL.prod hmL)]
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hG.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (volume_latticeCoset_lt_top K w 0 c)
        (volume_latticeCoset_lt_top K w 0 c)).ne
    · simp only [G, E, norm_mul, norm_localAddCharC, mul_one, le_refl]
  have hB : ∫ y, ∫ u, F y u = ∫ u, ∫ y, F y u := integral_integral_swap hint
  -- Step C: the inner integral
  have hC (u : LocField w) : ∫ y, F y u =
      (haarMod K w c : ℝ) * (lattice K w ((two * s * c)⁻¹ * d)).indicator (fun _ ↦ (1 : ℂ)) u := by
    have h_iff := forall_localAddChar_eq_one_iff_mem_dual hd s c two u
    by_cases hu' : u ∈ lattice K w ((two * s * c)⁻¹ * d)
    · -- `u` lies in the dual lattice: it lies in the lattice, and the character is trivial at `u`
      have hu : u ∈ lattice K w c := mem_lattice_of_mem_dual h2 hlarge hu'
      have hE : E u = 1 := localAddCharC_sq_eq_one_of_mem_dual hd hlarge hu'
      have h3 : (fun y ↦ F y u) = (lattice K w c).indicator
          fun y ↦ localAddCharC K w ((two : LocField w) * s * u * y) := by
        funext y
        by_cases hy : y ∈ lattice K w c
        · rw [Set.indicator_of_mem hy, hF_mem hy hu, hE, one_mul]
        · rw [Set.indicator_of_notMem hy, hF_not (fun hc ↦ hy hc.1)]
      rw [h3, integral_indicator hmL, integral_lattice_localAddCharC K w _ c,
        ite_eq_left (h_iff.2 hu'), Set.indicator_of_mem hu']
    · have h3 : (fun y ↦ F y u) = fun y ↦ (if u ∈ lattice K w c then E u else 0) *
          (lattice K w c).indicator
            (fun y ↦ localAddCharC K w ((two : LocField w) * s * u * y)) y := by
        funext y
        by_cases hy : y ∈ lattice K w c
        · by_cases hu : u ∈ lattice K w c
          · rw [Set.indicator_of_mem hy, hF_mem hy hu, ite_eq_left hu]
          · rw [hF_not (fun hc ↦ hu hc.2), ite_eq_right hu, zero_mul]
        · rw [Set.indicator_of_notMem hy, hF_not (fun hc ↦ hy hc.1), mul_zero]
      rw [h3, integral_const_mul, integral_indicator hmL,
        integral_lattice_localAddCharC K w _ c, ite_eq_right (fun hc ↦ hu' (h_iff.1 hc)),
        Set.indicator_of_notMem hu', mul_zero, mul_zero]
  -- Step D: the outer integral
  rw [hA, hB]
  simp_rw [hC]
  rw [integral_const_mul, integral_indicator hmL', integral_lattice_one]

variable {K w} in
/-- **Gauss integrals stabilise.** If `d` generates the dual lattice of `O_w` and `c` is large
for `s` (`d / (4 s c²) ∈ O_w`), then the Gauss integral of `ψ_w(s x²)` over every lattice
`c' O_w ⊇ c O_w` equals the one over `c O_w`: the integral over `c' O_w ∖ c O_w` vanishes. -/
theorem gaussInt_eq_of_large {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (s c c' two : (LocField w)ˣ) (h2 : (two : LocField w) = 2)
    (hlarge : ((d * (two * two * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w)
    (hsub : ((c'⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w) :
    gaussInt K w s c' = gaussInt K w s c := by
  classical
  have hmL : MeasurableSet (lattice K w c) := measurableSet_latticeCoset K w 0 c
  have hmL' : MeasurableSet (lattice K w c') := measurableSet_latticeCoset K w 0 c'
  have hmM : MeasurableSet (lattice K w ((two * s * c)⁻¹ * d)) :=
    measurableSet_latticeCoset K w 0 _
  have hLL' : lattice K w c ⊆ lattice K w c' := by
    intro x hx
    rw [mem_lattice] at hx ⊢
    have h1 : ((c'⁻¹ : (LocField w)ˣ) : LocField w) * x =
        ((c'⁻¹ * c : (LocField w)ˣ) : LocField w) *
          (((c⁻¹ : (LocField w)ˣ) : LocField w) * x) := by
      rw [Units.val_mul, mul_assoc, ← mul_assoc (c : LocField w), Units.mul_inv, one_mul]
    rw [h1]
    exact mul_mem hsub hx
  have hML : lattice K w ((two * s * c)⁻¹ * d) ⊆ lattice K w c := fun u hu ↦
    mem_lattice_of_mem_dual h2 hlarge hu
  let E : LocField w → ℂ := fun u ↦ localAddCharC K w ((s : LocField w) * u * u)
  have hEc : Continuous E := (continuous_localAddCharC K w).comp (by fun_prop)
  have hmS : MeasurableSet (lattice K w c' \ lattice K w c) := hmL'.diff hmL
  have hintL' : IntegrableOn E (lattice K w c') :=
    Measure.integrableOn_of_bounded (M := 1) (volume_latticeCoset_lt_top K w 0 c').ne
      hEc.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
        simp only [E, norm_localAddCharC, le_refl])
  have hsplit : gaussInt K w s c' =
      gaussInt K w s c + ∫ x in lattice K w c' \ lattice K w c, E x := by
    have hU : lattice K w c' = lattice K w c ∪ (lattice K w c' \ lattice K w c) :=
      (Set.union_sdiff_cancel hLL').symm
    have h1 := setIntegral_union (μ := volume) (f := E) Set.disjoint_sdiff_right hmS
      (hintL'.mono_set hLL') (hintL'.mono_set Set.sdiff_subset)
    rw [← hU] at h1
    exact h1
  suffices hI : ∫ x in lattice K w c' \ lattice K w c, E x = 0 by rw [hsplit, hI, add_zero]
  let G : LocField w × LocField w → ℂ := fun p ↦
    E p.2 * localAddCharC K w ((two : LocField w) * s * p.2 * p.1)
  let H : LocField w → LocField w → ℂ := fun z x ↦
    (lattice K w ((two * s * c)⁻¹ * d) ×ˢ (lattice K w c' \ lattice K w c)).indicator G (z, x)
  have hH_mem {z x : LocField w} (hz : z ∈ lattice K w ((two * s * c)⁻¹ * d))
      (hx : x ∈ lattice K w c' \ lattice K w c) :
      H z x = E x * localAddCharC K w ((two : LocField w) * s * x * z) :=
    Set.indicator_of_mem (Set.mk_mem_prod hz hx) G
  have hH_not {z x : LocField w} (h : ¬ (z ∈ lattice K w ((two * s * c)⁻¹ * d) ∧
      x ∈ lattice K w c' \ lattice K w c)) : H z x = 0 :=
    Set.indicator_of_notMem (fun hc ↦ h (Set.mem_prod.1 hc)) G
  -- (a) translation by a vector of the dual lattice
  have ha (z : LocField w) (hz : z ∈ lattice K w ((two * s * c)⁻¹ * d)) :
      ∫ x, H z x = ∫ x in lattice K w c' \ lattice K w c, E x := by
    have hzL : z ∈ lattice K w c := hML hz
    have hzL' : z ∈ lattice K w c' := hLL' hzL
    rw [← integral_indicator hmS,
      ← integral_add_right_eq_self ((lattice K w c' \ lattice K w c).indicator E) z]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ lattice K w c' \ lattice K w c
    · have hx' : x + z ∈ lattice K w c' \ lattice K w c :=
        ⟨(add_mem_lattice_iff hzL').2 hx.1, fun h ↦ hx.2 ((add_mem_lattice_iff hzL).1 h)⟩
      change H z x = (lattice K w c' \ lattice K w c).indicator E (x + z)
      rw [hH_mem hz hx, Set.indicator_of_mem hx']
      have hEz := localAddCharC_sq_eq_one_of_mem_dual hd hlarge hz
      simp only [E]
      rw [← AddChar.map_add_eq_mul, ← mul_one (localAddCharC K w _), ← hEz,
        ← AddChar.map_add_eq_mul]
      congr 1
      rw [h2]
      ring
    · have hx' : x + z ∉ lattice K w c' \ lattice K w c := fun h ↦
        hx ⟨(add_mem_lattice_iff hzL').1 h.1, fun h' ↦ h.2 ((add_mem_lattice_iff hzL).2 h')⟩
      change H z x = (lattice K w c' \ lattice K w c).indicator E (x + z)
      rw [hH_not (fun hc ↦ hx hc.2), Set.indicator_of_notMem hx']
  -- (b) the double integral, integrating first over the complement
  have hb : ∫ z, ∫ x, H z x = (∫ x in lattice K w c' \ lattice K w c, E x) *
      (haarMod K w ((two * s * c)⁻¹ * d) : ℝ) := by
    have h1 : ∀ z, ∫ x, H z x = (∫ x in lattice K w c' \ lattice K w c, E x) *
        (lattice K w ((two * s * c)⁻¹ * d)).indicator (fun _ ↦ (1 : ℂ)) z := fun z ↦ by
      by_cases hz : z ∈ lattice K w ((two * s * c)⁻¹ * d)
      · rw [Set.indicator_of_mem hz, ha z hz, mul_one]
      · have h0 : ∀ x, H z x = 0 := fun x ↦ hH_not (fun hc ↦ hz hc.1)
        simp only [h0, integral_zero, Set.indicator_of_notMem hz, mul_zero]
    simp_rw [h1]
    rw [integral_const_mul, integral_indicator hmM, integral_lattice_one]
  -- (c) Fubini: integrating first over the dual lattice gives zero
  have hG : Continuous G := by
    have h1 : Continuous fun p : LocField w × LocField w ↦ (s : LocField w) * p.2 * p.2 := by
      fun_prop
    have h2' : Continuous fun p : LocField w × LocField w ↦
        (two : LocField w) * s * p.2 * p.1 := by fun_prop
    exact ((continuous_localAddCharC K w).comp h1).mul ((continuous_localAddCharC K w).comp h2')
  have hint : Integrable (Function.uncurry H) (volume.prod volume) := by
    have h1 : Function.uncurry H = (lattice K w ((two * s * c)⁻¹ * d) ×ˢ
        (lattice K w c' \ lattice K w c)).indicator G := funext fun p ↦ rfl
    rw [h1, integrable_indicator_iff (hmM.prod hmS)]
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hG.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (volume_latticeCoset_lt_top K w 0 _)
        ((measure_mono Set.sdiff_subset).trans_lt (volume_latticeCoset_lt_top K w 0 c'))).ne
    · simp only [G, E, norm_mul, norm_localAddCharC, mul_one, le_refl]
  have hc (x : LocField w) : ∫ z, H z x = 0 := by
    by_cases hx : x ∈ lattice K w c' \ lattice K w c
    · have h3 : (fun z ↦ H z x) = fun z ↦ E x * (lattice K w ((two * s * c)⁻¹ * d)).indicator
          (fun z ↦ localAddCharC K w ((two : LocField w) * s * x * z)) z := by
        funext z
        by_cases hz : z ∈ lattice K w ((two * s * c)⁻¹ * d)
        · rw [Set.indicator_of_mem hz, hH_mem hz hx]
        · rw [Set.indicator_of_notMem hz, hH_not (fun hc ↦ hz hc.1), mul_zero]
      rw [h3, integral_const_mul, integral_indicator hmM,
        integral_lattice_localAddCharC K w _ ((two * s * c)⁻¹ * d)]
      have hnot : ¬ ∀ y ∈ LocInt w, localAddChar K w ((two : LocField w) * s * x *
          (((two * s * c)⁻¹ * d : (LocField w)ˣ) : LocField w) * y) = 1 := by
        intro hall
        have h4 := (hd _).1 hall
        apply hx.2
        rw [mem_lattice]
        have hd0 : (d : LocField w) ≠ 0 := d.ne_zero
        have hs0 : (s : LocField w) ≠ 0 := s.ne_zero
        have hc0 : (c : LocField w) ≠ 0 := c.ne_zero
        have ht0 : (two : LocField w) ≠ 0 := two.ne_zero
        have h5 : ((d⁻¹ : (LocField w)ˣ) : LocField w) * ((two : LocField w) * s * x *
            (((two * s * c)⁻¹ * d : (LocField w)ˣ) : LocField w)) =
            ((c⁻¹ : (LocField w)ˣ) : LocField w) * x := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val]
          field_simp
        rwa [h5] at h4
      rw [ite_eq_right hnot, mul_zero, mul_zero]
    · have h0 : ∀ z, H z x = 0 := fun z ↦ hH_not (fun hc ↦ hx hc.2)
      simp only [h0, integral_zero]
  have hzero : ∫ z, ∫ x, H z x = 0 := by
    rw [integral_integral_swap hint]
    simp only [hc, integral_zero]
  rw [hb] at hzero
  have hpos : ((haarMod K w ((two * s * c)⁻¹ * d) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (haarMod_pos K w _).ne'
  exact (mul_eq_zero.1 hzero).resolve_right hpos

end ERH.Colmez
