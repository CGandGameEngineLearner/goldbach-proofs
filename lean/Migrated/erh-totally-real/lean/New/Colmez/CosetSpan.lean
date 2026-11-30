import New.Colmez.SchwartzSpace
import New.Colmez.CosetRefinement

/-!
# Schwartz–Bruhat functions as combinations of cosets of one small lattice

For a number field `K` and a finite place `w`:

* `exists_coset_refinement`: every function of the Schwartz–Bruhat space of `K_w^n` (the span of
  the twisted coset functions `cosetFn b b' c₁`) is, for every sufficiently small lattice
  `c O_w^n`, a finite linear combination of the characteristic functions `cosetFn y 0 c` of the
  cosets `y + c O_w^n`: a coset of `c₁ O_w^n` is a finite union of cosets of `c O_w^n`
  (`exists_finset_lattice_eq_sum` in each coordinate), and the character `ψ_w(b' ⬝ᵥ x)` is
  constant on each of them as soon as `b' i * c ∈ O_w`;
* `exists_global_multiple`: for finitely many finite places `w ∈ S` and `c₀ w ∈ K_w^×` there is
  `a ∈ K^×`, integral at every finite place, with `a ∈ c₀ w · O_w` for `w ∈ S`.

Together: finitely many Schwartz–Bruhat functions at finitely many places are all combinations of
cosets of the lattices `a O_w^n` for one global `a`.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain HeightOneSpectrum

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

/-- Inclusion of lattices `c O_w ⊆ b O_w ⊆ a O_w` is transitive. -/
lemma inv_mul_mem_LocInt_trans {a b c : (LocField w)ˣ}
    (hab : ((a⁻¹ * b : (LocField w)ˣ) : LocField w) ∈ LocInt w)
    (hbc : ((b⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w) :
    ((a⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
  have h : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
  rw [h, Units.val_mul]
  exact mul_mem hab hbc

/-- The function `cosetFn y 0 c` is the characteristic function of the coset `y + c O_w^n`, a
product over the coordinates. -/
lemma cosetFn_zero_eq_prod (y : n → LocField w) (c : (LocField w)ˣ) (x : n → LocField w) :
    cosetFn K w y 0 c x =
      ∏ i, (latticeCoset K w (y i) c).indicator (fun _ ↦ (1 : ℂ)) (x i) := by
  classical
  by_cases hx : x ∈ piCoset K w y c
  · have hx' (i : n) : x i ∈ latticeCoset K w (y i) c := (mem_piCoset K w).1 hx i
    simp only [cosetFn, hx, ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      AddChar.map_zero_eq_one, Circle.coe_one, Set.indicator_of_mem (hx' _),
      Finset.prod_const_one]
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ latticeCoset K w (y i) c := by
      simpa [mem_piCoset] using hx
    simp only [cosetFn, hx, ↓reduceIte]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- A coset of `c₁ O_w^n` is a finite disjoint union of cosets of a smaller lattice `c O_w^n`. -/
lemma cosetFn_zero_eq_sum (b : n → LocField w) (c₁ c : (LocField w)ˣ)
    (hsub : ((c₁⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w) :
    ∃ R : Finset (n → LocField w), ∀ x : n → LocField w,
      cosetFn K w b 0 c₁ x = ∑ r ∈ R, cosetFn K w (b + r) 0 c x := by
  classical
  obtain ⟨R, -, hR⟩ := exists_finset_lattice_eq_sum K w c₁ c hsub
  refine ⟨Fintype.piFinset fun _ ↦ R, fun x ↦ ?_⟩
  rw [cosetFn_zero_eq_prod]
  have h3 (i : n) (v : LocField w) (c' : (LocField w)ˣ) :
      (latticeCoset K w (b i + v) c').indicator (fun _ ↦ (1 : ℂ)) (x i) =
        (latticeCoset K w v c').indicator (fun _ ↦ (1 : ℂ)) (x i - b i) := by
    have h4 : x i ∈ latticeCoset K w (b i + v) c' ↔ x i - b i ∈ latticeCoset K w v c' := by
      rw [mem_latticeCoset, mem_latticeCoset, sub_add_eq_sub_sub]
    by_cases h : x i ∈ latticeCoset K w (b i + v) c'
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h4.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' ↦ h (h4.2 h'))]
  have h1 (i : n) : (latticeCoset K w (b i) c₁).indicator (fun _ ↦ (1 : ℂ)) (x i) =
      ∑ v ∈ R, (latticeCoset K w (b i + v) c).indicator (fun _ ↦ (1 : ℂ)) (x i) := by
    have h5 := h3 i 0 c₁
    rw [add_zero] at h5
    rw [h5]
    simp_rw [h3]
    exact hR (x i - b i)
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [cosetFn_zero_eq_prod]
  rfl

/-- A twisted coset function `cosetFn b b' c₁` is a combination of characteristic functions of
cosets of `c O_w^n`, when `c O_w ⊆ c₁ O_w` and `b' i * c ∈ O_w` for all `i`. -/
lemma cosetFn_mem_span (b b' : n → LocField w) (c₁ c : (LocField w)ˣ)
    (hsub : ((c₁⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w)
    (hb' : ∀ i, b' i * (c : LocField w) ∈ LocInt w) :
    cosetFn K w b b' c₁ ∈
      Submodule.span ℂ (Set.range fun y : n → LocField w ↦ cosetFn K w y 0 c) := by
  classical
  obtain ⟨R, hR⟩ := cosetFn_zero_eq_sum K w b c₁ c hsub
  have h : cosetFn K w b b' c₁ = ∑ r ∈ R,
      ((localAddChar K w (∑ i, b' i * (b i + r i)) : Circle) : ℂ) • cosetFn K w (b + r) 0 c := by
    funext x
    rw [Finset.sum_apply]
    have h1 : cosetFn K w b b' c₁ x =
        ((localAddChar K w (∑ i, b' i * x i) : Circle) : ℂ) * cosetFn K w b 0 c₁ x := by
      by_cases hx : x ∈ piCoset K w b c₁
      · simp [cosetFn, hx]
      · simp [cosetFn, hx]
    rw [h1, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ piCoset K w (b + r) c
    · have h2 : ∑ i, b' i * x i =
          ∑ i, b' i * (b i + r i) + ∑ i, b' i * (x i - (b i + r i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h3 : ∑ i, b' i * (x i - (b i + r i)) ∈ LocInt w := by
        refine sum_mem fun i _ ↦ ?_
        have hi := (mem_piCoset K w).1 hx i
        rw [mem_latticeCoset] at hi
        have h4 : b' i * (x i - (b i + r i)) =
            (b' i * (c : LocField w)) *
              (((c⁻¹ : (LocField w)ˣ) : LocField w) * (x i - (b + r) i)) := by
          rw [Pi.add_apply, mul_assoc, ← mul_assoc (c : LocField w), Units.mul_inv, one_mul]
        rw [h4]
        exact mul_mem (hb' i) hi
      rw [h2, AddChar.map_add_eq_mul, localAddChar_eq_one_of_mem K w h3, mul_one]
    · have h2 : cosetFn K w (b + r) 0 c x = 0 := by simp [cosetFn, hx]
      rw [h2, mul_zero, mul_zero]
  rw [h]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨b + r, rfl⟩)

/-- Finitely many elements of `K_w` are carried into `O_w` by one integral unit of `K_w`. -/
lemma exists_unit_mul_mem_LocInt (F : Finset (LocField w)) :
    ∃ u : (LocField w)ˣ, (u : LocField w) ∈ LocInt w ∧
      ∀ t ∈ F, t * (u : LocField w) ∈ LocInt w := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, by simp⟩
    rw [Units.val_one]
    exact one_mem _
  | insert t F _ ih =>
    obtain ⟨u, hu, huF⟩ := ih
    by_cases ht : t * (u : LocField w) ∈ LocInt w
    · refine ⟨u, hu, fun s hs ↦ ?_⟩
      rcases Finset.mem_insert.1 hs with hs | hs
      · rw [hs]
        exact ht
      · exact huF s hs
    · have hne : t * (u : LocField w) ≠ 0 := fun h ↦ ht (h ▸ zero_mem _)
      have hinv : (t * (u : LocField w))⁻¹ ∈ LocInt w :=
        ((LocInt w).mem_or_inv_mem _).resolve_left ht
      refine ⟨u * (Units.mk0 _ hne)⁻¹, ?_, fun s hs ↦ ?_⟩
      · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        exact mul_mem hu hinv
      · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc]
        rcases Finset.mem_insert.1 hs with hs | hs
        · rw [hs, mul_inv_cancel₀ hne]
          exact one_mem _
        · exact mul_mem (huF s hs) hinv

/-- **Refinement to one small lattice.** Every Schwartz–Bruhat function on `K_w^n` is, for every
sufficiently small lattice `c O_w^n` (every `c ∈ c₀ O_w`), a finite linear combination of the
characteristic functions of the cosets `y + c O_w^n`. -/
theorem exists_coset_refinement {φ : (n → LocField w) → ℂ} (hφ : φ ∈ schwartzSpace K w n) :
    ∃ c₀ : (LocField w)ˣ, ∀ c : (LocField w)ˣ,
      ((c₀⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w →
      φ ∈ Submodule.span ℂ (Set.range fun y : n → LocField w ↦ cosetFn K w y 0 c) := by
  classical
  refine Submodule.span_induction (p := fun φ _ ↦ ∃ c₀ : (LocField w)ˣ, ∀ c : (LocField w)ˣ,
      ((c₀⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w →
      φ ∈ Submodule.span ℂ (Set.range fun y : n → LocField w ↦ cosetFn K w y 0 c))
    ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨⟨b, b', c₁⟩, rfl⟩
    obtain ⟨u, hu, huF⟩ := exists_unit_mul_mem_LocInt K w
      (Finset.univ.image fun i ↦ b' i * (c₁ : LocField w))
    refine ⟨c₁ * u, fun c hc ↦ cosetFn_mem_span K w b b' c₁ c ?_ fun i ↦ ?_⟩
    · have h : c₁⁻¹ * c = u * ((c₁ * u)⁻¹ * c) := by group
      rw [h, Units.val_mul]
      exact mul_mem hu hc
    · have h : c = c₁ * u * ((c₁ * u)⁻¹ * c) := by group
      have h' : b' i * (c : LocField w) = b' i * (c₁ : LocField w) * (u : LocField w) *
          (((c₁ * u)⁻¹ * c : (LocField w)ˣ) : LocField w) := by
        conv_lhs => rw [h]
        rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc]
      rw [h']
      exact mul_mem (huF _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hc
  · exact ⟨1, fun c _ ↦ zero_mem _⟩
  · rintro φ₁ φ₂ - - ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
    rcases (LocInt w).mem_or_inv_mem ((c₁⁻¹ * c₂ : (LocField w)ˣ) : LocField w) with h | h
    · exact ⟨c₂, fun c hc ↦
        add_mem (h₁ c (inv_mul_mem_LocInt_trans K w h hc)) (h₂ c hc)⟩
    · have h' : ((c₂⁻¹ * c₁ : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
        have h4 : c₂⁻¹ * c₁ = (c₁⁻¹ * c₂)⁻¹ := by group
        rw [h4, Units.val_inv_eq_inv_val]
        exact h
      exact ⟨c₁, fun c hc ↦
        add_mem (h₁ c hc) (h₂ c (inv_mul_mem_LocInt_trans K w h' hc))⟩
  · rintro a φ₁ - ⟨c₁, h₁⟩
    exact ⟨c₁, fun c hc ↦ Submodule.smul_mem _ _ (h₁ c hc)⟩

/-- **A global element divisible enough at finitely many places.** For finitely many finite
places `w ∈ S` and `c₀ w ∈ K_w^×` there is `a ∈ K^×`, integral at every finite place, with
`a ∈ c₀ w · O_w` for all `w ∈ S`. -/
theorem exists_global_multiple (S : Finset (FinPlace K)) (c₀ : ∀ w : FinPlace K, (LocField w)ˣ) :
    ∃ a : Kˣ, (∀ w : FinPlace K, Valued.v (algebraMap K (LocField w) (a : K)) ≤ 1) ∧
      ∀ w ∈ S, (((c₀ w)⁻¹ : (LocField w)ˣ) : LocField w) * algebraMap K (LocField w) (a : K) ∈
        LocInt w := by
  classical
  have hπ (w : FinPlace K) : ∃ x : 𝓞 K, x ≠ 0 ∧
      w.intValuation x ≤ Valued.v ((c₀ w : (LocField w)ˣ) : LocField w) := by
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    have hlt : w.intValuation p < 1 := (w.intValuation_lt_one_iff_mem p).2 hp
    have hv0 : Valued.v ((c₀ w : (LocField w)ˣ) : LocField w) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (c₀ w).ne_zero
    obtain ⟨k, hk⟩ := exists_pow_lt₀ hlt (Units.mk0 _ hv0)
    refine ⟨p ^ k, pow_ne_zero k hp0, ?_⟩
    rw [map_pow]
    exact hk.le
  choose π hπ0 hπv using hπ
  have hx0 : ∏ w ∈ S, π w ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ ↦ hπ0 w
  have hv (w : FinPlace K) (x : 𝓞 K) :
      Valued.v (algebraMap K (LocField w) (algebraMap (𝓞 K) K x)) = w.intValuation x := by
    rw [v_algebraMap_eq_valuation, valuation_of_algebraMap]
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K (∏ w ∈ S, π w))
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 hx0), fun w ↦ ?_,
    fun w hw ↦ ?_⟩
  · rw [Units.val_mk0, hv]
    exact w.intValuation_le_one _
  · have hv0 : Valued.v ((c₀ w : (LocField w)ˣ) : LocField w) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (c₀ w).ne_zero
    have h1 : w.intValuation (∏ x ∈ S.erase w, π x) ≤ 1 := w.intValuation_le_one _
    rw [Units.val_mk0, mem_LocInt, map_mul, hv, Units.val_inv_eq_inv_val, map_inv₀,
      ← Finset.mul_prod_erase S π hw, map_mul]
    calc (Valued.v ((c₀ w : (LocField w)ˣ) : LocField w))⁻¹ *
          (w.intValuation (π w) * w.intValuation (∏ x ∈ S.erase w, π x))
        ≤ (Valued.v ((c₀ w : (LocField w)ˣ) : LocField w))⁻¹ *
          (Valued.v ((c₀ w : (LocField w)ˣ) : LocField w) * 1) :=
          mul_le_mul' le_rfl (mul_le_mul' (hπv w) h1)
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hv0]

end ERH.Colmez
