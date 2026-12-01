import New.Colmez.SchwartzSpace
import New.Colmez.CosetRefinement
import New.Colmez.HaarModNorm

/-!
# The integral over `K_w` of a function invariant under `N O_w` is a sum over `K_w / N O_w`

Let `w` be a finite place of a number field `K`, `N ≠ 0` a natural number and `f : K_w → ℂ`
invariant under translation by `N O_w`. Then

* `integrable_iff_summable_cosets`: `f` is integrable if and only if
  `∑_{x ∈ K_w / N O_w} |f x|` converges;
* `integral_eq_norm_mul_tsum_cosets`: `∫ f = |N|_w · ∑_{x ∈ K_w / N O_w} f x` for integrable `f`.

`localScaledLattice K w N` is the lattice `N O_w`. The quotient `K_w / N O_w` is countable
(`countable_quotient_localScaledLattice`: `K` is dense in
`K_w`), the cosets are open of volume `|N|_w`, and `f` is constant on each.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain MeasureTheory Set

section Lattice

variable (K : Type*) [Field K] [NumberField K]

/-- The lattice `N O_w` of `K_w`. -/
def localScaledLattice (w : FinPlace K) (N : ℕ) : AddSubgroup (LocField w) where
  carrier := {x | ∃ y ∈ LocInt w, x = N * y}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, add_mem hx hy, by ring⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, neg_mem hx, by ring⟩

variable {K}

lemma mem_localScaledLattice {w : FinPlace K} {N : ℕ} {x : LocField w} :
    x ∈ localScaledLattice K w N ↔ ∃ y ∈ LocInt w, x = N * y := Iff.rfl

lemma natCast_mem_LocInt (w : FinPlace K) (N : ℕ) : (N : LocField w) ∈ LocInt w := by
  rw [← map_natCast (algebraMap (𝓞 K) (LocField w))]
  exact HeightOneSpectrum.coe_mem_adicCompletionIntegers w _

lemma localScaledLattice_le (w : FinPlace K) (N : ℕ) {x : LocField w}
    (hx : x ∈ localScaledLattice K w N) : x ∈ LocInt w := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact mul_mem (natCast_mem_LocInt w N) hy

/-- At a place where `N` is a unit, `N O_w = O_w`. -/
lemma mem_localScaledLattice_of_valued_eq_one {w : FinPlace K} {N : ℕ}
    (hN : Valued.v (N : LocField w) = 1) {x : LocField w} (hx : x ∈ LocInt w) :
    x ∈ localScaledLattice K w N := by
  have hNw : (N : LocField w) ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hN
    exact zero_ne_one hN
  refine ⟨x / N, ?_, by field_simp⟩
  change Valued.v (x / N) ≤ 1
  rw [map_div₀, hN, div_one]
  exact hx

end Lattice

variable {K : Type*} [Field K] [NumberField K] (w : FinPlace K) {N : ℕ}

lemma natCast_locField_ne_zero (hN : N ≠ 0) : (N : LocField w) ≠ 0 := by
  rw [← map_natCast (algebraMap K (LocField w))]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hN)

/-- The natural number `N ≠ 0` as a unit of `K_w`. -/
def natLocUnit (hN : N ≠ 0) : (LocField w)ˣ := Units.mk0 (N : LocField w) (natCast_locField_ne_zero w hN)

lemma mem_latticeCoset_natLocUnit (hN : N ≠ 0) {b y : LocField w} :
    y ∈ latticeCoset K w b (natLocUnit w hN) ↔ y - b ∈ localScaledLattice K w N := by
  have hNw := natCast_locField_ne_zero w hN
  rw [mem_latticeCoset, mem_localScaledLattice, Units.val_inv_eq_inv_val]
  change (N : LocField w)⁻¹ * (y - b) ∈ LocInt w ↔ _
  constructor
  · intro h
    exact ⟨_, h, by field_simp⟩
  · rintro ⟨z, hz, e⟩
    rw [e, inv_mul_cancel_left₀ hNw]
    exact hz

/-- The quotient `K_w / N O_w` is countable. -/
lemma countable_quotient_localScaledLattice (hN : N ≠ 0) :
    Countable (LocField w ⧸ localScaledLattice K w N) := by
  have hK : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.2 inferInstance
  refine Function.Surjective.countable (f := fun t : K ↦
    (QuotientAddGroup.mk (algebraMap K (LocField w) t) : LocField w ⧸ localScaledLattice K w N))
    fun x ↦ ?_
  obtain ⟨t, ht⟩ := (HeightOneSpectrum.denseRange_algebraMap K w).exists_mem_open
    (isOpen_latticeCoset K w (Quotient.out x) (natLocUnit w hN))
    ⟨Quotient.out x, (mem_latticeCoset_natLocUnit w hN).2 (by rw [sub_self]; exact zero_mem _)⟩
  refine ⟨t, ?_⟩
  change (QuotientAddGroup.mk (algebraMap K (LocField w) t) :
    LocField w ⧸ localScaledLattice K w N) = x
  rw [← QuotientAddGroup.out_eq' x, QuotientAddGroup.eq]
  have h := neg_mem ((mem_latticeCoset_natLocUnit w hN).1 ht)
  rwa [neg_sub, sub_eq_neg_add] at h

/-- The volume of a coset of `N O_w` is `|N|_w`. -/
lemma volume_real_latticeCoset_natLocUnit (hN : N ≠ 0) (b : LocField w) :
    volume.real (latticeCoset K w b (natLocUnit w hN)) = ‖(N : LocField w)‖ := by
  classical
  have h := integral_latticeCoset_localAddChar K w 0 b (natLocUnit w hN)
  simp only [zero_mul, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, implies_true,
    ite_true, mul_one, setIntegral_const, Complex.real_smul] at h
  have h2 : haarMod K w (natLocUnit w hN) = ‖(N : LocField w)‖ := haarMod_eq_norm K w _
  rw [h2] at h
  exact_mod_cast h

variable {w}

private lemma coset_facts (hN : N ≠ 0) (f : LocField w → ℂ)
    (hper : ∀ x c : LocField w, c ∈ localScaledLattice K w N → f (x + c) = f x) :
    (∀ x : LocField w ⧸ localScaledLattice K w N,
        IntegrableOn f (latticeCoset K w (Quotient.out x) (natLocUnit w hN))) ∧
      (∀ x : LocField w ⧸ localScaledLattice K w N,
        ∫ y in latticeCoset K w (Quotient.out x) (natLocUnit w hN), ‖f y‖ =
          ‖f (Quotient.out x)‖ * ‖(N : LocField w)‖) ∧
      (∀ x : LocField w ⧸ localScaledLattice K w N,
        ∫ y in latticeCoset K w (Quotient.out x) (natLocUnit w hN), f y =
          f (Quotient.out x) * (‖(N : LocField w)‖ : ℂ)) ∧
      Pairwise (Function.onFun Disjoint fun x : LocField w ⧸ localScaledLattice K w N ↦
        latticeCoset K w (Quotient.out x) (natLocUnit w hN)) ∧
      ⋃ x : LocField w ⧸ localScaledLattice K w N,
        latticeCoset K w (Quotient.out x) (natLocUnit w hN) = univ := by
  have hm (b : LocField w) := measurableSet_latticeCoset K w b (natLocUnit w hN)
  have hconst (x : LocField w ⧸ localScaledLattice K w N) (y : LocField w)
      (hy : y ∈ latticeCoset K w (Quotient.out x) (natLocUnit w hN)) :
      f y = f (Quotient.out x) := by
    have h := hper (Quotient.out x) _ ((mem_latticeCoset_natLocUnit w hN).1 hy)
    rwa [add_sub_cancel] at h
  have hmk (x : LocField w ⧸ localScaledLattice K w N) (y : LocField w)
      (hy : y ∈ latticeCoset K w (Quotient.out x) (natLocUnit w hN)) :
      (QuotientAddGroup.mk y : LocField w ⧸ localScaledLattice K w N) = x := by
    rw [← QuotientAddGroup.out_eq' x, QuotientAddGroup.eq]
    have h := neg_mem ((mem_latticeCoset_natLocUnit w hN).1 hy)
    rwa [neg_sub, sub_eq_neg_add] at h
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x x' hxx ↦ ?_, ?_⟩
  · exact (integrableOn_const (C := f (Quotient.out x))
      (volume_latticeCoset_lt_top K w _ _).ne).congr_fun (fun y hy ↦ (hconst x y hy).symm) (hm _)
  · rw [setIntegral_congr_fun (hm _) (g := fun _ ↦ ‖f (Quotient.out x)‖) fun y hy ↦ by
      change ‖f y‖ = ‖f (Quotient.out x)‖
      rw [hconst x y hy], setIntegral_const, smul_eq_mul, mul_comm,
      volume_real_latticeCoset_natLocUnit]
  · rw [setIntegral_congr_fun (hm _) (g := fun _ ↦ f (Quotient.out x)) fun y hy ↦ hconst x y hy,
      setIntegral_const, Complex.real_smul, mul_comm, volume_real_latticeCoset_natLocUnit]
  · refine Set.disjoint_left.2 fun y hy hy' ↦ hxx ?_
    rw [← hmk x y hy, ← hmk x' y hy']
  · refine Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ⟨QuotientAddGroup.mk y, ?_⟩
    rw [mem_latticeCoset_natLocUnit]
    have h := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk y :
      LocField w ⧸ localScaledLattice K w N))
    rwa [← sub_eq_neg_add] at h

/-- **A function on `K_w` invariant under `N O_w` is integrable if and only if its sum over
`K_w / N O_w` converges absolutely.** -/
theorem integrable_iff_summable_cosets (hN : N ≠ 0) (f : LocField w → ℂ)
    (hper : ∀ x c : LocField w, c ∈ localScaledLattice K w N → f (x + c) = f x) :
    Integrable f ↔
      Summable fun x : LocField w ⧸ localScaledLattice K w N ↦ ‖f (Quotient.out x)‖ := by
  have := countable_quotient_localScaledLattice w hN
  obtain ⟨hi, hnorm, -, hd, hU⟩ := coset_facts hN f hper
  have hm (b : LocField w) := measurableSet_latticeCoset K w b (natLocUnit w hN)
  have hV : (0 : ℝ) < ‖(N : LocField w)‖ := norm_pos_iff.2 (natCast_locField_ne_zero w hN)
  constructor
  · intro hf
    have h := (hasSum_integral_iUnion (fun x ↦ hm _) hd (hf.norm.integrableOn)).summable
    simp only [hnorm] at h
    exact (summable_mul_right_iff hV.ne').1 h
  · intro hs
    have h := integrableOn_iUnion_of_summable_integral_norm hi
      (by simpa only [hnorm] using hs.mul_right _)
    rwa [hU, integrableOn_univ] at h

/-- **The integral over `K_w` of an integrable function invariant under `N O_w` is `|N|_w` times
its sum over `K_w / N O_w`.** -/
theorem integral_eq_norm_mul_tsum_cosets (hN : N ≠ 0) (f : LocField w → ℂ)
    (hper : ∀ x c : LocField w, c ∈ localScaledLattice K w N → f (x + c) = f x)
    (hf : Integrable f) :
    ∫ y, f y = (‖(N : LocField w)‖ : ℂ) *
      ∑' x : LocField w ⧸ localScaledLattice K w N, f (Quotient.out x) := by
  have := countable_quotient_localScaledLattice w hN
  obtain ⟨-, -, hval, hd, hU⟩ := coset_facts hN f hper
  have hm (b : LocField w) := measurableSet_latticeCoset K w b (natLocUnit w hN)
  have h := hasSum_integral_iUnion (fun x ↦ hm _) hd (hf.integrableOn)
  rw [hU, setIntegral_univ] at h
  simp only [hval] at h
  rw [← h.tsum_eq, tsum_mul_right, mul_comm]

end ERH.Colmez
