import Conjectures.Liuxiv.FunctionFieldRiemannInequality

/-!
# Riemann constant zero and rational parameters

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7),(8), pp. 7, 9.
This uses only the maximum defect of principal-part spaces, without
identifying that constant with the dimension of regular differentials.
-/
noncomputable section
namespace Liuxiv.FunctionFieldRationalDivisors
open FunctionFieldRiemannRochBounds FunctionFieldPoleGrowth FunctionFieldRiemannInequality
open FunctionFieldIdeleDegree Module IntermediateField FunctionFieldPrincipalDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (D : GlobalFunctionFieldPlace k F →₀ ℤ)

theorem weighted_nonneg (hD : 0 ≤ D) : 0 ≤ weighted D := by
  rw [weighted_apply]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (Int.natCast_nonneg _) (hD w)

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

include h in
theorem weighted_pos (hD : 0 < D) : 0 < weighted D := by
  rw [weighted_apply]
  apply Finset.sum_pos
  · intro w hw
    exact mul_pos (by exact_mod_cast degree_pos w h)
      (lt_of_le_of_ne (hD.le w) (Finsupp.mem_support_iff.mp hw).symm)
  · exact Finsupp.support_nonempty_iff.mpr hD.ne'

include h in
theorem weighted_eq_zero_iff (hD : 0 ≤ D) : weighted D = 0 ↔ D = 0 := by
  constructor
  · intro he
    by_contra hn
    exact (weighted_pos D h (lt_of_le_of_ne hD (Ne.symm hn))).ne' he
  · rintro rfl
    exact map_zero _

theorem ell_upper (hD : 0 < ell h D) :
    (ell h D : ℤ) ≤ 1 + weighted D := by
  obtain ⟨x, hx⟩ := (ell_pos_iff h D).mp hD
  have he := ell_principal_upper h D x hx
  rwa [degree_principal, add_zero] at he

theorem ell_zero_of_degree_neg (hD : weighted D < 0) : ell h D = 0 := by
  by_contra hn
  have := ell_upper D h (Nat.pos_of_ne_zero hn)
  omega

theorem space_bot_of_degree_neg (hD : weighted D < 0) : space h D = ⊥ := by
  have := space_finiteDimensional h D
  exact Submodule.finrank_eq_zero.mp (ell_zero_of_degree_neg D h hD)

theorem ell_pos_degree_zero_iff (hD : weighted D = 0) :
    0 < ell h D ↔ ∃ x : Fˣ, D = principalDivisor h x := by
  constructor
  · intro he
    obtain ⟨x, hx⟩ := (ell_pos_iff h D).mp he
    have hz := (weighted_eq_zero_iff _ h hx).mp (by
      rw [map_add, hD, zero_add]
      exact degree_principal h x)
    exact ⟨x⁻¹, by rw [principal_inv, ← eq_neg_of_add_eq_zero_left hz]⟩
  · rintro ⟨x, rfl⟩
    rw [principalDivisor, ell_principal]
    decide

theorem pole_sections (x : Fˣ) (ht : Transcendental k x.val) (n : ℕ) :
    n + 1 ≤ ell h (n • poles h x) := by
  have := space_finiteDimensional h (n • poles h x)
  let p : Fin (n+1) → space h (n • poles h x) := fun i =>
    ⟨x.val ^ i.val, by
      rw [← Units.val_pow_eq_pow_val]
      exact space_mono h _ _ (nsmul_le_nsmul_left (poles_nonneg h x) (Nat.le_of_lt_succ i.isLt))
        (mem_space_pow h x _ i.val (mem_poles h x))⟩
  have hi : LinearIndependent k p := LinearIndependent.of_comp
    (space h (n • poles h x)).subtype (FunctionFieldPoleGrowth.powers_independent ht _)
  simpa only [Fintype.card_fin, ell] using hi.fintype_card_le_finrank


theorem constant_zero_of_pole (x : Fˣ) (ht : Transcendental k x.val)
    (hp : weighted (poles h x) = 1) : riemannConstant h = 0 := by
  obtain ⟨A, -, ha⟩ := exists_maximizer h
  let n := (weighted A + riemannConstant h).toNat
  have hd : weighted A + riemannConstant h ≤ weighted (n • poles h x) := by
    rw [map_nsmul, nsmul_eq_mul, hp, mul_one]
    exact Int.self_le_toNat _
  have he := stable_dimension h A _ ha hd
  rw [map_nsmul, nsmul_eq_mul, hp, mul_one] at he
  have := pole_sections h x ht n
  have := constant_nonneg h
  omega

theorem ratFunc_constant (k : Type*) [Field k] [Finite k] :
    riemannConstant (ratFunc_isGlobalFunctionField k inferInstance) = 0 := by
  let g := ratFunc_isGlobalFunctionField k inferInstance
  let u : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  apply constant_zero_of_pole g u RatFunc.transcendental_X
  refine ((exact_degrees g u RatFunc.transcendental_X).2).trans ?_
  have hr (L : IntermediateField k (RatFunc k)) (e : L = ⊤) : finrank L (RatFunc k) = 1 := by
    subst L
    exact IntermediateField.finrank_top
  exact_mod_cast hr _ RatFunc.adjoin_X

theorem ell_of_constant_zero (hg : riemannConstant h = 0) :
    ell h D = (1 + weighted D).toNat := by
  by_cases hd : weighted D < 0
  · rw [ell_zero_of_degree_neg D h hd]
    omega
  have he := riemann_inequality h D
  have hu := ell_upper D h (by omega)
  omega

theorem ratFunc_ell (k : Type*) [Field k] [Finite k]
    (A : GlobalFunctionFieldPlace k (RatFunc k) →₀ ℤ) :
    ell (ratFunc_isGlobalFunctionField k inferInstance) A = (1 + weighted A).toNat :=
  ell_of_constant_zero A _ (ratFunc_constant k)

theorem nonconstant_of_dimension (hD : 1 < ell h D) :
    ∃ x : Fˣ, Transcendental k x.val ∧ x.val ∈ space h D := by
  have : ¬ (space h D : Set F) ⊆ (space h 0 : Set F) := by
    intro he
    have := space_finiteDimensional h 0
    have ht : ell h D ≤ ell h 0 := Submodule.finrank_mono (show space h D ≤ space h 0 from he)
    rw [ell_zero] at ht
    omega
  obtain ⟨x, hx, hn⟩ := Set.not_subset.mp this
  have ht : Transcendental k x := by
    intro ha
    obtain ⟨a, rfl⟩ := h.2.2.2 x ha
    apply hn
    change algebraMap k F a ∈ space h 0
    rw [space_zero, Submodule.mem_span_singleton]
    exact ⟨a, by rw [Algebra.smul_def, mul_one]⟩
  exact ⟨Units.mk0 x ht.ne_zero, ht, hx⟩

theorem simple_pole_of_dimension (hD : 0 ≤ D) (hd : weighted D = 1) (he : 1 < ell h D) :
    ∃ x : Fˣ, Transcendental k x.val ∧ poles h x = D := by
  obtain ⟨x, ht, hx⟩ := nonconstant_of_dimension D h he
  refine ⟨x, ht, ?_⟩
  have hp := (poles_le_iff h x D hD).mpr hx
  by_contra hn
  have hg := weighted_pos _ h (sub_pos.mpr (lt_of_le_of_ne hp hn))
  have := poles_degree_pos h x ht
  rw [map_sub, hd] at hg
  omega

theorem single_pole_iff_top (x : Fˣ) (ht : Transcendental k x.val) :
    weighted (poles h x) = 1 ↔ k⟮x.val⟯ = ⊤ := by
  have hp : weighted (poles h x) = (finrank k⟮x.val⟯ F : ℤ) := (exact_degrees h x ht).2
  rw [hp, ← IntermediateField.finrank_eq_one_iff_eq_top]
  omega

theorem degree_one_equivalences (hD : 0 ≤ D) (hd : weighted D = 1) :
    (riemannConstant h = 0 ↔ ell h D = 2) ∧
    (ell h D = 2 ↔ ∃ x : Fˣ, Transcendental k x.val ∧ poles h x = D) := by
  have hc (hg : riemannConstant h = 0) : ell h D = 2 := by
    rw [ell_of_constant_zero D h hg, hd]
    rfl
  have hs (he : ell h D = 2) := simple_pole_of_dimension D h hD hd (by omega)
  have hm : (∃ x : Fˣ, Transcendental k x.val ∧ poles h x = D) → riemannConstant h = 0 := by
    rintro ⟨x, ht, hx⟩
    exact constant_zero_of_pole h x ht (by rwa [hx])
  exact ⟨⟨hc, fun e => hm (hs e)⟩, ⟨hs, fun e => hc (hm e)⟩⟩

theorem parameter_of_degree_one (hD : 0 ≤ D) (hd : weighted D = 1)
    (hg : riemannConstant h = 0) :
    ∃ e : RatFunc k ≃ₐ[k] F, ∃ x : Fˣ, e RatFunc.X = x.val ∧ poles h x = D := by
  obtain ⟨he, hx⟩ := degree_one_equivalences D h hD hd
  obtain ⟨x, ht, hp⟩ := hx.mp (he.mp hg)
  have hg' := (single_pole_iff_top h x ht).mp (by rwa [hp])
  let e := (RatFunc.algEquivOfTranscendental x.val ht).trans
    ((IntermediateField.equivOfEq hg').trans IntermediateField.topEquiv)
  exact ⟨e, x, RatFunc.algEquivOfTranscendental_X x.val ht, hp⟩

theorem constant_zero_of_rational (e : RatFunc k ≃ₐ[k] F) :
    riemannConstant h = 0 := by
  have ht : Transcendental k (e RatFunc.X) := by
    intro he
    exact RatFunc.transcendental_X (by simpa using he.algHom e.symm.toAlgHom)
  have he : k⟮e RatFunc.X⟯ = ⊤ := by
    have hm := IntermediateField.adjoin_map k {(RatFunc.X : RatFunc k)} e.toAlgHom
    rw [RatFunc.adjoin_X, Set.image_singleton] at hm
    change k⟮e.toAlgHom RatFunc.X⟯ = ⊤
    rw [← hm, eq_top_iff]
    intro y _
    exact (IntermediateField.mem_map _).mpr ⟨e.symm y, IntermediateField.mem_top, e.apply_symm_apply y⟩
  let u := Units.mk0 (e RatFunc.X) ht.ne_zero
  exact constant_zero_of_pole h u ht ((single_pole_iff_top h u ht).mpr he)

theorem rational_iff (w : GlobalFunctionFieldPlace k F) (hw : w.degree = 1) :
    Nonempty (RatFunc k ≃ₐ[k] F) ↔ riemannConstant h = 0 := by
  refine ⟨fun ⟨e⟩ => constant_zero_of_rational h e, fun hg => ?_⟩
  obtain ⟨e, -⟩ := parameter_of_degree_one (Finsupp.single w 1) h
    (Finsupp.single_nonneg.mpr zero_le_one) (by rw [weighted_single, hw]; norm_num) hg
  exact ⟨e⟩

end Liuxiv.FunctionFieldRationalDivisors
end
