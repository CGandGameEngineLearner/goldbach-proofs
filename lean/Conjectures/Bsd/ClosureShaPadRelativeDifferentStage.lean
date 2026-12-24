import Mathlib
import Conjectures.Bsd.ClosureOaiPort01

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open NumberField Polynomial
open scoped BigOperators

namespace ClosureShaPadRelativeDifferentStageAux

section Ultrametric

variable {p : Nat.Primes}

private lemma norm_add_le_max_cp (x y : Cp p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicComplex.isNonarchimedean p.val x y

private lemma norm_sub_le_max_cp (x y : Cp p) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using norm_add_le_max_cp x (-y)

private lemma norm_add_eq_left_of_lt' {x y : Cp p} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  refine le_antisymm ((norm_add_le_max_cp x y).trans (max_le le_rfl h.le)) ?_
  have h1 : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
    have h2 := norm_sub_le_max_cp (x + y) y
    rwa [add_sub_cancel_right] at h2
  rcases le_max_iff.mp h1 with hle | hle
  · exact hle
  · linarith

private lemma norm_sum_lt_of_forall_lt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Cp p) (B : ℝ) (hB : 0 < B) (hf : ∀ i ∈ s, ‖f i‖ < B) :
    ‖∑ i ∈ s, f i‖ < B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_add_le_max_cp _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma norm_sum_ge_of_distinct_norms {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Cp p)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j ≠ 0 → ‖f i‖ ≠ ‖f j‖)
    {i₀ : ι} (hi₀ : i₀ ∈ s) :
    ‖f i₀‖ ≤ ‖∑ i ∈ s, f i‖ := by
  classical
  by_cases h0 : f i₀ = 0
  · simp [h0]
  · let t : Finset ι := s.filter (fun i => f i ≠ 0)
    have ht_eq : ∑ i ∈ s, f i = ∑ i ∈ t, f i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ s) ?_
      intro i hi hnot
      simp only [t, Finset.mem_filter, not_and, not_not] at hnot
      exact hnot hi
    have hi₀_t : i₀ ∈ t := Finset.mem_filter.mpr ⟨hi₀, h0⟩
    obtain ⟨imax, himax_t, hmax⟩ := Finset.exists_max_image t (fun i => ‖f i‖) ⟨i₀, hi₀_t⟩
    have himax_ne : f imax ≠ 0 := (Finset.mem_filter.mp himax_t).2
    have hpos : 0 < ‖f imax‖ := norm_pos_iff.mpr himax_ne
    have hrest_lt : ‖∑ j ∈ t.erase imax, f j‖ < ‖f imax‖ := by
      refine norm_sum_lt_of_forall_lt (t.erase imax) f ‖f imax‖ hpos ?_
      intro j hj
      have hj_ne : j ≠ imax := (Finset.mem_erase.mp hj).1
      have hj_t : j ∈ t := (Finset.mem_erase.mp hj).2
      have hle : ‖f j‖ ≤ ‖f imax‖ := hmax j hj_t
      have hneq : ‖f j‖ ≠ ‖f imax‖ :=
        hdist j (Finset.mem_filter.mp hj_t).1 imax (Finset.mem_filter.mp himax_t).1
          hj_ne (Finset.mem_filter.mp hj_t).2 himax_ne
      exact lt_of_le_of_ne hle hneq
    rw [ht_eq, ← Finset.add_sum_erase t f himax_t, norm_add_eq_left_of_lt' hrest_lt]
    exact hmax i₀ hi₀_t

private lemma norm_natCast_le_one_cp (n : ℕ) : ‖(n : Cp p)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (norm_add_le_max_cp _ _).trans (max_le ih (by simp))

private lemma norm_intCast_le_one_cp (n : ℤ) : ‖(n : Cp p)‖ ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using norm_natCast_le_one_cp (p := p) k
  · simpa [norm_neg] using norm_natCast_le_one_cp (p := p) k

private lemma norm_natCast_ge_inv_cp [Fact p.val.Prime] (m : ℕ) (hm : 0 < m) :
    (m : ℝ)⁻¹ ≤ ‖(m : Cp p)‖ := by
  have hcoe : (m : Cp p) = ((m : ℚ_[p.val]) : Cp p) := by
    rw [← map_natCast (algebraMap ℚ_[p.val] (Cp p)) m]
    rfl
  rw [hcoe, PadicComplex.norm_extends']
  have hm0 : (m : ℚ_[p.val]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Padic.norm_eq_zpow_neg_valuation hm0, Padic.valuation_natCast m, zpow_neg, zpow_natCast]
  have hdvd : p.val ^ multiplicity p.val m ∣ m := pow_multiplicity_dvd p.val m
  have hle : (p.val : ℝ) ^ multiplicity p.val m ≤ (m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hm hdvd
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hpos : (0 : ℝ) < (p.val : ℝ) ^ multiplicity p.val m := pow_pos hp_pos _
  exact inv_anti₀ hpos hle

private lemma isIntegral_map_ringHom {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) {x : A} (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) := by
  rcases hx with ⟨P, hPm, hPe⟩
  refine ⟨P, hPm, ?_⟩
  have h := Polynomial.hom_eval₂ P (algebraMap ℤ A) f x
  rw [hPe, map_zero] at h
  have hcomp : f.comp (algebraMap ℤ A) = algebraMap ℤ B := RingHom.ext_int _ _
  rw [hcomp] at h
  exact h.symm

end Ultrametric

section EmbeddingsAndContact

variable {p : Nat.Primes}

private lemma norm_emb_ringOfIntegers_le_one {A : Type} [Field A] [NumberField A]
    (v : FinEmb A p) (x : 𝓞 A) : ‖v (x : A)‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hPmonic, hPeval⟩ := x.2
  set n : ℕ := P.natDegree
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn0' : n = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmonic hn0'
    rw [hP1, Polynomial.eval₂_one] at hPeval
    exact one_ne_zero hPeval
  have hv_zero : Polynomial.eval (v (x : A)) (P.map (Int.castRingHom (Cp p))) = 0 := by
    rw [Polynomial.eval_map]
    have h := Polynomial.hom_eval₂ P (algebraMap ℤ A) v (x : A)
    have hcomp : v.comp (algebraMap ℤ A) = Int.castRingHom (Cp p) := RingHom.ext_int _ _
    rw [hcomp] at h
    exact h.symm.trans ((congrArg v hPeval).trans (map_zero v))
  have hdeg_le : (P.map (Int.castRingHom (Cp p))).natDegree < n + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' hdeg_le, Finset.sum_range_succ] at hv_zero
  have hlead : (P.map (Int.castRingHom (Cp p))).coeff n = 1 := by
    rw [Polynomial.coeff_map, show P.coeff n = P.leadingCoeff from rfl, hPmonic.leadingCoeff,
      map_one]
  rw [hlead, one_mul] at hv_zero
  have hlt : ‖∑ i ∈ Finset.range n, (P.map (Int.castRingHom (Cp p))).coeff i * v (x : A) ^ i‖ <
      ‖v (x : A) ^ n‖ := by
    refine norm_sum_lt_of_forall_lt _ _ _ (by rw [norm_pow]; exact pow_pos (by linarith) n) ?_
    intro i hi
    have hiltn : i < n := Finset.mem_range.mp hi
    rw [Polynomial.coeff_map, norm_mul, norm_pow, norm_pow]
    have hc : ‖(P.coeff i : Cp p)‖ ≤ 1 := norm_intCast_le_one_cp (P.coeff i)
    have hpow : ‖v (x : A)‖ ^ i < ‖v (x : A)‖ ^ n := pow_lt_pow_right₀ hgt hiltn
    calc ‖(P.coeff i : Cp p)‖ * ‖v (x : A)‖ ^ i ≤ 1 * ‖v (x : A)‖ ^ i :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ‖v (x : A)‖ ^ i := one_mul _
      _ < ‖v (x : A)‖ ^ n := hpow
  have hnorm : ‖v (x : A) ^ n‖ = 0 := by
    have hsum := norm_add_eq_left_of_lt' hlt
    rw [add_comm, hv_zero, norm_zero] at hsum
    exact hsum.symm
  rw [norm_pow] at hnorm
  have hpos : (0 : ℝ) < ‖v (x : A)‖ ^ n := pow_pos (by linarith) n
  linarith

private lemma finite_finEmb (A : Type) [Field A] [NumberField A] : Finite (FinEmb A p) := by
  let e : FinEmb A p ≃ (A →ₐ[ℚ] Cp p) :=
    { toFun := fun f => f.toRatAlgHom
      invFun := fun f => f.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Finite.of_equiv (A →ₐ[ℚ] Cp p) e.symm

private lemma bddAbove_emb_diff {A : Type} [Field A] [NumberField A] (v w : FinEmb A p) :
    BddAbove (Set.range (fun x : 𝓞 A => ‖v x - w x‖)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (norm_sub_le_max_cp _ _).trans
    (max_le (norm_emb_ringOfIntegers_le_one v x) (norm_emb_ringOfIntegers_le_one w x))

private lemma ciSup_emb_diff_le_one {A : Type} [Field A] [NumberField A] (v w : FinEmb A p) :
    (⨆ x : 𝓞 A, ‖v x - w x‖) ≤ 1 := by
  refine ciSup_le fun x => ?_
  exact (norm_sub_le_max_cp _ _).trans
    (max_le (norm_emb_ringOfIntegers_le_one v x) (norm_emb_ringOfIntegers_le_one w x))

private lemma ciSup_emb_diff_nonneg {A : Type} [Field A] [NumberField A] (v w : FinEmb A p) :
    0 ≤ ⨆ x : 𝓞 A, ‖v x - w x‖ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

private lemma padContact_self {A : Type} [Field A] [NumberField A] (v : FinEmb A p) :
    padContact v v = 0 := by
  simp [padContact]

private lemma padContact_nonneg {A : Type} [Field A] [NumberField A] (v w : FinEmb A p) :
    0 ≤ padContact v w := by
  unfold padContact
  have hle := ciSup_emb_diff_le_one v w
  have hnn := ciSup_emb_diff_nonneg v w
  have hlog : Real.log (⨆ x : 𝓞 A, ‖v x - w x‖) ≤ 0 := by
    by_cases h0 : (⨆ x : 𝓞 A, ‖v x - w x‖) = 0
    · simp [h0]
    · exact Real.log_nonpos hnn hle
  linarith

private lemma padContact_eq_zero_of_not_close {A : Type} [Field A] [NumberField A]
    {v w : FinEmb A p} (h : ¬ ∀ x : 𝓞 A, ‖w x - v x‖ < 1) :
    padContact v w = 0 := by
  push Not at h
  obtain ⟨x₀, hx₀⟩ := h
  have hge : 1 ≤ ⨆ x : 𝓞 A, ‖v x - w x‖ := by
    have h1 : ‖v x₀ - w x₀‖ ≤ ⨆ x : 𝓞 A, ‖v x - w x‖ :=
      le_ciSup (bddAbove_emb_diff v w) x₀
    rw [norm_sub_rev] at h1
    exact hx₀.trans h1
  have heq : (⨆ x : 𝓞 A, ‖v x - w x‖) = 1 := le_antisymm (ciSup_emb_diff_le_one v w) hge
  simp [padContact, heq]

private lemma ciSup_emb_diff_pos_of_ne {A : Type} [Field A] [NumberField A]
    {v w : FinEmb A p} (hne : v ≠ w) :
    0 < ⨆ x : 𝓞 A, ‖v x - w x‖ := by
  have hex : ∃ x : 𝓞 A, v (x : A) ≠ w (x : A) := by
    by_contra hall
    push Not at hall
    apply hne
    ext z
    obtain ⟨a, b, hb, hfrac⟩ := IsFractionRing.div_surjective (A := 𝓞 A) z
    have hz : z = (a : A) / (b : A) := hfrac.symm
    rw [hz, map_div₀, map_div₀, hall a, hall b]
  obtain ⟨x₀, hx₀⟩ := hex
  have hpos : 0 < ‖v (x₀ : A) - w (x₀ : A)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
  exact lt_of_lt_of_le hpos (le_ciSup (bddAbove_emb_diff v w) x₀)

private lemma localDiff_eq_finsum_orbit
    (e : Pad p) (A : Amb) [NumberField A] :
    localDiff A e = ∑ᶠ w : {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1},
      padContact (padRes A e) w.1 := by
  classical
  haveI : Finite (FinEmb A p) := finite_finEmb A
  haveI : Fintype (FinEmb A p) := Fintype.ofFinite _
  let P : FinEmb A p → Prop := fun w => ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1
  haveI : Fintype {w : FinEmb A p // P w} := Fintype.ofFinite _
  unfold localDiff localDiffAt
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_subtype (Finset.univ.filter P) (by intro w; simp [P])]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro w _ hnot
  rw [Finset.mem_filter] at hnot
  exact padContact_eq_zero_of_not_close (fun h => hnot ⟨Finset.mem_univ w, h⟩)

end EmbeddingsAndContact

section InertiaGroup

variable {p : Nat.Primes}
variable {N : Amb} [NumberField N] [IsGalois ℚ N]

private lemma isInertia_one (v : FinEmb N p) : IsInertia v (1 : N ≃ₐ[ℚ] N) := by
  intro x _; simp

private lemma isInertia_mul (v : FinEmb N p) {σ τ : N ≃ₐ[ℚ] N}
    (hσ : IsInertia v σ) (hτ : IsInertia v τ) : IsInertia v (σ * τ) := by
  intro x hx
  have h1 : ‖v (τ x) - v x‖ < 1 := hτ x hx
  have h2 : ‖v (τ x)‖ ≤ 1 := by
    have heq : v (τ x) = (v (τ x) - v x) + v x := by abel
    rw [heq]
    exact (norm_add_le_max_cp _ _).trans (max_le h1.le hx)
  have h3 : ‖v (σ (τ x)) - v (τ x)‖ < 1 := hσ (τ x) h2
  have heq : v ((σ * τ) x) - v x = (v (σ (τ x)) - v (τ x)) + (v (τ x) - v x) := by
    simp [AlgEquiv.mul_apply]
  rw [heq]
  exact (norm_add_le_max_cp _ _).trans_lt (max_lt h3 h1)

private lemma isInertia_pow (v : FinEmb N p) {σ : N ≃ₐ[ℚ] N}
    (hσ : IsInertia v σ) (k : ℕ) : IsInertia v (σ ^ k) := by
  induction k with
  | zero => simpa using isInertia_one v
  | succ k ih =>
    rw [pow_succ]
    exact isInertia_mul v ih hσ

private lemma isInertia_inv (v : FinEmb N p) {σ : N ≃ₐ[ℚ] N}
    (hσ : IsInertia v σ) : IsInertia v σ⁻¹ := by
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hord : 0 < orderOf σ := hfin.orderOf_pos
  have hinv : σ⁻¹ = σ ^ (orderOf σ - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
  rw [hinv]
  exact isInertia_pow v hσ (orderOf σ - 1)

private def inertiaSubgroup (v : FinEmb N p) : Subgroup (N ≃ₐ[ℚ] N) where
  carrier := {σ | IsInertia v σ}
  one_mem' := isInertia_one v
  mul_mem' := fun hσ hτ => isInertia_mul v hσ hτ
  inv_mem' := fun hσ => isInertia_inv v hσ

private lemma inertia_norm_lt_one (v : FinEmb N p) {σ : N ≃ₐ[ℚ] N}
    (hσ : IsInertia v σ) {x : N} (hx : ‖v x‖ < 1) : ‖v (σ x)‖ < 1 := by
  have h1 : ‖v (σ x) - v x‖ < 1 := hσ x hx.le
  have heq : v (σ x) = (v (σ x) - v x) + v x := by abel
  rw [heq]
  exact (norm_add_le_max_cp _ _).trans_lt (max_lt h1 hx)

private lemma inertia_norm_ge (v : FinEmb N p) {σ : N ≃ₐ[ℚ] N}
    (hσ : IsInertia v σ) (x : N) : ‖v x‖ ≤ ‖v (σ x)‖ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖v x‖ := norm_pos_iff.mpr ((map_ne_zero v).mpr hx0)
    let y : N := σ x / x
    have hy : ‖v y‖ < 1 := by
      dsimp only [y]
      rw [map_div₀, norm_div]
      exact (div_lt_one hpos).mpr hlt
    have hstep : ∀ k : ℕ, ‖v ((σ ^ (k + 1)) x)‖ < ‖v ((σ ^ k) x)‖ := by
      intro k
      have hk : ‖v ((σ ^ k) y)‖ < 1 := inertia_norm_lt_one v (isInertia_pow v hσ k) hy
      have hyeq : (σ ^ k) y = (σ ^ (k + 1)) x / (σ ^ k) x := by
        dsimp only [y]
        rw [map_div₀, pow_succ, AlgEquiv.mul_apply]
      rw [hyeq, map_div₀, norm_div] at hk
      have hkx0 : (σ ^ k) x ≠ 0 := (map_ne_zero (σ ^ k)).mpr hx0
      have hkpos : 0 < ‖v ((σ ^ k) x)‖ := norm_pos_iff.mpr ((map_ne_zero v).mpr hkx0)
      exact (div_lt_one hkpos).mp hk
    have hdec : ∀ k : ℕ, 0 < k → ‖v ((σ ^ k) x)‖ < ‖v x‖ := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simpa using hstep 0
        · exact (hstep m).trans (ih (by omega))
    have hord := (isOfFinOrder_of_finite σ).orderOf_pos
    have hlt_self := hdec (orderOf σ) hord
    rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at hlt_self
    exact lt_irrefl _ hlt_self

private lemma inertia_norm_eq (v : FinEmb N p) {σ : N ≃ₐ[ℚ] N}
    (hσ : IsInertia v σ) (x : N) : ‖v (σ x)‖ = ‖v x‖ := by
  refine le_antisymm ?_ (inertia_norm_ge v hσ x)
  have h1 := inertia_norm_ge v (isInertia_inv v hσ) (σ x)
  simpa using h1

private def fixInInertia (v : FinEmb N p) (A : Amb) (hA : A ≤ N) : Subgroup (N ≃ₐ[ℚ] N) where
  carrier := {σ | IsInertia v σ ∧ ∀ x : A, σ (IntermediateField.inclusion hA x) = IntermediateField.inclusion hA x}
  one_mem' := ⟨isInertia_one v, fun _ => rfl⟩
  mul_mem' := fun hσ hτ => ⟨isInertia_mul v hσ.1 hτ.1, fun x => by
    simp [AlgEquiv.mul_apply, hτ.2 x, hσ.2 x]⟩
  inv_mem' := fun {σ} hσ => ⟨isInertia_inv v hσ.1, fun x => by
    have h := hσ.2 x
    calc σ⁻¹ (IntermediateField.inclusion hA x)
        = σ⁻¹ (σ (IntermediateField.inclusion hA x)) := by rw [h]
      _ = IntermediateField.inclusion hA x := σ.symm_apply_apply _⟩

private lemma card_quotient_of_surj {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {α : Type*} (f : G → α) (hsurj : Function.Surjective f)
    (heq : ∀ a b : G, f a = f b ↔ a⁻¹ * b ∈ H) :
    Nat.card α * Nat.card H = Nat.card G := by
  let qf : (G ⧸ H) → α := Quotient.lift f (fun a b h =>
    (heq a b).mpr (QuotientGroup.leftRel_apply.mp h))
  have hbij : Function.Bijective qf := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      refine Quotient.inductionOn₂' x y (fun a b h => ?_) hxy
      exact QuotientGroup.eq.mpr ((heq a b).mp h)
    · intro y
      obtain ⟨a, rfl⟩ := hsurj y
      exact ⟨QuotientGroup.mk a, rfl⟩
  have h1 : Nat.card α = Nat.card (G ⧸ H) := (Nat.card_congr (Equiv.ofBijective qf hbij)).symm
  rw [h1, mul_comm]
  exact Subgroup.card_mul_index H

end InertiaGroup

section MainStage

variable {p : Nat.Primes} [Fact p.val.Prime]

private lemma card_inertia_orbit_mul_fix
    (e : Pad p) (N : Amb) [NumberField N] [IsGalois ℚ N]
    (hOrbit : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (w : FinEmb A p),
      (∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1) ↔
      ∃ σ : N ≃ₐ[ℚ] N, IsInertia (padRes N e) σ ∧
        ∀ x : A, padRes N e (σ (IntermediateField.inclusion h x)) = w x)
    (A : Amb) [NumberField A] (hA : A ≤ N) :
    Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1} *
      Nat.card (fixInInertia (padRes N e) A hA) =
    Nat.card (inertiaSubgroup (padRes N e)) := by
  let vN : FinEmb N p := padRes N e
  let G : Subgroup (N ≃ₐ[ℚ] N) := inertiaSubgroup vN
  let HA : Subgroup (N ≃ₐ[ℚ] N) := fixInInertia vN A hA
  let HAG : Subgroup G := HA.subgroupOf G
  have hHA_le : HA ≤ G := fun _ hσ => hσ.1
  let I_A := {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}
  let f : G → I_A := fun σ =>
    ⟨(vN.comp σ.1.toRingHom).comp (IntermediateField.inclusion hA).toRingHom,
      (hOrbit A hA _).mpr ⟨σ.1, σ.2, fun _ => rfl⟩⟩
  have hf_eq : ∀ σ τ : G, f σ = f τ ↔ σ⁻¹ * τ ∈ HAG := by
    intro σ τ
    constructor
    · intro h
      have h1 : ∀ x : A, vN (σ.1 (IntermediateField.inclusion hA x)) =
          vN (τ.1 (IntermediateField.inclusion hA x)) :=
        fun x => congrArg (fun u : I_A => u.1 x) h
      refine ⟨(σ⁻¹ * τ).2, fun x => ?_⟩
      have h2 := vN.injective (h1 x)
      change σ.1.symm (τ.1 (IntermediateField.inclusion hA x)) = IntermediateField.inclusion hA x
      rw [← h2, σ.1.symm_apply_apply]
    · intro h
      apply Subtype.ext
      ext x
      have hx : σ.1.symm (τ.1 (IntermediateField.inclusion hA x)) = IntermediateField.inclusion hA x := h.2 x
      have h2 := congrArg σ.1 hx
      rw [σ.1.apply_symm_apply] at h2
      exact congrArg vN h2.symm
  have hf_surj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨σ, hσI, hσw⟩ := (hOrbit A hA w).mp hw
    refine ⟨⟨σ, hσI⟩, ?_⟩
    apply Subtype.ext; ext x; exact hσw x
  have hcard_H : Nat.card HA = Nat.card HAG := by
    let eH : HA ≃ HAG :=
      { toFun := fun x => ⟨⟨x.1, hHA_le x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr eH
  rw [hcard_H]
  exact card_quotient_of_surj HAG f hf_surj hf_eq

private lemma card_inertia_orbit_pos
    (e : Pad p) (A : Amb) [NumberField A] :
    0 < Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1} := by
  have : Finite (FinEmb A p) := finite_finEmb A
  have : Finite {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1} := Subtype.finite
  have : Nonempty {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1} :=
    ⟨⟨padRes A e, fun x => by simp⟩⟩
  exact Nat.card_pos

private lemma uniformizer_separates
    (e : Pad p) (N : Amb) [NumberField N] [IsGalois ℚ N]
    (hAttain : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (π : 𝓞 A),
      (0 < ‖padRes A e π‖ ∧ ‖padRes A e π‖ < 1 ∧
        ‖padRes A e π‖ ^ (Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}) = (p.val : ℝ)⁻¹) →
      ∀ v w : FinEmb A p, (∀ x : 𝓞 A, ‖v x - padRes A e x‖ < 1) → (∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1) →
        (⨆ y : 𝓞 A, ‖v y - w y‖) = ‖v π - w π‖)
    {A : Amb} [NumberField A] (hA : A ≤ N) {π : 𝓞 A}
    (hπ : 0 < ‖padRes A e π‖ ∧ ‖padRes A e π‖ < 1 ∧
      ‖padRes A e π‖ ^ (Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}) = (p.val : ℝ)⁻¹)
    {v w : FinEmb A p}
    (hv : ∀ x : 𝓞 A, ‖v x - padRes A e x‖ < 1)
    (hw : ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1)
    (heq : v (π : A) = w (π : A)) : v = w := by
  by_contra hne
  have hpos := ciSup_emb_diff_pos_of_ne hne
  rw [hAttain A hA π hπ v w hv hw, heq, sub_self, norm_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma prod_X_sub_C_coeff_isIntegral {R : Type*} [CommRing R]
    (T : Finset R) (hT : ∀ r ∈ T, IsIntegral ℤ r) (j : ℕ) :
    IsIntegral ℤ ((∏ r ∈ T, (Polynomial.X - Polynomial.C r)).coeff j) := by
  classical
  have hstep : ∀ P : R[X], (∀ k, IsIntegral ℤ (P.coeff k)) →
      ∀ r : R, IsIntegral ℤ r → ∀ k, IsIntegral ℤ ((P * (Polynomial.X - Polynomial.C r)).coeff k) := by
    intro P hP r hr k
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    refine IsIntegral.sub ?_ ((hP k).mul hr)
    cases k with
    | zero =>
      rw [Polynomial.coeff_mul_X_zero]
      exact isIntegral_zero
    | succ k' =>
      rw [Polynomial.coeff_mul_X]
      exact hP k'
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, mul_comm]
    exact hstep _ (fun k => ih (fun r hr => hT r (Finset.mem_insert_of_mem hr)) k) a
      (hT a (Finset.mem_insert_self a T)) j

private lemma fiber_poly_norm_eq
    (e : Pad p) (N : Amb) [NumberField N] [IsGalois ℚ N]
    (hOrbit : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (w : FinEmb A p),
      (∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1) ↔
      ∃ σ : N ≃ₐ[ℚ] N, IsInertia (padRes N e) σ ∧
        ∀ x : A, padRes N e (σ (IntermediateField.inclusion h x)) = w x)
    (hAttain : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (π : 𝓞 A),
      (0 < ‖padRes A e π‖ ∧ ‖padRes A e π‖ < 1 ∧
        ‖padRes A e π‖ ^ (Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}) = (p.val : ℝ)⁻¹) →
      ∀ v w : FinEmb A p, (∀ x : 𝓞 A, ‖v x - padRes A e x‖ < 1) → (∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1) →
        (⨆ y : 𝓞 A, ‖v y - w y‖) = ‖v π - w π‖)
    {K L M : Amb} [NumberField K] [NumberField L] [NumberField M]
    (hK : K ≤ N) (hL : L ≤ N) (hMN : M ≤ N)
    {πK : 𝓞 K} {πL : 𝓞 L}
    (hπK : 0 < ‖padRes K e πK‖ ∧ ‖padRes K e πK‖ < 1 ∧
      ‖padRes K e πK‖ ^ (Nat.card {w : FinEmb K p // ∀ x : 𝓞 K, ‖w x - padRes K e x‖ < 1}) = (p.val : ℝ)⁻¹)
    (hπL_pos : 0 < ‖padRes L e πL‖) (hπL_lt : ‖padRes L e πL‖ < 1)
    {S : Finset N} (hm_pos : 0 < S.card)
    (hπLN_mem : IntermediateField.inclusion hL (πL : L) ∈ S)
    (coeffM : ℕ → 𝓞 M)
    (hcoeffM_val : ∀ i : ℕ, IntermediateField.inclusion hMN (coeffM i : M) =
      (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).coeff i)
    (πKM : 𝓞 M) (hπKM_val : IntermediateField.inclusion hMN (πKM : M) = IntermediateField.inclusion hK (πK : K))
    (hπKM_spec : 0 < ‖padRes M e πKM‖ ∧ ‖padRes M e πKM‖ < 1 ∧
      ‖padRes M e πKM‖ ^ (Nat.card {w : FinEmb M p // ∀ x : 𝓞 M, ‖w x - padRes M e x‖ < 1}) = (p.val : ℝ)⁻¹)
    (hQ0_spec : 0 < ‖padRes M e (coeffM 0)‖ ∧ ‖padRes M e (coeffM 0)‖ < 1 ∧
      ‖padRes M e (coeffM 0)‖ ^ (Nat.card {w : FinEmb M p // ∀ x : 𝓞 M, ‖w x - padRes M e x‖ < 1}) = (p.val : ℝ)⁻¹)
    (g : inertiaSubgroup (padRes N e)) (hg_not : g.1 ∉ fixInInertia (padRes N e) K hK) :
    ∏ r ∈ S, ‖padRes N e (IntermediateField.inclusion hL (πL : L)) - padRes N e (g.1 r)‖ =
      ‖padRes N e (IntermediateField.inclusion hK (πK : K)) -
        padRes N e (g.1 (IntermediateField.inclusion hK (πK : K)))‖ := by
  let vN : FinEmb N p := padRes N e
  let vK : FinEmb K p := padRes K e
  let πLN : N := IntermediateField.inclusion hL (πL : L)
  let πKN : N := IntermediateField.inclusion hK (πK : K)
  let Q : N[X] := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  let m : ℕ := S.card
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic S _ (fun r _ => Polynomial.monic_X_sub_C r)
  have hQ_deg : Q.natDegree = m := by
    dsimp only [Q, m]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)]
    simp [Finset.sum_const]
  have hQ_eval_zero : Q.eval πLN = 0 := by
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hπLN_mem (by simp [πLN])
  have hg_inv_I : IsInertia vN g.1⁻¹ := isInertia_inv vN g.2
  have hLHS : ∏ r ∈ S, ‖vN πLN - vN (g.1 r)‖ = ‖vN (Q.eval (g.1⁻¹ πLN))‖ := by
    have hterm : ∀ r ∈ S, ‖vN πLN - vN (g.1 r)‖ = ‖vN (g.1⁻¹ πLN - r)‖ := by
      intro r _
      have h1 := inertia_norm_eq vN hg_inv_I (πLN - g.1 r)
      have hinv : g.1⁻¹ (g.1 r) = r := by
        change (g.1⁻¹ * g.1) r = r; simp
      rw [map_sub, hinv] at h1
      rw [map_sub, map_sub] at h1
      rw [map_sub]
      exact h1.symm
    rw [Finset.prod_congr rfl hterm, ← norm_prod, ← map_prod]
    congr 2
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    simp
  have hgQ_zero : (Q.map g.1⁻¹.toRingHom).eval (g.1⁻¹ πLN) = 0 := by
    have h := Polynomial.eval_map_apply (f := g.1⁻¹.toRingHom) (p := Q) (x := πLN)
    rw [hQ_eval_zero, map_zero] at h
    exact h
  have hdiff_eval : Q.eval (g.1⁻¹ πLN) =
      ∑ i ∈ Finset.range m, (Q.coeff i - g.1⁻¹ (Q.coeff i)) * (g.1⁻¹ πLN) ^ i := by
    have h1 : Q.eval (g.1⁻¹ πLN) = Q.eval (g.1⁻¹ πLN) - (Q.map g.1⁻¹.toRingHom).eval (g.1⁻¹ πLN) := by
      rw [hgQ_zero, sub_zero]
    rw [h1, Polynomial.eval_eq_sum_range' (by omega : Q.natDegree < m + 1),
      Polynomial.eval_eq_sum_range' (by
        calc (Q.map g.1⁻¹.toRingHom).natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
          _ < m + 1 := by omega),
      ← Finset.sum_sub_distrib, Finset.sum_range_succ]
    have htop : Q.coeff m * g.1⁻¹ πLN ^ m - (Q.map g.1⁻¹.toRingHom).coeff m * g.1⁻¹ πLN ^ m = 0 := by
      have hm1 : Q.coeff m = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
      rw [Polynomial.coeff_map, hm1, map_one, sub_self]
    rw [htop, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, sub_mul]
    rfl
  let wM_inv : FinEmb M p := (vN.comp g.1⁻¹.toRingHom).comp (IntermediateField.inclusion hMN).toRingHom
  have hwM_inv : ∀ x : 𝓞 M, ‖wM_inv x - padRes M e x‖ < 1 :=
    (hOrbit M hMN wM_inv).mpr ⟨g.1⁻¹, hg_inv_I, fun _ => rfl⟩
  have hvM_self : ∀ x : 𝓞 M, ‖padRes M e x - padRes M e x‖ < 1 := fun _ => by simp
  have hsup_eq_Q0 : (⨆ y : 𝓞 M, ‖padRes M e y - wM_inv y‖) =
      ‖vN (Q.coeff 0) - vN (g.1⁻¹ (Q.coeff 0))‖ := by
    have h := hAttain M hMN (coeffM 0) hQ0_spec (padRes M e) wM_inv hvM_self hwM_inv
    have hL1 : padRes M e (coeffM 0) = vN (Q.coeff 0) := by
      change vN (IntermediateField.inclusion hMN (coeffM 0 : M)) = vN (Q.coeff 0)
      rw [hcoeffM_val 0]
    have hR1 : wM_inv (coeffM 0) = vN (g.1⁻¹ (Q.coeff 0)) := by
      change vN (g.1⁻¹ (IntermediateField.inclusion hMN (coeffM 0 : M))) = vN (g.1⁻¹ (Q.coeff 0))
      rw [hcoeffM_val 0]
    rw [hL1, hR1] at h
    exact h
  have hsup_eq_πK : (⨆ y : 𝓞 M, ‖padRes M e y - wM_inv y‖) =
      ‖vN πKN - vN (g.1⁻¹ πKN)‖ := by
    have h := hAttain M hMN πKM hπKM_spec (padRes M e) wM_inv hvM_self hwM_inv
    have hL1 : padRes M e πKM = vN πKN := by
      change vN (IntermediateField.inclusion hMN (πKM : M)) = vN πKN
      rw [hπKM_val]
    have hR1 : wM_inv πKM = vN (g.1⁻¹ πKN) := by
      change vN (g.1⁻¹ (IntermediateField.inclusion hMN (πKM : M))) = vN (g.1⁻¹ πKN)
      rw [hπKM_val]
    rw [hL1, hR1] at h
    exact h
  have hinv_πK : ‖vN πKN - vN (g.1⁻¹ πKN)‖ = ‖vN πKN - vN (g.1 πKN)‖ := by
    have h1 := inertia_norm_eq vN g.2 (πKN - g.1⁻¹ πKN)
    have hg_inv_cancel : g.1 (g.1⁻¹ πKN) = πKN := by change (g.1 * g.1⁻¹) πKN = πKN; simp
    rw [map_sub, map_sub, map_sub, hg_inv_cancel, norm_sub_rev] at h1
    exact h1.symm
  have h0_eq : ‖vN (Q.coeff 0 - g.1⁻¹ (Q.coeff 0))‖ = ‖vN πKN - vN (g.1 πKN)‖ := by
    rw [map_sub, ← hsup_eq_Q0, hsup_eq_πK, hinv_πK]
  have h0_pos : 0 < ‖vN πKN - vN (g.1 πKN)‖ := by
    let wKg : FinEmb K p := (vN.comp g.1.toRingHom).comp (IntermediateField.inclusion hK).toRingHom
    have hwK : ∀ x : 𝓞 K, ‖wKg x - vK x‖ < 1 := (hOrbit K hK wKg).mpr ⟨g.1, g.2, fun _ => rfl⟩
    have hne : vK ≠ wKg := by
      intro heq
      apply hg_not
      refine ⟨g.2, fun x => ?_⟩
      have hx := congrArg (fun f : FinEmb K p => f x) heq
      exact (vN.injective hx).symm
    have hpos := ciSup_emb_diff_pos_of_ne hne
    rw [hAttain K hK πK hπK vK wKg (fun _ => by rw [sub_self, norm_zero]; exact zero_lt_one) hwK] at hpos
    exact hpos
  rw [hLHS, hdiff_eval, map_sum]
  rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
  rw [Finset.sum_insert (by intro h; have := (Finset.mem_Ico.mp h).1; omega)]
  simp only [pow_zero, mul_one]
  have hrest_lt : ‖∑ i ∈ Finset.Ico 1 m, vN ((Q.coeff i - g.1⁻¹ (Q.coeff i)) * g.1⁻¹ πLN ^ i)‖ <
      ‖vN (Q.coeff 0 - g.1⁻¹ (Q.coeff 0))‖ := by
    rw [h0_eq]
    refine norm_sum_lt_of_forall_lt _ _ _ h0_pos ?_
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    rw [map_mul, map_pow, norm_mul, norm_pow, inertia_norm_eq vN hg_inv_I πLN]
    have hci_le : ‖vN (Q.coeff i - g.1⁻¹ (Q.coeff i))‖ ≤ ‖vN πKN - vN (g.1 πKN)‖ := by
      have hle := le_ciSup (bddAbove_emb_diff (padRes M e) wM_inv) (coeffM i)
      rw [hsup_eq_πK, hinv_πK] at hle
      have hL1 : padRes M e (coeffM i) = vN (Q.coeff i) := by
        change vN (IntermediateField.inclusion hMN (coeffM i : M)) = vN (Q.coeff i)
        rw [hcoeffM_val i]
      have hR1 : wM_inv (coeffM i) = vN (g.1⁻¹ (Q.coeff i)) := by
        change vN (g.1⁻¹ (IntermediateField.inclusion hMN (coeffM i : M))) = vN (g.1⁻¹ (Q.coeff i))
        rw [hcoeffM_val i]
      rw [map_sub, ← hL1, ← hR1]
      exact hle
    have hpow_lt : ‖vN πLN‖ ^ i < 1 := pow_lt_one₀ hπL_pos.le hπL_lt (by omega)
    calc ‖vN (Q.coeff i - g.1⁻¹ (Q.coeff i))‖ * ‖vN πLN‖ ^ i
        ≤ ‖vN πKN - vN (g.1 πKN)‖ * ‖vN πLN‖ ^ i :=
          mul_le_mul_of_nonneg_right hci_le (by positivity)
      _ < ‖vN πKN - vN (g.1 πKN)‖ * 1 := mul_lt_mul_of_pos_left hpow_lt h0_pos
      _ = ‖vN πKN - vN (g.1 πKN)‖ := mul_one _
  rw [norm_add_eq_left_of_lt' hrest_lt, h0_eq]

private lemma deriv_norm_lower_bound
    (e : Pad p) (N : Amb) [NumberField N] [IsGalois ℚ N]
    (hNormPow : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (x : A),
      x ≠ 0 → ∃ j : ℤ, ‖e x‖ ^ (Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}) = (p.val : ℝ) ^ j)
    {K L M : Amb} [NumberField K] [NumberField L] [NumberField M]
    (hL : L ≤ N) (hMN : M ≤ N)
    {πL : 𝓞 L}
    (hπL_pow : ‖padRes L e πL‖ ^ (Nat.card {w : FinEmb L p // ∀ x : 𝓞 L, ‖w x - padRes L e x‖ < 1}) = (p.val : ℝ)⁻¹)
    {S : Finset N} (hm_pos : 0 < S.card)
    (heK_pos : 0 < Nat.card {w : FinEmb K p // ∀ x : 𝓞 K, ‖w x - padRes K e x‖ < 1})
    (heM_eq_eK : Nat.card {w : FinEmb M p // ∀ x : 𝓞 M, ‖w x - padRes M e x‖ < 1} =
      Nat.card {w : FinEmb K p // ∀ x : 𝓞 K, ‖w x - padRes K e x‖ < 1})
    (heL_eq : Nat.card {w : FinEmb L p // ∀ x : 𝓞 L, ‖w x - padRes L e x‖ < 1} =
      S.card * Nat.card {w : FinEmb K p // ∀ x : 𝓞 K, ‖w x - padRes K e x‖ < 1})
    (coeffM : ℕ → 𝓞 M)
    (hcoeffM_val : ∀ i : ℕ, IntermediateField.inclusion hMN (coeffM i : M) =
      (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).coeff i)
    {d : ℕ} (hm_le_d : S.card ≤ d) :
    ((p.val : ℝ) * (d : ℝ))⁻¹ ≤
      ‖padRes N e ((∏ r ∈ S, (Polynomial.X - Polynomial.C r)).derivative.eval
        (IntermediateField.inclusion hL (πL : L)))‖ := by
  let vN : FinEmb N p := padRes N e
  let πLN : N := IntermediateField.inclusion hL (πL : L)
  let Q : N[X] := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  let m : ℕ := S.card
  let eK : ℕ := Nat.card {w : FinEmb K p // ∀ x : 𝓞 K, ‖w x - padRes K e x‖ < 1}
  let eM : ℕ := Nat.card {w : FinEmb M p // ∀ x : 𝓞 M, ‖w x - padRes M e x‖ < 1}
  let eL : ℕ := Nat.card {w : FinEmb L p // ∀ x : 𝓞 L, ‖w x - padRes L e x‖ < 1}
  have heL_pos : 0 < eL := by dsimp only [eL]; rw [heL_eq]; exact Nat.mul_pos hm_pos heK_pos
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic S _ (fun r _ => Polynomial.monic_X_sub_C r)
  have hQ_deg : Q.natDegree = m := by
    dsimp only [Q, m]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)]
    simp [Finset.sum_const]
  have hQderiv_sum : vN (Q.derivative.eval πLN) =
      ∑ i ∈ Finset.Icc 1 m, vN ((i : N) * Q.coeff i * πLN ^ (i - 1)) := by
    rw [← map_sum]
    congr 1
    have hdeg_d : Q.derivative.natDegree < m := by
      calc Q.derivative.natDegree ≤ Q.natDegree - 1 := Polynomial.natDegree_derivative_le Q
        _ = m - 1 := by rw [hQ_deg]
        _ < m := by omega
    rw [Polynomial.eval_eq_sum_range' hdeg_d]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [Polynomial.coeff_derivative]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
  have hdist : ∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, i ≠ j →
      vN ((i : N) * Q.coeff i * πLN ^ (i - 1)) ≠ 0 →
      vN ((j : N) * Q.coeff j * πLN ^ (j - 1)) ≠ 0 →
      ‖vN ((i : N) * Q.coeff i * πLN ^ (i - 1))‖ ≠ ‖vN ((j : N) * Q.coeff j * πLN ^ (j - 1))‖ := by
    intro i hi j hj hij hi0 hj0 heq
    have hi_b := Finset.mem_Icc.mp hi
    have hj_b := Finset.mem_Icc.mp hj
    have hpow_term : ∀ k ∈ Finset.Icc 1 m, vN ((k : N) * Q.coeff k * πLN ^ (k - 1)) ≠ 0 →
        ∃ z : ℤ, ‖vN ((k : N) * Q.coeff k * πLN ^ (k - 1))‖ ^ eL =
          (p.val : ℝ) ^ ((m : ℤ) * z - ((k - 1 : ℕ) : ℤ)) := by
      intro k _ hk0
      let cM : M := (k : M) * (coeffM k : M)
      have hcM_val : IntermediateField.inclusion hMN cM = (k : N) * Q.coeff k := by
        dsimp only [cM]
        rw [map_mul, map_natCast, hcoeffM_val]
      have hcM_ne : cM ≠ 0 := by
        intro h0
        apply hk0
        have h1 : (k : N) * Q.coeff k = 0 := by rw [← hcM_val, h0, map_zero]
        rw [h1, zero_mul, map_zero]
      obtain ⟨z, hz⟩ := hNormPow M hMN cM hcM_ne
      refine ⟨z, ?_⟩
      have hce : ‖e (cM : ℂ)‖ = ‖vN ((k : N) * Q.coeff k)‖ := by
        rw [← hcM_val]; rfl
      rw [hce] at hz
      have hπLN_eL : ‖vN πLN‖ ^ eL = (p.val : ℝ)⁻¹ := hπL_pow
      rw [map_mul, map_pow, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm (k - 1) eL,
        pow_mul, hπLN_eL]
      have heL_eM : eL = eM * m := by dsimp only [eL, eM, m]; rw [heL_eq, heM_eq_eK, mul_comm]
      rw [heL_eM, pow_mul, hz]
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
      rw [← zpow_natCast ((p.val : ℝ) ^ z) m, ← zpow_mul, mul_comm z m,
        ← zpow_neg_one (p.val : ℝ), ← zpow_natCast ((p.val : ℝ) ^ (-1 : ℤ)) (k - 1),
        ← zpow_mul, ← zpow_add₀ hp_pos.ne']
      congr 1
      ring
    obtain ⟨zi, hzi⟩ := hpow_term i hi hi0
    obtain ⟨zj, hzj⟩ := hpow_term j hj hj0
    have hzp_eq : (p.val : ℝ) ^ ((m : ℤ) * zi - ((i - 1 : ℕ) : ℤ)) =
        (p.val : ℝ) ^ ((m : ℤ) * zj - ((j - 1 : ℕ) : ℤ)) := by
      rw [← hzi, ← hzj, heq]
    have hp_gt1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
    have hexp_eq : (m : ℤ) * zi - ((i - 1 : ℕ) : ℤ) = (m : ℤ) * zj - ((j - 1 : ℕ) : ℤ) :=
      zpow_right_injective₀ (by linarith) hp_gt1.ne' hzp_eq
    have hdvd : (m : ℤ) ∣ (((i - 1 : ℕ) : ℤ) - ((j - 1 : ℕ) : ℤ)) :=
      ⟨zi - zj, by linarith⟩
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : (m : ℤ) ≤ |(m : ℤ) * q| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ m)]
        have habs : 1 ≤ |q| := Int.one_le_abs hqne
        nlinarith
      have h2 : |(((i - 1 : ℕ) : ℤ) - ((j - 1 : ℕ) : ℤ))| < (m : ℤ) := by
        rw [abs_lt]; omega
      rw [hq] at h2
      omega
    rw [hq0, mul_zero] at hq
    omega
  have hderiv_ge : ‖vN ((m : N) * Q.coeff m * πLN ^ (m - 1))‖ ≤ ‖vN (Q.derivative.eval πLN)‖ := by
    rw [hQderiv_sum]
    exact norm_sum_ge_of_distinct_norms (Finset.Icc 1 m)
      (fun i => vN ((i : N) * Q.coeff i * πLN ^ (i - 1))) hdist
      (Finset.mem_Icc.mpr ⟨hm_pos, le_rfl⟩)
  have htop_norm : ((p.val : ℝ) * (d : ℝ))⁻¹ ≤ ‖vN ((m : N) * Q.coeff m * πLN ^ (m - 1))‖ := by
    have hQm : Q.coeff m = 1 := by rw [← hQ_deg]; exact hQ_monic.leadingCoeff
    rw [hQm, mul_one, map_mul, map_natCast, map_pow, norm_mul, norm_pow]
    have hm_cp : (m : ℝ)⁻¹ ≤ ‖(m : Cp p)‖ := norm_natCast_ge_inv_cp m hm_pos
    have hdm : (d : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le_d)
    have hπ_ge : (p.val : ℝ)⁻¹ ≤ ‖vN πLN‖ ^ (m - 1) := by
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.pos
      have hp_gt1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
      have hpow_le : ((p.val : ℝ)⁻¹) ^ eL ≤ (‖vN πLN‖ ^ (m - 1)) ^ eL := by
        rw [← pow_mul, mul_comm (m - 1) eL, pow_mul, show ‖vN πLN‖ ^ eL = (p.val : ℝ)⁻¹ from hπL_pow]
        have hm1_le : m - 1 ≤ eL := by
          have : m ≤ eL := by dsimp only [eL, m]; rw [heL_eq]; exact Nat.le_mul_of_pos_right _ heK_pos
          omega
        exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp_gt1.le) hm1_le
      exact le_of_pow_le_pow_left₀ heL_pos.ne' (by positivity) hpow_le
    calc ((p.val : ℝ) * (d : ℝ))⁻¹ = (d : ℝ)⁻¹ * (p.val : ℝ)⁻¹ := by rw [mul_inv, mul_comm]
      _ ≤ ‖(m : Cp p)‖ * ‖vN πLN‖ ^ (m - 1) :=
        mul_le_mul (hdm.trans hm_cp) hπ_ge (by positivity) (norm_nonneg _)
  exact htop_norm.trans hderiv_ge

private lemma orbit_card_le_finrank
    (e : Pad p) (N : Amb) [NumberField N] [IsGalois ℚ N]
    {K L : Amb} [NumberField K] [NumberField L] (hK : K ≤ N) (hL : L ≤ N) (hKL : K ≤ L)
    (πL : 𝓞 L) (S : Finset N)
    (hS : ∀ r ∈ S, ∃ σ : fixInInertia (padRes N e) K hK, σ.1 (IntermediateField.inclusion hL (πL : L)) = r)
    (d : ℕ) (hd_rank : Module.finrank ℚ L ≤ d * Module.finrank ℚ K) :
    S.card ≤ d := by
  classical
  let HK := fixInInertia (padRes N e) K hK
  letI : Algebra K L := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun _ => Subtype.ext rfl)
  let ψ : S → (L →ₐ[K] ℂ) := fun r =>
    let σ : HK := Classical.choose (hS r.1 r.2)
    { toRingHom := N.val.toRingHom.comp (σ.1.toRingHom.comp (IntermediateField.inclusion hL).toRingHom)
      commutes' := fun x => by
        change (σ.1 (IntermediateField.inclusion hL (IntermediateField.inclusion hKL x)) : ℂ) = (x : ℂ)
        have hinc : IntermediateField.inclusion hL (IntermediateField.inclusion hKL x) =
            IntermediateField.inclusion hK x := Subtype.ext rfl
        rw [hinc, σ.2.2 x]
        rfl }
  have hψ_inj : Function.Injective ψ := by
    intro r₁ r₂ heq
    have h1 := Classical.choose_spec (hS r₁.1 r₁.2)
    have h2 := Classical.choose_spec (hS r₂.1 r₂.2)
    have h3 : ψ r₁ (πL : L) = ψ r₂ (πL : L) := congrArg (fun f : L →ₐ[K] ℂ => f (πL : L)) heq
    have h4 : (r₁.1 : ℂ) = (r₂.1 : ℂ) := by
      have h1c : (Classical.choose (hS r₁.1 r₁.2)).1 (IntermediateField.inclusion hL (πL : L)) = r₁.1 := h1
      have h2c : (Classical.choose (hS r₂.1 r₂.2)).1 (IntermediateField.inclusion hL (πL : L)) = r₂.1 := h2
      change (((Classical.choose (hS r₁.1 r₁.2)).1 (IntermediateField.inclusion hL (πL : L))) : ℂ) =
        (((Classical.choose (hS r₂.1 r₂.2)).1 (IntermediateField.inclusion hL (πL : L))) : ℂ) at h3
      rw [h1c, h2c] at h3
      exact h3
    exact Subtype.ext (Subtype.ext h4)
  haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  haveI : Module.Free K L := Module.Free.of_divisionRing K L
  have hcard_S_le : S.card ≤ Nat.card (L →ₐ[K] ℂ) := by
    rw [show S.card = Nat.card S by simp]
    exact Nat.card_le_card_of_injective ψ hψ_inj
  have hcard_alg_le : Nat.card (L →ₐ[K] ℂ) = Module.finrank K L := by
    rw [Nat.card_eq_fintype_card]
    convert AlgHom.card K L ℂ
  have htower : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ K L
  have hK_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hfin_le_d : Module.finrank K L ≤ d :=
    Nat.le_of_mul_le_mul_right (by linarith [htower, hd_rank]) hK_pos
  exact hcard_S_le.trans (hcard_alg_le.le.trans hfin_le_d)

private lemma rel_sum_eq_neg_log_deriv
    (e : Pad p) (N : Amb) [NumberField N] [IsGalois ℚ N]
    (hOrbit : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (w : FinEmb A p),
      (∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1) ↔
      ∃ σ : N ≃ₐ[ℚ] N, IsInertia (padRes N e) σ ∧
        ∀ x : A, padRes N e (σ (IntermediateField.inclusion h x)) = w x)
    (hAttain : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (π : 𝓞 A),
      (0 < ‖padRes A e π‖ ∧ ‖padRes A e π‖ < 1 ∧
        ‖padRes A e π‖ ^ (Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}) = (p.val : ℝ)⁻¹) →
      ∀ v w : FinEmb A p, (∀ x : 𝓞 A, ‖v x - padRes A e x‖ < 1) → (∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1) →
        (⨆ y : 𝓞 A, ‖v y - w y‖) = ‖v π - w π‖)
    {K L : Amb} [NumberField K] [NumberField L] (hK : K ≤ N) (hL : L ≤ N)
    {πL : 𝓞 L}
    (hπL_spec : 0 < ‖padRes L e πL‖ ∧ ‖padRes L e πL‖ < 1 ∧
      ‖padRes L e πL‖ ^ (Nat.card {w : FinEmb L p // ∀ x : 𝓞 L, ‖w x - padRes L e x‖ < 1}) = (p.val : ℝ)⁻¹)
    (S : Finset N)
    (hS : ∀ r : N, r ∈ S ↔ ∃ σ : fixInInertia (padRes N e) K hK,
      σ.1 (IntermediateField.inclusion hL (πL : L)) = r) :
    ∑ᶠ w : {w : FinEmb L p // ∃ σ : N ≃ₐ[ℚ] N, IsInertia (padRes N e) σ ∧
      (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x) ∧
      ∀ x : L, padRes N e (σ (IntermediateField.inclusion hL x)) = w x},
      padContact (padRes L e) w.val =
      -Real.log ‖padRes N e ((∏ r ∈ S, (Polynomial.X - Polynomial.C r)).derivative.eval
        (IntermediateField.inclusion hL (πL : L)))‖ := by
  classical
  let vN : FinEmb N p := padRes N e
  let vL : FinEmb L p := padRes L e
  let πLN : N := IntermediateField.inclusion hL (πL : L)
  have hπLN_mem_S : πLN ∈ S := (hS πLN).mpr ⟨1, rfl⟩
  let Q : N[X] := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  let Irel := {w : FinEmb L p // ∃ σ : N ≃ₐ[ℚ] N, IsInertia vN σ ∧
    (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x) ∧
    ∀ x : L, vN (σ (IntermediateField.inclusion hL x)) = w x}
  have : Finite (FinEmb L p) := finite_finEmb L
  haveI : Fintype Irel := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hQderiv_eq : Q.derivative.eval πLN = ∏ r ∈ S.erase πLN, (πLN - r) := by
    have hQsplit : Q = (Polynomial.X - Polynomial.C πLN) * ∏ r ∈ S.erase πLN, (Polynomial.X - Polynomial.C r) := by
      dsimp only [Q]
      exact (Finset.mul_prod_erase S (fun r => Polynomial.X - Polynomial.C r) hπLN_mem_S).symm
    rw [hQsplit, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      Polynomial.eval_prod]
    simp
  have hvL_self : ∀ x : 𝓞 L, ‖vL x - padRes L e x‖ < 1 := fun _ => by rw [sub_self, norm_zero]; exact zero_lt_one
  let w0 : Irel := ⟨vL, ⟨1, isInertia_one vN, fun _ => rfl, fun _ => rfl⟩⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w0)]
  change padContact vL vL + _ = _
  rw [padContact_self, zero_add]
  have hbi_rel : ∀ r ∈ S.erase πLN, ∃! w ∈ (Finset.univ : Finset Irel).erase w0, w.1 (πL : L) = vN r := by
    intro r hr
    have hrS : r ∈ S := (Finset.mem_erase.mp hr).2
    have hrne : r ≠ πLN := (Finset.mem_erase.mp hr).1
    rcases (hS r).mp hrS with ⟨σ, rfl⟩
    let w : Irel := ⟨(vN.comp σ.1.toRingHom).comp (IntermediateField.inclusion hL).toRingHom,
      ⟨σ.1, σ.2.1, σ.2.2, fun _ => rfl⟩⟩
    have hw_ne : w ≠ w0 := fun hEq =>
      hrne (vN.injective (congrArg (fun u : Irel => u.1 (πL : L)) hEq))
    refine ⟨w, ⟨Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_univ _⟩, rfl⟩, ?_⟩
    rintro w' ⟨_, hw'eq⟩
    rcases w'.2 with ⟨σ', hσ'I, _, hσ'L⟩
    have hw'IL : ∀ x : 𝓞 L, ‖w'.1 x - padRes L e x‖ < 1 := (hOrbit L hL w'.1).mpr ⟨σ', hσ'I, hσ'L⟩
    have hwIL : ∀ x : 𝓞 L, ‖w.1 x - padRes L e x‖ < 1 := (hOrbit L hL w.1).mpr ⟨σ.1, σ.2.1, fun _ => rfl⟩
    exact Subtype.ext (uniformizer_separates e N hAttain hL hπL_spec hw'IL hwIL hw'eq)
  have hprod_rel : ∏ w ∈ (Finset.univ : Finset Irel).erase w0, ‖vL (πL : L) - w.1 (πL : L)‖ =
      ∏ r ∈ S.erase πLN, ‖vN πLN - vN r‖ := by
    symm
    refine Finset.prod_bij (fun r hr => Classical.choose (hbi_rel r hr)) ?_ ?_ ?_ ?_
    · intro r hr; exact (Classical.choose_spec (hbi_rel r hr)).1.1
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Classical.choose_spec (hbi_rel r₁ hr₁)).1.2
      have h2 := (Classical.choose_spec (hbi_rel r₂ hr₂)).1.2
      exact vN.injective (h1.symm.trans ((congrArg (fun w : Irel => w.1 (πL : L)) heq).trans h2))
    · intro w hw
      rcases w.2 with ⟨σ, hσI, hσK, hσL⟩
      have hwne : w ≠ w0 := (Finset.mem_erase.mp hw).1
      have hrne : σ πLN ≠ πLN := fun heq => by
        apply hwne; apply Subtype.ext
        have hwIL : ∀ x : 𝓞 L, ‖w.1 x - padRes L e x‖ < 1 := (hOrbit L hL w.1).mpr ⟨σ, hσI, hσL⟩
        exact uniformizer_separates e N hAttain hL hπL_spec hwIL hvL_self
          ((hσL (πL : L)).symm.trans (congrArg vN heq))
      have hr_er : σ πLN ∈ S.erase πLN :=
        Finset.mem_erase.mpr ⟨hrne, (hS (σ πLN)).mpr ⟨⟨σ, hσI, hσK⟩, rfl⟩⟩
      exact ⟨σ πLN, hr_er, ((Classical.choose_spec (hbi_rel (σ πLN) hr_er)).2 w
        ⟨hw, (hσL (πL : L)).symm⟩).symm⟩
    · intro r hr; rw [(Classical.choose_spec (hbi_rel r hr)).1.2]; rfl
  have hrel_pos : ∀ w ∈ (Finset.univ : Finset Irel).erase w0, ‖vL (πL : L) - w.1 (πL : L)‖ ≠ 0 := by
    intro w hw h0
    have hwne : w ≠ w0 := (Finset.mem_erase.mp hw).1
    rcases w.2 with ⟨σ, hσI, _, hσL⟩
    have hwIL : ∀ x : 𝓞 L, ‖w.1 x - padRes L e x‖ < 1 := (hOrbit L hL w.1).mpr ⟨σ, hσI, hσL⟩
    exact hwne (Subtype.ext (uniformizer_separates e N hAttain hL hπL_spec hvL_self hwIL
      (sub_eq_zero.mp (norm_eq_zero.mp h0))).symm)
  have hterm : ∀ w ∈ (Finset.univ : Finset Irel).erase w0,
      padContact vL w.1 = -Real.log ‖vL (πL : L) - w.1 (πL : L)‖ := by
    intro w _
    rcases w.2 with ⟨σ, hσI, _, hσL⟩
    have hwIL : ∀ x : 𝓞 L, ‖w.1 x - padRes L e x‖ < 1 := (hOrbit L hL w.1).mpr ⟨σ, hσI, hσL⟩
    unfold padContact
    rw [hAttain L hL πL hπL_spec vL w.1 hvL_self hwIL]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Real.log_prod hrel_pos,
    hprod_rel, hQderiv_eq, map_prod, norm_prod]
  congr 2
  exact Finset.prod_congr rfl fun r _ => by rw [map_sub]

private lemma conclusion_one_and_four_setup
    (e : Pad p) (N : Amb) [NumberField N] [IsGalois ℚ N]
    (hOrbit : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (w : FinEmb A p),
      (∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1) ↔
      ∃ σ : N ≃ₐ[ℚ] N, IsInertia (padRes N e) σ ∧
        ∀ x : A, padRes N e (σ (IntermediateField.inclusion h x)) = w x)
    (hNormPow : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (x : A),
      x ≠ 0 → ∃ j : ℤ, ‖e x‖ ^ (Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}) = (p.val : ℝ) ^ j)
    (hUnif : ∀ (A : Amb) [NumberField A] (h : A ≤ N),
      ∃ π : 𝓞 A, 0 < ‖padRes A e π‖ ∧ ‖padRes A e π‖ < 1 ∧
        ‖padRes A e π‖ ^ (Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}) = (p.val : ℝ)⁻¹)
    (hAttain : ∀ (A : Amb) [NumberField A] (h : A ≤ N) (π : 𝓞 A),
      (0 < ‖padRes A e π‖ ∧ ‖padRes A e π‖ < 1 ∧
        ‖padRes A e π‖ ^ (Nat.card {w : FinEmb A p // ∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1}) = (p.val : ℝ)⁻¹) →
      ∀ v w : FinEmb A p, (∀ x : 𝓞 A, ‖v x - padRes A e x‖ < 1) → (∀ x : 𝓞 A, ‖w x - padRes A e x‖ < 1) →
        (⨆ y : 𝓞 A, ‖v y - w y‖) = ‖v π - w π‖)
    (K L : Amb) [NumberField K] [NumberField L] (hK : K ≤ N) (hL : L ≤ N)
    (hFix : ∀ σ : N ≃ₐ[ℚ] N, IsInertia (padRes N e) σ →
      (∀ x : L, σ (IntermediateField.inclusion hL x) = IntermediateField.inclusion hL x) →
      (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x)) :
    (localDiff L e = localDiff K e +
      (∑ᶠ w : {w : FinEmb L p // ∃ σ : N ≃ₐ[ℚ] N,
        IsInertia (padRes N e) σ ∧
        (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x) ∧
        ∀ x : L, padRes N e (σ (IntermediateField.inclusion hL x)) = w x},
        padContact (padRes L e) w.val)) ∧
    (∀ (hKL : K ≤ L) (d : ℕ), Module.finrank ℚ L ≤ d * Module.finrank ℚ K →
      localDiff L e ≤ localDiff K e + Real.log p.val + Real.log d) := by
  classical
  let vN : FinEmb N p := padRes N e
  let vK : FinEmb K p := padRes K e
  let vL : FinEmb L p := padRes L e
  let G : Subgroup (N ≃ₐ[ℚ] N) := inertiaSubgroup vN
  let HK : Subgroup (N ≃ₐ[ℚ] N) := fixInInertia vN K hK
  let HL : Subgroup (N ≃ₐ[ℚ] N) := fixInInertia vN L hL
  have hHL_le_HK : HL ≤ HK := fun σ hσ => ⟨hσ.1, hFix σ hσ.1 hσ.2⟩
  let MN : IntermediateField ℚ N := IntermediateField.fixedField HK
  let M : Amb := MN.map N.val
  have hKM : K ≤ M := fun z hz => ⟨⟨z, hK hz⟩, fun σ => σ.2.2 ⟨z, hz⟩, rfl⟩
  have hMN : M ≤ N := fun z hz => by rcases hz with ⟨y, _, rfl⟩; exact y.2
  haveI : Module.Finite ℚ M :=
    Module.Finite.of_injective (IntermediateField.inclusion hMN).toLinearMap
      (IntermediateField.inclusion hMN).injective
  haveI : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hHM_eq : fixInInertia vN M hMN = HK := by
    ext σ
    constructor
    · rintro ⟨_, hσM⟩
      have hfixMN : σ ∈ IntermediateField.fixingSubgroup MN := fun y =>
        hσM ⟨(y.1 : ℂ), ⟨y.1, y.2, rfl⟩⟩
      rwa [IntermediateField.fixingSubgroup_fixedField HK] at hfixMN
    · intro hσ
      refine ⟨hσ.1, fun x => ?_⟩
      rcases x.2 with ⟨y, hyMN, hyx⟩
      have heq : IntermediateField.inclusion hMN x = y := Subtype.ext hyx.symm
      rw [heq]
      exact hyMN ⟨σ, hσ⟩
  obtain ⟨πK, hπK_pos, hπK_lt, hπK_pow⟩ := hUnif K hK
  obtain ⟨πL, hπL_pos, hπL_lt, hπL_pow⟩ := hUnif L hL
  have hπK_spec : 0 < ‖vK πK‖ ∧ ‖vK πK‖ < 1 ∧
      ‖vK πK‖ ^ (Nat.card {w : FinEmb K p // ∀ x : 𝓞 K, ‖w x - vK x‖ < 1}) = (p.val : ℝ)⁻¹ :=
    ⟨hπK_pos, hπK_lt, hπK_pow⟩
  have hπL_spec : 0 < ‖vL πL‖ ∧ ‖vL πL‖ < 1 ∧
      ‖vL πL‖ ^ (Nat.card {w : FinEmb L p // ∀ x : 𝓞 L, ‖w x - vL x‖ < 1}) = (p.val : ℝ)⁻¹ :=
    ⟨hπL_pos, hπL_lt, hπL_pow⟩
  let eK : ℕ := Nat.card {w : FinEmb K p // ∀ x : 𝓞 K, ‖w x - vK x‖ < 1}
  let eM : ℕ := Nat.card {w : FinEmb M p // ∀ x : 𝓞 M, ‖w x - padRes M e x‖ < 1}
  let eL : ℕ := Nat.card {w : FinEmb L p // ∀ x : 𝓞 L, ‖w x - vL x‖ < 1}
  have heK_pos : 0 < eK := card_inertia_orbit_pos e K
  haveI : Fintype HK := Fintype.ofFinite _
  have heM_eq_eK : eM = eK := by
    have h1 := card_inertia_orbit_mul_fix e N hOrbit K hK
    have h2 := card_inertia_orbit_mul_fix e N hOrbit M hMN
    rw [hHM_eq] at h2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h2.trans h1.symm)
  let πLN : N := IntermediateField.inclusion hL (πL : L)
  let πKN : N := IntermediateField.inclusion hK (πK : K)
  let S : Finset N := (Finset.univ : Finset HK).image (fun σ => σ.1 πLN)
  have hπLN_mem_S : πLN ∈ S := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  let Irel := {w : FinEmb L p // ∃ σ : N ≃ₐ[ℚ] N, IsInertia vN σ ∧
    (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x) ∧
    ∀ x : L, vN (σ (IntermediateField.inclusion hL x)) = w x}
  have : Finite (FinEmb L p) := finite_finEmb L
  haveI : Fintype Irel := Fintype.ofFinite _
  have hsep_HK : ∀ σ τ : HK, σ.1 πLN = τ.1 πLN ↔
      (∀ x : L, σ.1 (IntermediateField.inclusion hL x) = τ.1 (IntermediateField.inclusion hL x)) := by
    intro σ τ
    constructor
    · intro hEq
      let w1 : FinEmb L p := (vN.comp σ.1.toRingHom).comp (IntermediateField.inclusion hL).toRingHom
      let w2 : FinEmb L p := (vN.comp τ.1.toRingHom).comp (IntermediateField.inclusion hL).toRingHom
      have hw1 : ∀ x : 𝓞 L, ‖w1 x - vL x‖ < 1 := (hOrbit L hL w1).mpr ⟨σ.1, σ.2.1, fun _ => rfl⟩
      have hw2 : ∀ x : 𝓞 L, ‖w2 x - vL x‖ < 1 := (hOrbit L hL w2).mpr ⟨τ.1, τ.2.1, fun _ => rfl⟩
      have hw12 : w1 = w2 := uniformizer_separates e N hAttain hL hπL_spec hw1 hw2 (congrArg vN hEq)
      intro x; exact vN.injective (congrArg (fun f : FinEmb L p => f x) hw12)
    · intro hAll; exact hAll (πL : L)
  let m : ℕ := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨πLN, hπLN_mem_S⟩
  have hm_eq_index : m * Nat.card HL = Nat.card HK := by
    let HLK : Subgroup HK := HL.subgroupOf HK
    let fS : HK → S := fun σ => ⟨σ.1 πLN, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩
    have hfS_eq : ∀ σ τ : HK, fS σ = fS τ ↔ σ⁻¹ * τ ∈ HLK := by
      intro σ τ
      constructor
      · intro h
        have hAll := (hsep_HK σ τ).mp (congrArg Subtype.val h)
        refine ⟨(σ⁻¹ * τ).2.1, fun x => ?_⟩
        change σ.1.symm (τ.1 (IntermediateField.inclusion hL x)) = IntermediateField.inclusion hL x
        rw [← hAll x, σ.1.symm_apply_apply]
      · intro h
        apply Subtype.ext
        have hx : σ.1.symm (τ.1 πLN) = πLN := h.2 (πL : L)
        have h2 := congrArg σ.1 hx
        rw [σ.1.apply_symm_apply] at h2
        exact h2.symm
    have hfS_surj : Function.Surjective fS := by
      rintro ⟨y, hy⟩; rcases Finset.mem_image.mp hy with ⟨σ, _, rfl⟩; exact ⟨σ, rfl⟩
    have hcardS : m = Nat.card S := by simp [m]
    have hcardHL : Nat.card HL = Nat.card HLK := by
      let eHL : HL ≃ HLK :=
        { toFun := fun x => ⟨⟨x.1, hHL_le_HK x.2⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr eHL
    rw [hcardS, hcardHL]
    exact card_quotient_of_surj HLK fS hfS_surj hfS_eq
  have heL_eq : eL = m * eK := by
    have h1 := card_inertia_orbit_mul_fix e N hOrbit K hK
    have h2 := card_inertia_orbit_mul_fix e N hOrbit L hL
    have h3 : eL * Nat.card HL = (m * eK) * Nat.card HL := by
      calc eL * Nat.card HL = Nat.card G := h2
        _ = eK * Nat.card HK := h1.symm
        _ = eK * (m * Nat.card HL) := by rw [hm_eq_index]
        _ = (m * eK) * Nat.card HL := by ring
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h3
  let Q : N[X] := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hS_inv : ∀ σ : HK, S.image σ.1 = S := by
    intro σ
    ext y
    simp only [Finset.mem_image, S]
    constructor
    · rintro ⟨_, ⟨τ, _, rfl⟩, rfl⟩; exact ⟨σ * τ, Finset.mem_univ _, rfl⟩
    · rintro ⟨τ, _, rfl⟩
      exact ⟨(σ⁻¹ * τ).1 πLN, ⟨σ⁻¹ * τ, Finset.mem_univ _, rfl⟩, by simp [AlgEquiv.mul_apply]⟩
  have hQ_map_HK : ∀ σ : HK, Q.map σ.1.toRingHom = Q := by
    intro σ
    dsimp only [Q]
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hfun : (fun r : N => Polynomial.X - Polynomial.C (σ.1.toRingHom r)) =
        fun r : N => Polynomial.X - Polynomial.C (σ.1 r) := rfl
    rw [hfun, ← Finset.prod_image (f := fun r => Polynomial.X - Polynomial.C r)
      (g := fun r => σ.1 r) (fun a _ b _ h => σ.1.injective h), hS_inv σ]
  have hQ_coeff_MN : ∀ i : ℕ, Q.coeff i ∈ MN := by
    intro i σ
    have h := congrArg (fun P : N[X] => P.coeff i) (hQ_map_HK σ)
    rw [Polynomial.coeff_map] at h
    exact h
  have hQ_coeff_int_N : ∀ i : ℕ, IsIntegral ℤ (Q.coeff i) := by
    refine prod_X_sub_C_coeff_isIntegral S fun r hr => ?_
    rcases Finset.mem_image.mp hr with ⟨σ, _, rfl⟩
    exact isIntegral_map_ringHom σ.1.toRingHom
      (isIntegral_map_ringHom (IntermediateField.inclusion hL).toRingHom πL.2)
  let coeffM : ℕ → 𝓞 M := fun i =>
    ⟨⟨(Q.coeff i : ℂ), ⟨Q.coeff i, hQ_coeff_MN i, rfl⟩⟩, by
      have h2 : IsIntegral ℤ ((Q.coeff i : ℂ)) := isIntegral_map_ringHom N.val.toRingHom (hQ_coeff_int_N i)
      exact (isIntegral_algebraMap_iff (A := M) (B := ℂ)).mp h2⟩
  have hcoeffM_val : ∀ i : ℕ, IntermediateField.inclusion hMN (coeffM i : M) = Q.coeff i := fun _ =>
    Subtype.ext rfl
  let πKM : 𝓞 M := ⟨IntermediateField.inclusion hKM (πK : K),
    isIntegral_map_ringHom (IntermediateField.inclusion hKM).toRingHom πK.2⟩
  have hπKM_spec : 0 < ‖padRes M e πKM‖ ∧ ‖padRes M e πKM‖ < 1 ∧
      ‖padRes M e πKM‖ ^ eM = (p.val : ℝ)⁻¹ := by
    rw [heM_eq_eK]; exact hπK_spec
  have hQ0_norm : ‖padRes M e (coeffM 0)‖ = ‖vL πL‖ ^ m := by
    change ‖vN (Q.coeff 0)‖ = ‖vL πL‖ ^ m
    have hQ0 : Q.coeff 0 = ∏ r ∈ S, (-r) := by
      dsimp only [Q]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      simp
    rw [hQ0, map_prod, norm_prod]
    have hterm : ∀ r ∈ S, ‖vN (-r)‖ = ‖vL πL‖ := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨σ, _, rfl⟩
      rw [map_neg, norm_neg, inertia_norm_eq vN σ.2.1 πLN]
      rfl
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  have hQ0_spec : 0 < ‖padRes M e (coeffM 0)‖ ∧ ‖padRes M e (coeffM 0)‖ < 1 ∧
      ‖padRes M e (coeffM 0)‖ ^ eM = (p.val : ℝ)⁻¹ := by
    rw [hQ0_norm, heM_eq_eK]
    refine ⟨pow_pos hπL_pos m, pow_lt_one₀ hπL_pos.le hπL_lt hm_pos.ne', ?_⟩
    rw [← pow_mul, ← heL_eq]; exact hπL_pow
  -- Fiber partition for Conclusion 1
  let IK := {w : FinEmb K p // ∀ x : 𝓞 K, ‖w x - vK x‖ < 1}
  let IL := {w : FinEmb L p // ∀ x : 𝓞 L, ‖w x - vL x‖ < 1}
  have : Finite (FinEmb K p) := finite_finEmb K
  haveI : Fintype IK := Fintype.ofFinite _
  haveI : Fintype IL := Fintype.ofFinite _
  let liftL : IL → G := fun w =>
    let h := (hOrbit L hL w.1).mp w.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hliftL_spec : ∀ w : IL, ∀ x : L, vN ((liftL w).1 (IntermediateField.inclusion hL x)) = w.1 x :=
    fun w => (Classical.choose_spec ((hOrbit L hL w.1).mp w.2)).2
  let proj : IL → IK := fun w =>
    ⟨(vN.comp (liftL w).1.toRingHom).comp (IntermediateField.inclusion hK).toRingHom,
      (hOrbit K hK _).mpr ⟨(liftL w).1, (liftL w).2, fun _ => rfl⟩⟩
  have hproj_well : ∀ (w : IL) (σ : G),
      (∀ x : L, vN (σ.1 (IntermediateField.inclusion hL x)) = w.1 x) →
      (∀ x : K, vN (σ.1 (IntermediateField.inclusion hK x)) = (proj w).1 x) := by
    intro w σ hσ x
    have hmem : ((liftL w)⁻¹ * σ).1 ∈ HL := by
      refine ⟨((liftL w)⁻¹ * σ).2, fun y => ?_⟩
      have h1 := vN.injective ((hσ y).trans (hliftL_spec w y).symm)
      change (liftL w).1.symm (σ.1 (IntermediateField.inclusion hL y)) = IntermediateField.inclusion hL y
      rw [h1, (liftL w).1.symm_apply_apply]
    have hmemK : ((liftL w)⁻¹ * σ).1 ∈ HK := hHL_le_HK hmem
    have h3 := congrArg (liftL w).1 (hmemK.2 x)
    have h4 : σ.1 (IntermediateField.inclusion hK x) = (liftL w).1 (IntermediateField.inclusion hK x) := by
      simpa [AlgEquiv.mul_apply] using h3
    exact congrArg vN h4
  have hfiber_sum_ne : ∀ u : IK, u.1 ≠ vK →
      ∑ w ∈ Finset.univ.filter (fun w : IL => proj w = u), padContact vL w.1 = padContact vK u.1 := by
    intro u hu_ne
    obtain ⟨g0, hg0I, hg0u⟩ := (hOrbit K hK u.1).mp u.2
    let g : G := ⟨g0, hg0I⟩
    have hg_not : g.1 ∉ HK := by
      intro hmem; apply hu_ne; ext x; rw [← hg0u x, hmem.2 x]; rfl
    let F : Finset IL := Finset.univ.filter (fun w : IL => proj w = u)
    have hbi : ∀ r ∈ S, ∃! w ∈ F, w.1 (πL : L) = vN (g.1 r) := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨σ, _, rfl⟩
      let gσ : G := ⟨g.1 * σ.1, isInertia_mul vN g.2 σ.2.1⟩
      let w : IL := ⟨(vN.comp gσ.1.toRingHom).comp (IntermediateField.inclusion hL).toRingHom,
        (hOrbit L hL _).mpr ⟨gσ.1, gσ.2, fun _ => rfl⟩⟩
      have hwF : w ∈ F := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply Subtype.ext; ext x
        rw [← hproj_well w gσ (fun _ => rfl) x]
        change vN (g.1 (σ.1 (IntermediateField.inclusion hK x))) = u.1 x
        rw [σ.2.2 x, hg0u x]
      refine ⟨w, ⟨hwF, rfl⟩, ?_⟩
      rintro w' ⟨_, hw'eq⟩
      exact Subtype.ext (uniformizer_separates e N hAttain hL hπL_spec w'.2 w.2 hw'eq)
    have hF_in_im : ∀ w ∈ F, ∃ r ∈ S, w.1 (πL : L) = vN (g.1 r) := by
      intro w hwF
      have hproj_u : proj w = u := (Finset.mem_filter.mp hwF).2
      have hσ_mem : (g⁻¹ * liftL w).1 ∈ HK := by
        refine ⟨(g⁻¹ * liftL w).2, fun x => ?_⟩
        have h1 : vN ((liftL w).1 (IntermediateField.inclusion hK x)) = vN (g.1 (IntermediateField.inclusion hK x)) := by
          change (proj w).1 x = vN (g0 (IntermediateField.inclusion hK x))
          rw [hproj_u, hg0u x]
        have h2 := vN.injective h1
        change g.1.symm ((liftL w).1 (IntermediateField.inclusion hK x)) = IntermediateField.inclusion hK x
        rw [h2, g.1.symm_apply_apply]
      refine ⟨(g⁻¹ * liftL w).1 πLN, Finset.mem_image.mpr ⟨⟨_, hσ_mem⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      have h3 : g.1 ((g⁻¹ * liftL w).1 πLN) = (liftL w).1 πLN := by simp [AlgEquiv.mul_apply]
      rw [h3]; exact (hliftL_spec w (πL : L)).symm
    have hF_ne_vL : ∀ w ∈ F, w.1 ≠ vL := by
      intro w hwF hEq
      have hproj_u : proj w = u := (Finset.mem_filter.mp hwF).2
      apply hu_ne; rw [← hproj_u]; ext x
      exact (hproj_well w 1 (fun y => by rw [hEq]; rfl) x).symm
    have hprod_eq : ∏ w ∈ F, ‖vL (πL : L) - w.1 (πL : L)‖ = ∏ r ∈ S, ‖vN πLN - vN (g.1 r)‖ := by
      symm
      refine Finset.prod_bij (fun r hr => Classical.choose (hbi r hr)) ?_ ?_ ?_ ?_
      · intro r hr; exact (Classical.choose_spec (hbi r hr)).1.1
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 := (Classical.choose_spec (hbi r₁ hr₁)).1.2
        have h2 := (Classical.choose_spec (hbi r₂ hr₂)).1.2
        exact g.1.injective (vN.injective (h1.symm.trans
          ((congrArg (fun w : IL => w.1 (πL : L)) heq).trans h2)))
      · intro w hw
        obtain ⟨r, hr, hrw⟩ := hF_in_im w hw
        exact ⟨r, hr, ((Classical.choose_spec (hbi r hr)).2 w ⟨hw, hrw⟩).symm⟩
      · intro r hr
        rw [(Classical.choose_spec (hbi r hr)).1.2]; rfl
    have hvL_self : ∀ x : 𝓞 L, ‖vL x - padRes L e x‖ < 1 := fun _ => by rw [sub_self, norm_zero]; exact zero_lt_one
    have hvK_self : ∀ x : 𝓞 K, ‖vK x - padRes K e x‖ < 1 := fun _ => by rw [sub_self, norm_zero]; exact zero_lt_one
    have hF_pos : ∀ w ∈ F, ‖vL (πL : L) - w.1 (πL : L)‖ ≠ 0 := by
      intro w hw h0
      exact hF_ne_vL w hw (uniformizer_separates e N hAttain hL hπL_spec hvL_self w.2
        (sub_eq_zero.mp (norm_eq_zero.mp h0))).symm
    have hsum_F : ∑ w ∈ F, padContact vL w.1 = -Real.log (∏ w ∈ F, ‖vL (πL : L) - w.1 (πL : L)‖) := by
      have hterm : ∀ w ∈ F, padContact vL w.1 = -Real.log ‖vL (πL : L) - w.1 (πL : L)‖ := by
        intro w _; unfold padContact
        rw [hAttain L hL πL hπL_spec vL w.1 hvL_self w.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Real.log_prod hF_pos]
    have hfp := fiber_poly_norm_eq e N hOrbit hAttain hK hL hMN hπK_spec hπL_pos hπL_lt hm_pos
      hπLN_mem_S coeffM hcoeffM_val πKM (Subtype.ext rfl) hπKM_spec hQ0_spec g hg_not
    rw [hsum_F, hprod_eq, hfp]
    unfold padContact
    rw [hAttain K hK πK hπK_spec vK u.1 hvK_self u.2, ← hg0u (πK : K)]
    rfl
  let u0 : IK := ⟨vK, fun _ => by rw [sub_self, norm_zero]; exact zero_lt_one⟩
  have hfiber_u0 : ∑ w ∈ Finset.univ.filter (fun w : IL => proj w = u0), padContact vL w.1 =
      ∑ w : Irel, padContact vL w.1 := by
    refine Finset.sum_bij (fun w hw => ⟨w.1, by
      have hpu : proj w = u0 := (Finset.mem_filter.mp hw).2
      refine ⟨(liftL w).1, (liftL w).2, fun x => ?_, hliftL_spec w⟩
      exact vN.injective (congrArg (fun u : IK => u.1 x) hpu)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ heq; exact Subtype.ext (congrArg (fun u : Irel => u.1) heq)
    · intro w _
      rcases w.2 with ⟨σ, hσI, hσK, hσL⟩
      have hwIL : ∀ x : 𝓞 L, ‖w.1 x - vL x‖ < 1 := (hOrbit L hL w.1).mpr ⟨σ, hσI, hσL⟩
      refine ⟨⟨w.1, hwIL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
      apply Subtype.ext; ext x
      rw [← hproj_well ⟨w.1, hwIL⟩ ⟨σ, hσI⟩ hσL x, hσK x]; rfl
    · intro _ _; rfl
  have hconcl1 : localDiff L e = localDiff K e + ∑ᶠ w : Irel, padContact vL w.1 := by
    rw [localDiff_eq_finsum_orbit e L, localDiff_eq_finsum_orbit e K,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have hpart := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset IL))
      (t := (Finset.univ : Finset IK)) (g := proj) (fun _ _ => Finset.mem_univ _)
      (f := fun w : IL => padContact vL w.1)).symm
    rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0), hfiber_u0]
    have herase : ∑ u ∈ Finset.univ.erase u0,
        ∑ w ∈ Finset.univ.filter (fun w : IL => proj w = u), padContact vL w.1 =
        ∑ u ∈ Finset.univ.erase u0, padContact vK u.1 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      exact hfiber_sum_ne u (fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h))
    rw [herase]
    have hK_eq : ∑ u : IK, padContact vK u.1 = ∑ u ∈ Finset.univ.erase u0, padContact vK u.1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0)]
      change padContact vK vK + _ = _
      rw [padContact_self, zero_add]
    rw [hK_eq, add_comm]
  refine ⟨hconcl1, ?_⟩
  -- Conclusion 4
  intro hKL d hd_rank
  rw [hconcl1]
  have hS_iff : ∀ r : N, r ∈ S ↔ ∃ σ : fixInInertia vN K hK, σ.1 πLN = r := fun r => by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]; rfl
  have hm_le_d : m ≤ d := orbit_card_le_finrank e N hK hL hKL πL S (fun r hr => (hS_iff r).mp hr) d hd_rank
  have hd_pos : 0 < d := lt_of_lt_of_le hm_pos hm_le_d
  have hrel_sum : ∑ᶠ w : Irel, padContact vL w.val =
      -Real.log ‖vN ((∏ r ∈ S, (Polynomial.X - Polynomial.C r)).derivative.eval πLN)‖ :=
    rel_sum_eq_neg_log_deriv e N hOrbit hAttain hK hL hπL_spec S hS_iff
  have hderiv_lb := deriv_norm_lower_bound e N hNormPow hL hMN hπL_pow hm_pos heK_pos
    heM_eq_eK heL_eq coeffM hcoeffM_val hm_le_d
  have hpd_pos : (0 : ℝ) < ((p.val : ℝ) * (d : ℝ))⁻¹ := by
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hd : (0 : ℝ) < d := by exact_mod_cast hd_pos
    positivity
  have hle := Real.log_le_log hpd_pos hderiv_lb
  have hp_ne : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  rw [Real.log_inv, Real.log_mul hp_ne hd_ne] at hle
  linarith [hrel_sum, hle]

end MainStage

end ClosureShaPadRelativeDifferentStageAux

open ClosureShaPadRelativeDifferentStageAux in
theorem Conjectures.Bsd.ClosureShaPadRelativeDifferentStage : (∀ (p : Nat.Primes) [Fact p.val.Prime]
  (e : OAI.NumberTheory.ShaFiniteness.Pad p)
  (N : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField N] [IsGalois ℚ N],
  (∀ (A : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField A] (h : A ≤ N) (w : OAI.NumberTheory.RankCircuits.FinEmb A p),
    (∀ x : NumberField.RingOfIntegers A, ‖w x - OAI.NumberTheory.ShaFiniteness.padRes A e x‖ < 1) ↔
    ∃ σ : N ≃ₐ[ℚ] N, OAI.NumberTheory.RankCircuits.IsInertia (OAI.NumberTheory.ShaFiniteness.padRes N e) σ ∧
      ∀ x : A, OAI.NumberTheory.ShaFiniteness.padRes N e (σ (IntermediateField.inclusion h x)) = w x) →
  (∀ (A : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField A] (h : A ≤ N) (x : A),
    x ≠ 0 → ∃ j : ℤ, ‖e x‖ ^ (Nat.card {w : OAI.NumberTheory.RankCircuits.FinEmb A p // ∀ x : NumberField.RingOfIntegers A, ‖w x - OAI.NumberTheory.ShaFiniteness.padRes A e x‖ < 1}) = (p.val : ℝ) ^ j) →
  (∀ (A : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField A] (h : A ≤ N),
    ∃ π : NumberField.RingOfIntegers A, 0 < ‖OAI.NumberTheory.ShaFiniteness.padRes A e π‖ ∧ ‖OAI.NumberTheory.ShaFiniteness.padRes A e π‖ < 1 ∧
        ‖OAI.NumberTheory.ShaFiniteness.padRes A e π‖ ^ (Nat.card {w : OAI.NumberTheory.RankCircuits.FinEmb A p // ∀ x : NumberField.RingOfIntegers A, ‖w x - OAI.NumberTheory.ShaFiniteness.padRes A e x‖ < 1}) = (p.val : ℝ)⁻¹) →
  (∀ (A : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField A] (h : A ≤ N) (π : NumberField.RingOfIntegers A),
    (0 < ‖OAI.NumberTheory.ShaFiniteness.padRes A e π‖ ∧ ‖OAI.NumberTheory.ShaFiniteness.padRes A e π‖ < 1 ∧
        ‖OAI.NumberTheory.ShaFiniteness.padRes A e π‖ ^ (Nat.card {w : OAI.NumberTheory.RankCircuits.FinEmb A p // ∀ x : NumberField.RingOfIntegers A, ‖w x - OAI.NumberTheory.ShaFiniteness.padRes A e x‖ < 1}) = (p.val : ℝ)⁻¹) →
    ∀ v w : OAI.NumberTheory.RankCircuits.FinEmb A p, (∀ x : NumberField.RingOfIntegers A, ‖v x - OAI.NumberTheory.ShaFiniteness.padRes A e x‖ < 1) → (∀ x : NumberField.RingOfIntegers A, ‖w x - OAI.NumberTheory.ShaFiniteness.padRes A e x‖ < 1) →
      (⨆ y : NumberField.RingOfIntegers A, ‖v y - w y‖) = ‖v π - w π‖) →
  (∀ (K L : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] [NumberField L] (hK : K ≤ N) (hL : L ≤ N),
    (∀ σ : N ≃ₐ[ℚ] N, OAI.NumberTheory.RankCircuits.IsInertia (OAI.NumberTheory.ShaFiniteness.padRes N e) σ →
      (∀ x : L, σ (IntermediateField.inclusion hL x) = (IntermediateField.inclusion hL x)) → (∀ x : K, σ (IntermediateField.inclusion hK x) = (IntermediateField.inclusion hK x))) →
    OAI.NumberTheory.ShaFiniteness.localDiff L e = OAI.NumberTheory.ShaFiniteness.localDiff K e +
      (∑ᶠ w : {w : OAI.NumberTheory.RankCircuits.FinEmb L p // ∃ σ : N ≃ₐ[ℚ] N,
        OAI.NumberTheory.RankCircuits.IsInertia (OAI.NumberTheory.ShaFiniteness.padRes N e) σ ∧ (∀ x : K, σ (IntermediateField.inclusion hK x) = (IntermediateField.inclusion hK x)) ∧
        ∀ x : L, OAI.NumberTheory.ShaFiniteness.padRes N e (σ (IntermediateField.inclusion hL x)) = w x}, OAI.NumberTheory.ShaFiniteness.padContact (OAI.NumberTheory.ShaFiniteness.padRes L e) w.val)) ∧
  (∀ (K L : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] [NumberField L] (hK : K ≤ N) (hL : L ≤ N),
    (∀ σ : N ≃ₐ[ℚ] N, OAI.NumberTheory.RankCircuits.IsInertia (OAI.NumberTheory.ShaFiniteness.padRes N e) σ →
      (∀ x : L, σ (IntermediateField.inclusion hL x) = (IntermediateField.inclusion hL x)) → (∀ x : K, σ (IntermediateField.inclusion hK x) = (IntermediateField.inclusion hK x))) →
    OAI.NumberTheory.ShaFiniteness.localDiff K e ≤ OAI.NumberTheory.ShaFiniteness.localDiff L e) ∧
  (∀ (K L : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] [NumberField L] [NumberField (K ⊔ L : OAI.NumberTheory.ShaFiniteness.Amb)]
    (hK : K ≤ N) (hL : L ≤ N), OAI.NumberTheory.ShaFiniteness.localDiff (K ⊔ L) e ≤ OAI.NumberTheory.ShaFiniteness.localDiff K e + OAI.NumberTheory.ShaFiniteness.localDiff L e) ∧
  (∀ (K L : OAI.NumberTheory.ShaFiniteness.Amb) [NumberField K] [NumberField L] (hK : K ≤ N) (hL : L ≤ N)
    (h : K ≤ L) (d : ℕ), Module.finrank ℚ L ≤ d * Module.finrank ℚ K →
    OAI.NumberTheory.ShaFiniteness.localDiff L e ≤ OAI.NumberTheory.ShaFiniteness.localDiff K e + Real.log p.val + Real.log d)) := by
  intro p _ e N _ _ hOrbit hNormPow hUnif hAttain
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ hK hL hFix
    exact (conclusion_one_and_four_setup e N hOrbit hNormPow hUnif hAttain K L hK hL hFix).1
  · intro K L _ _ hK hL hFix
    have h1 := (conclusion_one_and_four_setup e N hOrbit hNormPow hUnif hAttain K L hK hL hFix).1
    rw [h1]
    have hnn : 0 ≤ ∑ᶠ w : {w : FinEmb L p // ∃ σ : N ≃ₐ[ℚ] N,
        IsInertia (padRes N e) σ ∧
        (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x) ∧
        ∀ x : L, padRes N e (σ (IntermediateField.inclusion hL x)) = w x},
        padContact (padRes L e) w.val :=
      finsum_nonneg fun w => padContact_nonneg (padRes L e) w.val
    linarith
  · classical
    intro K L _ _ _ hK hL
    have hK_le : K ≤ (K ⊔ L : Amb) := le_sup_left
    have hL_le : L ≤ (K ⊔ L : Amb) := le_sup_right
    have hKL_N : K ⊔ L ≤ N := sup_le hK hL
    have hFix : ∀ σ : N ≃ₐ[ℚ] N, IsInertia (padRes N e) σ →
        (∀ x : (K ⊔ L : Amb), σ (IntermediateField.inclusion hKL_N x) = IntermediateField.inclusion hKL_N x) →
        (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x) := by
      intro σ _ hfixKL x
      exact hfixKL ⟨(x : ℂ), hK_le x.2⟩
    have h1 := (conclusion_one_and_four_setup e N hOrbit hNormPow hUnif hAttain K (K ⊔ L) hK hKL_N hFix).1
    rw [h1]
    let Irel := {w : FinEmb (K ⊔ L : Amb) p // ∃ σ : N ≃ₐ[ℚ] N,
      IsInertia (padRes N e) σ ∧
      (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x) ∧
      ∀ x : (K ⊔ L : Amb), padRes N e (σ (IntermediateField.inclusion hKL_N x)) = w x}
    have : Finite (FinEmb (K ⊔ L : Amb) p) := finite_finEmb _
    haveI : Fintype Irel := Fintype.ofFinite _
    have : Finite (FinEmb L p) := finite_finEmb L
    haveI : Fintype (FinEmb L p) := Fintype.ofFinite _
    let res : Irel → FinEmb L p := fun w => w.1.comp (IntermediateField.inclusion hL_le).toRingHom
    have hres_inj : Function.Injective res := by
      intro w₁ w₂ heq
      rcases w₁.2 with ⟨σ₁, _, hσ₁K, hσ₁KL⟩
      rcases w₂.2 with ⟨σ₂, _, hσ₂K, hσ₂KL⟩
      let E : Amb :=
        IntermediateField.mk
          (toSubalgebra := Subalgebra.mk
            (toSubsemiring := Subsemiring.mk
              (toSubmonoid := Submonoid.mk
                (toSubsemigroup := Subsemigroup.mk
                  {z : ℂ | ∃ h : z ∈ (K ⊔ L : Amb), w₁.1 ⟨z, h⟩ = w₂.1 ⟨z, h⟩}
                  (fun {a b} ⟨ha, hae⟩ ⟨hb, hbe⟩ =>
                    ⟨(⟨a, ha⟩ * ⟨b, hb⟩ : (K ⊔ L : Amb)).2, by
                      change w₁.1 (⟨a, ha⟩ * ⟨b, hb⟩) = w₂.1 (⟨a, ha⟩ * ⟨b, hb⟩)
                      rw [map_mul, map_mul, hae, hbe]⟩))
                ⟨(1 : (K ⊔ L : Amb)).2, by change w₁.1 1 = w₂.1 1; rw [map_one, map_one]⟩)
              (fun {a b} ⟨ha, hae⟩ ⟨hb, hbe⟩ =>
                ⟨(⟨a, ha⟩ + ⟨b, hb⟩ : (K ⊔ L : Amb)).2, by
                  change w₁.1 (⟨a, ha⟩ + ⟨b, hb⟩) = w₂.1 (⟨a, ha⟩ + ⟨b, hb⟩)
                  rw [map_add, map_add, hae, hbe]⟩)
              ⟨(0 : (K ⊔ L : Amb)).2, by change w₁.1 0 = w₂.1 0; rw [map_zero, map_zero]⟩)
            (fun q =>
              ⟨(K ⊔ L : Amb).algebraMap_mem q, by
                have h1' : (⟨algebraMap ℚ ℂ q, (K ⊔ L : Amb).algebraMap_mem q⟩ : (K ⊔ L : Amb)) =
                    (q : (K ⊔ L : Amb)) := by
                  apply Subtype.ext; simp
                rw [h1', map_ratCast, map_ratCast]⟩))
          (fun {a} ⟨ha, hae⟩ =>
            ⟨(⟨a, ha⟩⁻¹ : (K ⊔ L : Amb)).2, by
              change w₁.1 (⟨a, ha⟩⁻¹) = w₂.1 (⟨a, ha⟩⁻¹)
              rw [map_inv₀, map_inv₀, hae]⟩)
      have hKL_le_E : K ⊔ L ≤ E := by
        refine sup_le ?_ ?_
        · intro z hz
          refine ⟨hK_le hz, ?_⟩
          rw [← hσ₁KL ⟨z, hK_le hz⟩, ← hσ₂KL ⟨z, hK_le hz⟩]
          have hinc : IntermediateField.inclusion hKL_N ⟨z, hK_le hz⟩ =
              IntermediateField.inclusion hK ⟨z, hz⟩ := Subtype.ext rfl
          rw [hinc, hσ₁K ⟨z, hz⟩, hσ₂K ⟨z, hz⟩]
        · intro z hz
          refine ⟨hL_le hz, ?_⟩
          exact congrArg (fun f : FinEmb L p => f ⟨z, hz⟩) heq
      apply Subtype.ext; ext x
      rcases hKL_le_E x.2 with ⟨_, hxe⟩
      exact hxe
    have hterm_le : ∀ w : Irel, padContact (padRes (K ⊔ L : Amb) e) w.1 ≤ padContact (padRes L e) (res w) := by
      intro w
      by_cases hw : w.1 = padRes (K ⊔ L : Amb) e
      · rw [hw, padContact_self]; exact padContact_nonneg _ _
      · have hres_ne : res w ≠ padRes L e := by
          intro hEq
          let w0 : Irel := ⟨padRes (K ⊔ L : Amb) e, ⟨1, isInertia_one _, fun _ => rfl, fun _ => rfl⟩⟩
          exact hw (congrArg Subtype.val (hres_inj hEq : w = w0))
        unfold padContact
        have hposL : 0 < ⨆ x : 𝓞 L, ‖padRes L e x - (res w) x‖ := ciSup_emb_diff_pos_of_ne hres_ne.symm
        have hsup_le : (⨆ x : 𝓞 L, ‖padRes L e x - (res w) x‖) ≤
            ⨆ x : 𝓞 (K ⊔ L : Amb), ‖padRes (K ⊔ L : Amb) e x - w.1 x‖ := by
          refine ciSup_le fun x => ?_
          let xKL : 𝓞 (K ⊔ L : Amb) := ⟨IntermediateField.inclusion hL_le (x : L),
            isIntegral_map_ringHom (IntermediateField.inclusion hL_le).toRingHom x.2⟩
          have hle := le_ciSup (bddAbove_emb_diff (padRes (K ⊔ L : Amb) e) w.1) xKL
          exact hle
        have hlog := Real.log_le_log hposL hsup_le
        linarith
    have hsum_le : ∑ᶠ w : Irel, padContact (padRes (K ⊔ L : Amb) e) w.1 ≤ localDiff L e := by
      unfold localDiff localDiffAt
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      calc ∑ w : Irel, padContact (padRes (K ⊔ L : Amb) e) w.1
          ≤ ∑ w : Irel, padContact (padRes L e) (res w) := Finset.sum_le_sum fun w _ => hterm_le w
        _ = ∑ u ∈ Finset.univ.image res, padContact (padRes L e) u :=
            (Finset.sum_image (fun a _ b _ h => hres_inj h)).symm
        _ ≤ ∑ u : FinEmb L p, padContact (padRes L e) u :=
            Finset.sum_le_univ_sum_of_nonneg fun u => padContact_nonneg (padRes L e) u
    linarith
  · intro K L _ _ hK hL hKL d hd
    have hFix : ∀ σ : N ≃ₐ[ℚ] N, IsInertia (padRes N e) σ →
        (∀ x : L, σ (IntermediateField.inclusion hL x) = IntermediateField.inclusion hL x) →
        (∀ x : K, σ (IntermediateField.inclusion hK x) = IntermediateField.inclusion hK x) := by
      intro σ _ hfixL x
      have hxL : IntermediateField.inclusion hK x = IntermediateField.inclusion hL (IntermediateField.inclusion hKL x) :=
        Subtype.ext rfl
      rw [hxL, hfixL]
    exact (conclusion_one_and_four_setup e N hOrbit hNormPow hUnif hAttain K L hK hL hFix).2 hKL d hd
