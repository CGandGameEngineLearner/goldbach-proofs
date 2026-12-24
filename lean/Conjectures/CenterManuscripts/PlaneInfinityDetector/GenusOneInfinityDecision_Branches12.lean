import Mathlib
import Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
import Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision_AddLaw
import Conjectures.CenterManuscripts.SystemAlgebraicDecision
import Conjectures.CenterManuscripts.EliminationQuotient
import Conjectures.CenterManuscripts.EliminationIntegralWitness
import Conjectures.CenterManuscripts.HilbertHeightEnumeration

namespace Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision

open Polynomial MvPolynomial WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.CenterManuscripts.PlaneInfinityDetector.CosetEnumeration
open HilbertExactEvaluation HilbertRationalCodec

lemma rational_irred {l : T} (h : absq l) : Irreducible (q l) := by
  let f := algebraMap ℚ K
  have hi : Irreducible (MvPolynomial.map f (q l)) := by
    unfold q
    rw [MvPolynomial.map_map, show f.comp (Int.castRingHom ℚ) = Int.castRingHom K by ext; simp]
    exact h
  have reflect (p : MvPolynomial (Fin 2) ℚ) (hp : IsUnit (MvPolynomial.map f p)) : IsUnit p := by
    obtain ⟨h₁, h₂⟩ := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hp
    rw [MvPolynomial.coeff_map, isUnit_iff_ne_zero, map_ne_zero_iff _ f.injective] at h₁
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C, MvPolynomial.coeff_map, ← MvPolynomial.map_C] at h₂
    exact MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr
      ⟨_, isUnit_iff_ne_zero.mpr h₁, MvPolynomial.map_injective f f.injective h₂⟩
  refine ⟨fun hu => hi.not_isUnit (hu.map _), fun a b he => ?_⟩
  rw [he, map_mul] at hi
  exact (hi.isUnit_or_isUnit rfl).imp (reflect a) (reflect b)

lemma finite_of_irred_not_dvd {p g : MvPolynomial (Fin 2) ℚ} (hp : Irreducible p) (hnd : ¬ p ∣ g) :
    {u : ℚ × ℚ | MvPolynomial.eval ![u.1, u.2] p = 0 ∧ MvPolynomial.eval ![u.1, u.2] g = 0}.Finite := by
  classical
  have hfin := Conjectures.CenterManuscripts.EliminationQuotient p g hp hnd
  obtain ⟨f₀, a₀, b₀, hf₀, h₀⟩ := Conjectures.CenterManuscripts.EliminationIntegralWitness p g hfin 0
  obtain ⟨f₁, a₁, b₁, hf₁, h₁⟩ := Conjectures.CenterManuscripts.EliminationIntegralWitness p g hfin 1
  refine (((f₀.aroots ℚ).toFinset.finite_toSet.prod (f₁.aroots ℚ).toFinset.finite_toSet)).subset ?_
  rintro ⟨x, y⟩ ⟨hp0, hg0⟩
  let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℤ] ℚ := (MvPolynomial.eval ![x, y]).toIntAlgHom
  have hmem0 : x ∈ (f₀.aroots ℚ).toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨hf₀, ?_⟩
    have hc := congrArg ev h₀
    rw [← Polynomial.aeval_algHom_apply] at hc
    have hX : ev (MvPolynomial.X 0) = x := MvPolynomial.eval_X 0
    rw [hX] at hc
    change Polynomial.aeval x f₀ = MvPolynomial.eval ![x, y] (a₀ * p + b₀ * g) at hc
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, hp0, hg0, mul_zero, add_zero] at hc
    exact hc
  have hmem1 : y ∈ (f₁.aroots ℚ).toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨hf₁, ?_⟩
    have hc := congrArg ev h₁
    rw [← Polynomial.aeval_algHom_apply] at hc
    have hX : ev (MvPolynomial.X 1) = y := MvPolynomial.eval_X 1
    rw [hX] at hc
    change Polynomial.aeval y f₁ = MvPolynomial.eval ![x, y] (a₁ * p + b₁ * g) at hc
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, hp0, hg0, mul_zero, add_zero] at hc
    exact hc
  exact ⟨hmem0, hmem1⟩

noncomputable def weierPoly (A B : ℚ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - MvPolynomial.C A * MvPolynomial.X 0 - MvPolynomial.C B

noncomputable def weierCubic {F : Type*} [CommRing F] [Algebra ℚ F] (A B : ℚ) : Polynomial F :=
  Polynomial.X ^ 3 + Polynomial.C (algebraMap ℚ F A) * Polynomial.X + Polynomial.C (algebraMap ℚ F B)

lemma weierPoly_canonical {F : Type*} [CommRing F] [Algebra ℚ F] (A B : ℚ)
    (g : MvPolynomial (Fin 2) F) :
    ∃ (a b : Polynomial F) (h : MvPolynomial (Fin 2) F),
      g = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) a +
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b * MvPolynomial.X 1 +
          h * MvPolynomial.map (algebraMap ℚ F) (weierPoly A B) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C c, 0, 0, ?_⟩
    simp [Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p r hp hr =>
    obtain ⟨a₁, b₁, h₁, hp'⟩ := hp
    obtain ⟨a₂, b₂, h₂, hr'⟩ := hr
    refine ⟨a₁ + a₂, b₁ + b₂, h₁ + h₂, ?_⟩
    rw [hp', hr', map_add, map_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, b, h, hp'⟩ := hp
    fin_cases i
    · refine ⟨Polynomial.X * a, Polynomial.X * b, h * MvPolynomial.X 0, ?_⟩
      simp only [Fin.zero_eta, hp', map_mul, Polynomial.aeval_X]
      ring
    · refine ⟨weierCubic (F := F) A B * b, a, h * MvPolynomial.X 1 +
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b, ?_⟩
      simp only [Fin.mk_one, hp', map_mul]
      have hcw : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) (weierCubic (F := F) A B) +
          MvPolynomial.map (algebraMap ℚ F) (weierPoly A B) = MvPolynomial.X 1 ^ 2 := by
        simp only [weierCubic, weierPoly, map_add, map_sub, map_mul, map_pow,
          Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.map_X, MvPolynomial.map_C,
          MvPolynomial.algebraMap_eq]
        ring
      linear_combination -Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b * hcw

lemma weierPoly_norm_ne_zero {F : Type*} [Field F] [Algebra ℚ F] (A B : ℚ)
    {a b : Polynomial F} (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 - weierCubic A B * b ^ 2 ≠ 0 := by
  have hc_deg : (weierCubic (F := F) A B).natDegree = 3 := by
    unfold weierCubic
    have h1 : (Polynomial.C (algebraMap ℚ F A) * Polynomial.X +
        Polynomial.C (algebraMap ℚ F B)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
        (by simp))
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using lt_of_le_of_lt h1 (by decide))]
    simp
  have hc_ne : weierCubic (F := F) A B ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hc_deg
    omega
  intro heq
  have hsq : a ^ 2 = weierCubic A B * b ^ 2 := sub_eq_zero.mp heq
  by_cases hb : b = 0
  · subst hb
    rw [zero_pow (by decide), mul_zero] at hsq
    have ha : a = 0 := eq_zero_of_pow_eq_zero hsq
    rcases hab with h | h
    · exact h ha
    · exact h rfl
  · have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_pow (by decide)] at hsq
      exact mul_ne_zero hc_ne (pow_ne_zero 2 hb) hsq.symm
    have hdeg := congrArg Polynomial.natDegree hsq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hc_ne (pow_ne_zero 2 hb),
      Polynomial.natDegree_pow, hc_deg] at hdeg
    omega

lemma degreeOf_aeval_X0_zero {F : Type*} [CommRing F] (p : Polynomial F) :
    MvPolynomial.degreeOf 1 (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) p) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hmem : ∀ r : Polynomial F, ∀ m ∈ (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) r).support,
      m 1 = 0 := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      intro m hm
      rw [map_add] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hp₁ m h
      · exact hp₂ m h
    | monomial n c =>
      intro m hm
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        MvPolynomial.C_mul_X_pow_eq_monomial] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      rw [heq]
      simp
  exact le_of_eq (hmem p m hm)

lemma degreeOf_weierPoly {F : Type*} [Field F] [Algebra ℚ F] (A B : ℚ) :
    MvPolynomial.degreeOf 1 (MvPolynomial.map (algebraMap ℚ F) (weierPoly A B)) = 2 := by
  have heq : MvPolynomial.map (algebraMap ℚ F) (weierPoly A B) =
      MvPolynomial.X 1 ^ 2 -
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) (weierCubic (F := F) A B) := by
    simp only [weierPoly, weierCubic, map_sub, map_add, map_mul, map_pow, MvPolynomial.map_X,
      MvPolynomial.map_C, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    ring
  rw [heq]
  apply le_antisymm
  · refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.degreeOf_pow_le _ _ _).trans (by rw [MvPolynomial.degreeOf_X]; simp)
    · rw [degreeOf_aeval_X0_zero]; omega
  · rw [MvPolynomial.degreeOf_eq_sup]
    have hmem : Finsupp.single (1 : Fin 2) 2 ∈
        (MvPolynomial.X 1 ^ 2 - Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)
          (weierCubic (F := F) A B)).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
      have h0 : (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)
          (weierCubic (F := F) A B)).coeff (Finsupp.single 1 2) = 0 := by
        by_contra hne
        have hle := (MvPolynomial.degreeOf_le_iff (n := (1 : Fin 2))).mp (le_refl _) _
          (MvPolynomial.mem_support_iff.mpr hne)
        rw [degreeOf_aeval_X0_zero] at hle
        simp at hle
      rw [h0, sub_zero]
      exact one_ne_zero
    have hle := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 1) hmem
    simpa using hle

lemma weierPoly_dvd_iff_canonical_zero {F : Type*} [Field F] [Algebra ℚ F] (A B : ℚ)
    {g : MvPolynomial (Fin 2) F} {a b : Polynomial F} {h : MvPolynomial (Fin 2) F}
    (hg : g = Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) a +
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b * MvPolynomial.X 1 +
        h * MvPolynomial.map (algebraMap ℚ F) (weierPoly A B)) :
    MvPolynomial.map (algebraMap ℚ F) (weierPoly A B) ∣ g ↔ a = 0 ∧ b = 0 := by
  set Wp := MvPolynomial.map (algebraMap ℚ F) (weierPoly A B)
  constructor
  · rintro ⟨r, hr⟩
    by_contra hab
    have hor : a ≠ 0 ∨ b ≠ 0 := by tauto
    have hlin : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) a +
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b * MvPolynomial.X 1 =
        (r - h) * Wp := by
      linear_combination -hg + hr
    have hnorm : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F)
        (a ^ 2 - weierCubic (F := F) A B * b ^ 2) =
        ((r - h) * (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) a -
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b * MvPolynomial.X 1) +
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b) ^ 2) * Wp := by
      have hcw : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) (weierCubic (F := F) A B) + Wp =
          MvPolynomial.X 1 ^ 2 := by
        simp only [Wp, weierCubic, weierPoly, map_add, map_sub, map_mul, map_pow,
          Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.map_X, MvPolynomial.map_C,
          MvPolynomial.algebraMap_eq]
        ring
      simp only [map_sub, map_mul, map_pow]
      linear_combination
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) a -
          Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b * MvPolynomial.X 1) * hlin -
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b) ^ 2 * hcw
    set qf := (r - h) * (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) a -
        Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b * MvPolynomial.X 1) +
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) b) ^ 2
    have hWp_ne : Wp ≠ 0 := by
      intro h0
      have hd := degreeOf_weierPoly (F := F) A B
      rw [show MvPolynomial.map (algebraMap ℚ F) (weierPoly A B) = Wp from rfl, h0,
        MvPolynomial.degreeOf_zero] at hd
      omega
    have hqf0 : qf = 0 := by
      by_contra hqne
      have hd := congrArg (MvPolynomial.degreeOf 1) hnorm
      rw [degreeOf_aeval_X0_zero, MvPolynomial.degreeOf_mul_eq hqne hWp_ne,
        degreeOf_weierPoly] at hd
      omega
    rw [hqf0, zero_mul] at hnorm
    have hinj : Function.Injective
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) :
          Polynomial F →ₐ[F] MvPolynomial (Fin 2) F) := by
      intro p₁ p₂ hp12
      let ev0 : MvPolynomial (Fin 2) F →ₐ[F] Polynomial F := MvPolynomial.aeval ![Polynomial.X, 0]
      have hc := congrArg ev0 hp12
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at hc
      have hX0 : ev0 (MvPolynomial.X 0) = Polynomial.X := by simp [ev0]
      rw [hX0, Polynomial.aeval_X_left_apply, Polynomial.aeval_X_left_apply] at hc
      exact hc
    exact weierPoly_norm_ne_zero A B hor (hinj (hnorm.trans (map_zero _).symm))
  · rintro ⟨rfl, rfl⟩
    refine ⟨h, ?_⟩
    rw [hg]
    simp [mul_comm]

lemma finite_roots_on_E_of_not_dvd {A B : ℚ} {g : MvPolynomial (Fin 2) ℚ}
    (hnd : ¬ weierPoly A B ∣ g) :
    {u : ℚ × ℚ | u.2 ^ 2 = u.1 ^ 3 + A * u.1 + B ∧ MvPolynomial.eval ![u.1, u.2] g = 0}.Finite := by
  classical
  obtain ⟨a, b, h, hg⟩ := weierPoly_canonical (F := ℚ) A B g
  have hmapW : MvPolynomial.map (algebraMap ℚ ℚ) (weierPoly A B) = weierPoly A B :=
    MvPolynomial.map_id _
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hnot
    push Not at hnot
    apply hnd
    rw [← hmapW]
    exact (weierPoly_dvd_iff_canonical_zero A B hg).mpr hnot
  set N : Polynomial ℚ := a ^ 2 - weierCubic A B * b ^ 2
  have hN : N ≠ 0 := weierPoly_norm_ne_zero A B hab
  have hsub : {u : ℚ × ℚ | u.2 ^ 2 = u.1 ^ 3 + A * u.1 + B ∧ MvPolynomial.eval ![u.1, u.2] g = 0} ⊆
      ⋃ x ∈ (N.roots.toFinset : Set ℚ),
        {u : ℚ × ℚ | u.1 = x ∧ u.2 ∈ ((Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + A * x + B)).roots.toFinset : Set ℚ)} := by
    rintro ⟨x, y⟩ ⟨he, hg0⟩
    have hW0 : MvPolynomial.eval ![x, y] (weierPoly A B) = 0 := by
      simp only [weierPoly, MvPolynomial.eval_sub, MvPolynomial.eval_pow, MvPolynomial.eval_mul,
        MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he
    have hlin : a.eval x + b.eval x * y = 0 := by
      have hc := congrArg (MvPolynomial.eval ![x, y]) hg
      rw [hg0, hmapW] at hc
      have h1 : ∀ p : Polynomial ℚ,
          MvPolynomial.eval ![x, y] (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) p) =
          p.eval x := fun p => by
        change MvPolynomial.aeval ![x, y] (Polynomial.aeval (MvPolynomial.X 0) p) = _
        rw [← Polynomial.aeval_algHom_apply]
        simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
        Matrix.cons_val_one, h1, hW0, mul_zero, add_zero] at hc
      exact hc.symm
    have hNx : N.eval x = 0 := by
      simp only [N, weierCubic, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination (a.eval x - b.eval x * y) * hlin + (b.eval x) ^ 2 * he
    refine Set.mem_iUnion₂.mpr ⟨x, ?_, rfl, ?_⟩
    · simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hN, Polynomial.IsRoot]
      exact hNx
    · have hqne : (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + A * x + B) : Polynomial ℚ) ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial ℚ => p.coeff 2) h0
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_zero] at hc
        norm_num at hc
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqne,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      linear_combination he
  refine (Set.Finite.biUnion (Finset.finite_toSet N.roots.toFinset) fun x _ => ?_).subset hsub
  refine ((Finset.finite_toSet (Polynomial.X ^ 2 - Polynomial.C (x ^ 3 + A * x + B)).roots.toFinset).image
    (fun y => (x, y))).subset ?_
  rintro ⟨u, v⟩ ⟨rfl, hv⟩
  exact ⟨v, hv, rfl⟩

lemma exists_point_on_E_ne_zero (A B : ℚ) {g₁ g₂ : MvPolynomial (Fin 2) K}
    (h1 : ¬ MvPolynomial.map (algebraMap ℚ K) (weierPoly A B) ∣ g₁)
    (h2 : ¬ MvPolynomial.map (algebraMap ℚ K) (weierPoly A B) ∣ g₂) :
    ∃ u v : K, v ^ 2 = u ^ 3 + algebraMap ℚ K A * u + algebraMap ℚ K B ∧
      MvPolynomial.aeval ![u, v] g₁ ≠ 0 ∧ MvPolynomial.aeval ![u, v] g₂ ≠ 0 := by
  classical
  obtain ⟨a₁, b₁, h₁, hg₁⟩ := weierPoly_canonical (F := K) A B g₁
  obtain ⟨a₂, b₂, h₂, hg₂⟩ := weierPoly_canonical (F := K) A B g₂
  have hab₁ : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact h1 ((weierPoly_dvd_iff_canonical_zero A B hg₁).mpr hnot)
  have hab₂ : a₂ ≠ 0 ∨ b₂ ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact h2 ((weierPoly_dvd_iff_canonical_zero A B hg₂).mpr hnot)
  set N₁ : Polynomial K := a₁ ^ 2 - weierCubic A B * b₁ ^ 2
  set N₂ : Polynomial K := a₂ ^ 2 - weierCubic A B * b₂ ^ 2
  have hN12 : N₁ * N₂ ≠ 0 := mul_ne_zero (weierPoly_norm_ne_zero A B hab₁)
    (weierPoly_norm_ne_zero A B hab₂)
  have hinfK : (Set.univ : Set K).Infinite := Set.infinite_univ
  obtain ⟨u, _, hu⟩ := (hinfK.sdiff (Finset.finite_toSet (N₁ * N₂).roots.toFinset)).nonempty
  have hNu : (N₁ * N₂).eval u ≠ 0 := by
    intro hz
    exact hu (by simp [Polynomial.mem_roots hN12, Polynomial.IsRoot, hz])
  have hN1u : N₁.eval u ≠ 0 := left_ne_zero_of_mul (by simpa [Polynomial.eval_mul] using hNu)
  have hN2u : N₂.eval u ≠ 0 := right_ne_zero_of_mul (by simpa [Polynomial.eval_mul] using hNu)
  set c0 : K := u ^ 3 + algebraMap ℚ K A * u + algebraMap ℚ K B
  set qv : Polynomial K := Polynomial.X ^ 2 - Polynomial.C c0
  have hqv_deg : qv.degree ≠ 0 := by
    have hnd : qv.natDegree = 2 := by
      unfold qv
      rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_C]; simp)]
      simp
    intro h0
    have : qv.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
    omega
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root qv hqv_deg
  have hveq : v ^ 2 = u ^ 3 + algebraMap ℚ K A * u + algebraMap ℚ K B := by
    simp only [qv, c0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hv
    exact sub_eq_zero.mp hv
  have hW0 : MvPolynomial.aeval ![u, v] (MvPolynomial.map (algebraMap ℚ K) (weierPoly A B)) = 0 := by
    simp only [weierPoly, map_sub, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination hveq
  have evalX0 : ∀ p : Polynomial K,
      MvPolynomial.aeval ![u, v] (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) p) =
      p.eval u := fun p => by
    rw [← Polynomial.aeval_algHom_apply]
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  refine ⟨u, v, hveq, ?_, ?_⟩
  · intro hg10
    have hlin : a₁.eval u + b₁.eval u * v = 0 := by
      have hc := congrArg (MvPolynomial.aeval ![u, v]) hg₁
      rw [hg10] at hc
      simp only [map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
        evalX0, hW0, mul_zero, add_zero] at hc
      exact hc.symm
    apply hN1u
    simp only [N₁, weierCubic, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination (a₁.eval u - b₁.eval u * v) * hlin + (b₁.eval u) ^ 2 * hveq
  · intro hg20
    have hlin : a₂.eval u + b₂.eval u * v = 0 := by
      have hc := congrArg (MvPolynomial.aeval ![u, v]) hg₂
      rw [hg20] at hc
      simp only [map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
        evalX0, hW0, mul_zero, add_zero] at hc
      exact hc.symm
    apply hN2u
    simp only [N₂, weierCubic, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination (a₂.eval u - b₂.eval u * v) * hlin + (b₂.eval u) ^ 2 * hveq

private noncomputable def coeffProj (π : K →ₗ[ℚ] ℚ) (f : MvPolynomial (Fin 2) K) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (π (f.coeff m))

private lemma coeff_coeffProj (π : K →ₗ[ℚ] ℚ) (f : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ) :
    (coeffProj π f).coeff m = π (f.coeff m) := by
  unfold coeffProj
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_ite_eq' f.support m]
    simp [hm]
  · rw [Finset.sum_ite_eq' f.support m]
    have h0 : f.coeff m = 0 := by
      by_contra hne
      exact hm (MvPolynomial.mem_support_iff.mpr hne)
    simp [hm, h0]

private lemma coeffProj_sub (π : K →ₗ[ℚ] ℚ) (f g : MvPolynomial (Fin 2) K) :
    coeffProj π (f - g) = coeffProj π f - coeffProj π g := by
  ext m
  rw [MvPolynomial.coeff_sub, coeff_coeffProj, coeff_coeffProj, coeff_coeffProj,
    MvPolynomial.coeff_sub, map_sub]

private lemma coeffProj_map_mul (π : K →ₗ[ℚ] ℚ) (p : MvPolynomial (Fin 2) ℚ)
    (h : MvPolynomial (Fin 2) K) :
    coeffProj π (MvPolynomial.map (algebraMap ℚ K) p * h) = p * coeffProj π h := by
  ext m
  rw [coeff_coeffProj, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [MvPolynomial.coeff_map, coeff_coeffProj, ← Algebra.smul_def, map_smul, smul_eq_mul]

private lemma coeffProj_C_mul_map (π : K →ₗ[ℚ] ℚ) (c : K) (p : MvPolynomial (Fin 2) ℚ) :
    coeffProj π (MvPolynomial.C c * MvPolynomial.map (algebraMap ℚ K) p) =
      MvPolynomial.C (π c) * p := by
  ext m
  rw [coeff_coeffProj, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma dvd_of_map_dvd {p g : MvPolynomial (Fin 2) ℚ}
    (h : MvPolynomial.map (algebraMap ℚ K) p ∣ MvPolynomial.map (algebraMap ℚ K) g) :
    p ∣ g := by
  obtain ⟨r, hr⟩ := h
  have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have hπ1 : π 1 = 1 := by
    have := LinearMap.congr_fun hπ 1
    simpa using this
  refine ⟨coeffProj π r, ?_⟩
  have hc := congrArg (coeffProj π) hr
  rw [coeffProj_map_mul] at hc
  have hg : coeffProj π (MvPolynomial.map (algebraMap ℚ K) g) = g := by
    have h1 := coeffProj_C_mul_map π 1 g
    simpa [hπ1] using h1
  rw [hg] at hc
  exact hc

lemma not_dvd_sub_C_K {p r d : MvPolynomial (Fin 2) ℚ}
    (hd : ¬ p ∣ d) (hnc : ∀ x₀ : ℚ, ¬ p ∣ r - MvPolynomial.C x₀ * d) (lam : K) :
    ¬ MvPolynomial.map (algebraMap ℚ K) p ∣
        MvPolynomial.map (algebraMap ℚ K) r -
        MvPolynomial.C lam * MvPolynomial.map (algebraMap ℚ K) d := by
  intro hdvd
  by_cases hrat : ∃ x₀ : ℚ, lam = algebraMap ℚ K x₀
  · obtain ⟨x₀, rfl⟩ := hrat
    apply hnc x₀
    apply dvd_of_map_dvd
    simpa [map_sub, map_mul, MvPolynomial.map_C] using hdvd
  · obtain ⟨h, hh⟩ := hdvd
    let S : Submodule ℚ K := Submodule.span ℚ {(1 : K)}
    let qm : K →ₗ[ℚ] K ⧸ S := S.mkQ
    have hqlam : qm lam ≠ 0 := by
      intro hz
      have hmem : lam ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hz
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨x₀, hx₀⟩ := hmem
      exact hrat ⟨x₀, by rw [← hx₀, Algebra.smul_def, mul_one]⟩
    let emb : ℚ →ₗ[ℚ] K ⧸ S := LinearMap.toSpanSingleton ℚ (K ⧸ S) (qm lam)
    have hemb : LinearMap.ker emb = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro a b hab
      have hsub : (a - b) • qm lam = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hab
      rcases smul_eq_zero.mp hsub with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 hqlam
    obtain ⟨ψ, hψ⟩ := emb.exists_leftInverse_of_injective hemb
    let π : K →ₗ[ℚ] ℚ := ψ.comp qm
    have hπ1 : π 1 = 0 := by
      change ψ (qm 1) = 0
      have hq1 : qm 1 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl)
      rw [hq1, map_zero]
    have hπlam : π lam = 1 := by
      have := LinearMap.congr_fun hψ 1
      simpa [π, emb] using this
    have hc := congrArg (coeffProj π) hh
    rw [coeffProj_sub, coeffProj_map_mul, coeffProj_C_mul_map, hπlam, map_one, one_mul] at hc
    have hr0 : coeffProj π (MvPolynomial.map (algebraMap ℚ K) r) = 0 := by
      have h1 := coeffProj_C_mul_map π 1 r
      simpa [hπ1] using h1
    rw [hr0, zero_sub] at hc
    exact hd ⟨-coeffProj π h, by linear_combination -hc⟩

lemma exists_point_on_irred_ne_zero {p g : MvPolynomial (Fin 2) K}
    (hp : Irreducible p) (hnd : ¬ p ∣ g) :
    ∃ u v : K, MvPolynomial.aeval ![u, v] p = 0 ∧ MvPolynomial.aeval ![u, v] g ≠ 0 := by
  classical
  let A := MvPolynomial (Fin 2) K
  let I : Ideal A := Ideal.span ({p} : Set A)
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  let L := FractionRing (A ⧸ I)
  let φ : A →ₐ[K] L := (IsScalarTower.toAlgHom K (A ⧸ I) L).comp (Ideal.Quotient.mkₐ K I)
  have hφp : φ p = 0 := by
    change algebraMap (A ⧸ I) L (Ideal.Quotient.mk I p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
  have hφg : φ g ≠ 0 := by
    intro hz
    have hmk : Ideal.Quotient.mk I g = 0 :=
      (IsFractionRing.injective (A ⧸ I) L) (hz.trans (map_zero _).symm)
    exact hnd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk))
  let ι : Fin 2 → Fin 3 := Fin.castSucc
  let B := MvPolynomial (Fin 3) K
  let J : Ideal B := Ideal.span ({MvPolynomial.rename ι p, 1 - MvPolynomial.X 2 * MvPolynomial.rename ι g} : Set B)
  have hJ : J ≠ ⊤ := by
    intro htop
    let ev : B →ₐ[K] L := MvPolynomial.aeval ![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), (φ g)⁻¹]
    have hev_rename : ∀ r : A, ev (MvPolynomial.rename ι r) = φ r := by
      intro r
      rw [MvPolynomial.aeval_rename]
      have hfn : (![φ (MvPolynomial.X 0), φ (MvPolynomial.X 1), (φ g)⁻¹] ∘ ι) =
          fun i : Fin 2 => φ (MvPolynomial.X i) := by
        funext i
        fin_cases i <;> rfl
      rw [hfn]
      induction r using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X a i ha => rw [map_mul, map_mul, ha, MvPolynomial.aeval_X]
    have hzero : ∀ b ∈ J, ev b = 0 := by
      intro b hb
      refine Submodule.span_induction ?_ (map_zero ev) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hb
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx2
      · rw [hev_rename, hφp]
      · rw [Set.mem_singleton_iff.mp hx2, map_sub, map_one, map_mul, hev_rename]
        have hX2 : ev (MvPolynomial.X 2) = (φ g)⁻¹ := MvPolynomial.aeval_X _ 2
        rw [hX2, inv_mul_cancel₀ hφg, sub_self]
    have h1 := hzero 1 (htop ▸ Submodule.mem_top)
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hx_mem : ∀ b ∈ J, MvPolynomial.aeval x b = 0 := fun b hb => by
    have hm : b ∈ M := hle hb
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
    exact hm
  have h1 := hx_mem (MvPolynomial.rename ι p) (Ideal.subset_span (Set.mem_insert _ _))
  have h2 := hx_mem (1 - MvPolynomial.X 2 * MvPolynomial.rename ι g)
    (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hxι : x ∘ ι = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.aeval_rename, hxι] at h1
  rw [map_sub, map_one, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, hxι] at h2
  refine ⟨x 0, x 1, h1, ?_⟩
  intro hg0
  rw [hg0, mul_zero, sub_zero] at h2
  exact one_ne_zero h2

lemma exists_denseIntPoly_of_finite (S : Set K) (hS : S.Finite) :
    ∃ h : DenseIntPoly, denseNonZero h = true ∧
      ∀ α ∈ S, Polynomial.aeval α (toPolyF (denseToFracList h)) = 0 := by
  classical
  set P : Polynomial ℚ := ∏ α ∈ hS.toFinset, minpoly ℚ α
  have hPne : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun α _ => ?_
    exact minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  have hPzero : ∀ α ∈ S, Polynomial.aeval α P = 0 := by
    intro α hα
    rw [map_prod]
    exact Finset.prod_eq_zero (hS.mem_toFinset.mpr hα) (minpoly.aeval ℚ α)
  set D : ℕ := ∏ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (P.coeff i).pos
  let h : DenseIntPoly :=
    (List.range (P.natDegree + 1)).map fun i => (P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ)
  have hpoly : toPolyF (denseToFracList h) = Polynomial.C (D : ℚ) * P := by
    ext i
    rw [coeff_toPolyF, Polynomial.coeff_C_mul]
    by_cases hi : i < P.natDegree + 1
    · have hlen : i < (denseToFracList h).length := by simp [denseToFracList, h, hi]
      rw [List.getD_eq_getElem _ _ hlen]
      simp only [denseToFracList, h, List.getElem_map, List.getElem_range, value, signedValue,
        Nat.cast_one, div_one]
      set z : ℤ := (P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ)
      have hsub : ((z.toNat : ℤ) - ((-z).toNat : ℤ)) = z := by omega
      have hsubQ : ((z.toNat : ℚ) - ((-z).toNat : ℚ)) = (z : ℚ) := by exact_mod_cast hsub
      rw [hsubQ]
      set c := P.coeff i
      have hdvd : c.den ∣ D :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
      have hmul : (D / c.den : ℕ) * c.den = D := Nat.div_mul_cancel hdvd
      have hmulQ : ((D / c.den : ℕ) : ℚ) * (c.den : ℚ) = (D : ℚ) := by
        exact_mod_cast hmul
      have hden_ne : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
      dsimp only [z]
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [← Rat.num_div_den c]
      field_simp
      rw [mul_comm (D : ℚ), ← hmulQ]
      ring
    · have hge : (denseToFracList h).length ≤ i := by simp [denseToFracList, h]; omega
      rw [List.getD_eq_default _ _ hge, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hne : toPolyF (denseToFracList h) ≠ 0 := by
    rw [hpoly]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hDpos.ne')) hPne
  refine ⟨h, (denseNonZero_iff h).mpr hne, fun α hα => ?_⟩
  rw [hpoly, map_mul, hPzero α hα, mul_zero]

noncomputable def embed2 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  MvPolynomial.rename (fun i : Fin 2 => (i : ℕ))

noncomputable def toPlane2 (p : Poly) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval (fun i => if i = 0 then MvPolynomial.X 0 else if i = 1 then MvPolynomial.X 1 else 0)
    (SystemOps.P p)

lemma P_restrictN_two (p : Poly) :
    SystemOps.P (restrictN 2 p) = embed2 (toPlane2 p) := by
  unfold restrictN toPlane2 embed2
  rw [SystemOps.substEq, MvPolynomial.rename_eq_aeval, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  rcases i with _ | _ | k
  · simp [P_varP]
  · simp [P_varP]
  · simp [SystemOps.nil]

lemma aeval_restrictN_two {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F) (p : Poly) :
    MvPolynomial.aeval x (SystemOps.P (restrictN 2 p)) =
      MvPolynomial.aeval ![x 0, x 1] (toPlane2 p) := by
  rw [P_restrictN_two, embed2, MvPolynomial.aeval_rename]
  have h1 : (x ∘ fun i : Fin 2 => (i : ℕ)) = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h1]

lemma aeval_shiftN_two {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F) (k : ℕ) (p : Poly) :
    MvPolynomial.aeval x (SystemOps.P (shiftN k 2 p)) =
      MvPolynomial.aeval ![x k, x (k + 1)] (toPlane2 p) := by
  rw [aeval_shiftN, toPlane2, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  rcases i with _ | _ | n
  · simp
  · simp
  · simp

lemma toPlane2_of_embed2 {p : Poly} {g : MvPolynomial (Fin 2) ℚ}
    (h : SystemOps.P p = embed2 g) : toPlane2 p = g := by
  unfold toPlane2
  rw [h, embed2, MvPolynomial.aeval_rename]
  have hfn : ((fun i : ℕ => if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)
      else if i = 1 then MvPolynomial.X 1 else 0) ∘
      fun i : Fin 2 => (i : ℕ)) = MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  rw [hfn, MvPolynomial.aeval_X_left_apply]

def maxDegX (l : T) : ℕ := l.foldr (fun t m => max t.2.1 m) 0
def maxDegY (l : T) : ℕ := l.foldr (fun t m => max t.2.2 m) 0

lemma prim_maxDegX : Primrec maxDegX :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (prim_nat_max.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂

lemma prim_maxDegY : Primrec maxDegY :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (prim_nat_max.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂

lemma le_maxDegX {l : T} {t : ℤ × ℕ × ℕ} (ht : t ∈ l) : t.2.1 ≤ maxDegX l := by
  induction l with
  | nil => cases ht
  | cons a r ih =>
    rcases List.mem_cons.mp ht with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

lemma le_maxDegY {l : T} {t : ℤ × ℕ × ℕ} (ht : t ∈ l) : t.2.2 ≤ maxDegY l := by
  induction l with
  | nil => cases ht
  | cons a r ih =>
    rcases List.mem_cons.mp ht with rfl | hr
    · exact le_max_left _ _
    · exact (ih hr).trans (le_max_right _ _)

def clearedEval (l : T) (p₁ q₁ p₂ q₂ : Poly) : Poly :=
  let D₁ := maxDegX l
  let D₂ := maxDegY l
  l.foldr (fun t acc =>
    addP (mulP (constInt t.1)
      (mulP (mulP (powP p₁ t.2.1) (powP q₁ (D₁ - t.2.1)))
        (mulP (powP p₂ t.2.2) (powP q₂ (D₂ - t.2.2))))) acc) []

lemma prim_clearedEval :
    Primrec (fun s : T × (Poly × Poly × Poly × Poly) =>
      clearedEval s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) := by
  let α := T × (Poly × Poly × Poly × Poly)
  let β := α × ((ℤ × ℕ × ℕ) × Poly)
  have hD₁ : Primrec (fun s : β => maxDegX s.1.1) := prim_maxDegX.comp (Primrec.fst.comp Primrec.fst)
  have hD₂ : Primrec (fun s : β => maxDegY s.1.1) := prim_maxDegY.comp (Primrec.fst.comp Primrec.fst)
  have hp₁ : Primrec (fun s : β => s.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq₁ : Primrec (fun s : β => s.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hp₂ : Primrec (fun s : β => s.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hq₂ : Primrec (fun s : β => s.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hc : Primrec (fun s : β => s.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hi : Primrec (fun s : β => s.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hj : Primrec (fun s : β => s.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hacc : Primrec (fun s : β => s.2.2) := Primrec.snd.comp Primrec.snd
  have hterm := prim_mulP.comp (prim_constInt.comp hc)
    (prim_mulP.comp
      (prim_mulP.comp (prim_powP.comp hp₁ hi) (prim_powP.comp hq₁ (Primrec.nat_sub.comp hD₁ hi)))
      (prim_mulP.comp (prim_powP.comp hp₂ hj) (prim_powP.comp hq₂ (Primrec.nat_sub.comp hD₂ hj))))
  exact Primrec.list_foldr Primrec.fst (Primrec.const ([] : Poly)) (prim_addP.comp hterm hacc).to₂

lemma aeval_map_rat_K (u v : ℚ) (g : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.aeval ![algebraMap ℚ K u, algebraMap ℚ K v] g =
      algebraMap ℚ K (MvPolynomial.eval ![u, v] g) := by
  rw [MvPolynomial.aeval_eq_eval₂Hom]
  change MvPolynomial.eval₂ (algebraMap ℚ K) ![algebraMap ℚ K u, algebraMap ℚ K v] g =
    algebraMap ℚ K (MvPolynomial.eval₂ (RingHom.id ℚ) ![u, v] g)
  have h := MvPolynomial.hom_eval₂ g (RingHom.id ℚ) (algebraMap ℚ K) ![u, v]
  rw [RingHom.comp_id] at h
  rw [h]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma aeval_q_eq_poly (u v : K) (l : T) :
    MvPolynomial.aeval ![u, v] (q l) = MvPolynomial.aeval ![u, v] (poly l) := by
  rw [q, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom, MvPolynomial.aeval_eq_eval₂Hom,
    show (algebraMap ℚ K).comp (Int.castRingHom ℚ) = algebraMap ℤ K from Subsingleton.elim _ _]

lemma aeval_clearedEval {F : Type*} [Field F] [Algebra ℚ F]
    (x : ℕ → F) (l : T) (p₁ q₁ p₂ q₂ : Poly)
    (hq₁ : MvPolynomial.aeval x (SystemOps.P q₁) ≠ 0)
    (hq₂ : MvPolynomial.aeval x (SystemOps.P q₂) ≠ 0) :
    MvPolynomial.aeval x (SystemOps.P (clearedEval l p₁ q₁ p₂ q₂)) =
      (MvPolynomial.aeval x (SystemOps.P q₁)) ^ maxDegX l *
      (MvPolynomial.aeval x (SystemOps.P q₂)) ^ maxDegY l *
      MvPolynomial.aeval
        ![MvPolynomial.aeval x (SystemOps.P p₁) / MvPolynomial.aeval x (SystemOps.P q₁),
          MvPolynomial.aeval x (SystemOps.P p₂) / MvPolynomial.aeval x (SystemOps.P q₂)]
        (q l) := by
  set D₁ := maxDegX l
  set D₂ := maxDegY l
  have hgen : ∀ (r : T), (∀ t ∈ r, t.2.1 ≤ D₁ ∧ t.2.2 ≤ D₂) →
      MvPolynomial.aeval x (SystemOps.P (r.foldr (fun t acc =>
        addP (mulP (constInt t.1)
          (mulP (mulP (powP p₁ t.2.1) (powP q₁ (D₁ - t.2.1)))
            (mulP (powP p₂ t.2.2) (powP q₂ (D₂ - t.2.2))))) acc) [])) =
      (MvPolynomial.aeval x (SystemOps.P q₁)) ^ D₁ *
      (MvPolynomial.aeval x (SystemOps.P q₂)) ^ D₂ *
      MvPolynomial.aeval
        ![MvPolynomial.aeval x (SystemOps.P p₁) / MvPolynomial.aeval x (SystemOps.P q₁),
          MvPolynomial.aeval x (SystemOps.P p₂) / MvPolynomial.aeval x (SystemOps.P q₂)]
        (q r) := by
    intro r
    induction r with
    | nil =>
      intro _
      simp [SystemOps.nil, q, poly]
    | cons t r ih =>
      intro hle
      have ht := hle t List.mem_cons_self
      have hr : ∀ s ∈ r, s.2.1 ≤ D₁ ∧ s.2.2 ≤ D₂ := fun s hs => hle s (List.mem_cons_of_mem t hs)
      simp only [List.foldr_cons, P_addP, P_mulP, P_constInt, P_powP, map_add, map_mul, map_pow,
        MvPolynomial.aeval_C]
      rw [ih hr]
      have hpoly : q (t :: r) =
          MvPolynomial.C (t.1 : ℚ) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 + q r := by
        simp [q, poly]
      rw [hpoly, map_add, mul_add]
      congr 1
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]
      set vq₁ := MvPolynomial.aeval x (SystemOps.P q₁)
      set vq₂ := MvPolynomial.aeval x (SystemOps.P q₂)
      have hq1_split : vq₁ ^ D₁ = vq₁ ^ t.2.1 * vq₁ ^ (D₁ - t.2.1) := by
        rw [← pow_add, Nat.add_sub_of_le ht.1]
      have hq2_split : vq₂ ^ D₂ = vq₂ ^ t.2.2 * vq₂ ^ (D₂ - t.2.2) := by
        rw [← pow_add, Nat.add_sub_of_le ht.2]
      have h1 : vq₁ ^ t.2.1 ≠ 0 := pow_ne_zero _ hq₁
      have h2 : vq₂ ^ t.2.2 ≠ 0 := pow_ne_zero _ hq₂
      rw [hq1_split, hq2_split]
      field_simp
  exact hgen l fun t ht => ⟨le_maxDegX ht, le_maxDegY ht⟩

def weierAffPoly (fA fB : Fraction) (uIdx vIdx : ℕ) : Poly :=
  subP (powP (varP vIdx) 2)
    (addP (addP (powP (varP uIdx) 3) (mulP (constFrac fA) (varP uIdx))) (constFrac fB))

lemma prim_weierAffPoly :
    Primrec (fun s : (Fraction × Fraction) × (ℕ × ℕ) =>
      weierAffPoly s.1.1 s.1.2 s.2.1 s.2.2) :=
  prim_subP.comp
    (prim_powP.comp (prim_varP.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))
    (prim_addP.comp
      (prim_addP.comp
        (prim_powP.comp (prim_varP.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 3))
        (prim_mulP.comp (prim_constFrac.comp (Primrec.fst.comp Primrec.fst))
          (prim_varP.comp (Primrec.fst.comp Primrec.snd))))
      (prim_constFrac.comp (Primrec.snd.comp Primrec.fst)))

lemma aeval_weierAffPoly {F : Type*} [CommRing F] [Algebra ℚ F]
    {fA fB : Fraction} (hfA : fA.2 ≠ 0) (hfB : fB.2 ≠ 0)
    (x : ℕ → F) (uIdx vIdx : ℕ) :
    MvPolynomial.aeval x (SystemOps.P (weierAffPoly fA fB uIdx vIdx)) =
      (x vIdx) ^ 2 - ((x uIdx) ^ 3 + algebraMap ℚ F (value fA) * x uIdx + algebraMap ℚ F (value fB)) := by
  simp only [weierAffPoly, P_subP, P_addP, P_mulP, P_powP, P_varP, P_constFrac hfA,
    P_constFrac hfB, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C]

def discNZBool (fA fB : Fraction) : Bool :=
  !decide (fracZero (add (mul (fromNatF 4) (pow fA 3)) (mul (fromNatF 27) (pow fB 2))))

lemma prim_discNZBool : Primrec₂ discNZBool :=
  (prim_bool_not.comp
    (prim_fracZero.decide.comp
      (prim_add.comp
        (prim_mul.comp (Primrec.const (fromNatF 4)) (prim_pow.comp Primrec.fst (Primrec.const 3)))
        (prim_mul.comp (Primrec.const (fromNatF 27)) (prim_pow.comp Primrec.snd (Primrec.const 2)))))).to₂

lemma discNZBool_iff {fA fB : Fraction} (hfA : fA.2 ≠ 0) (hfB : fB.2 ≠ 0) :
    discNZBool fA fB = true ↔ 4 * value fA ^ 3 + 27 * value fB ^ 2 ≠ 0 := by
  unfold discNZBool
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  obtain ⟨hd3, hv3⟩ := pow_spec fA hfA 3
  obtain ⟨hd2, hv2⟩ := pow_spec fB hfB 2
  have h1d : (mul (fromNatF 4) (pow fA 3)).2 ≠ 0 := Nat.mul_ne_zero (fromNatF_den 4) hd3
  have h2d : (mul (fromNatF 27) (pow fB 2)).2 ≠ 0 := Nat.mul_ne_zero (fromNatF_den 27) hd2
  rw [fracZero_iff _ (Nat.mul_ne_zero h1d h2d), value_add _ _ h1d h2d,
    value_mul _ _ (fromNatF_den 4) hd3, value_mul _ _ (fromNatF_den 27) hd2,
    value_fromNatF, value_fromNatF, hv3, hv2]
  norm_num

structure YesWitness (l : T) : Type where
  A : ℚ
  B : ℚ
  p₁ : MvPolynomial (Fin 2) ℚ
  q₁ : MvPolynomial (Fin 2) ℚ
  p₂ : MvPolynomial (Fin 2) ℚ
  q₂ : MvPolynomial (Fin 2) ℚ
  isElliptic : (shortE A B).IsElliptic
  rankPos : 0 < Module.finrank ℤ (shortE A B).toAffine.Point
  ndvd_q₁ : ¬ (weierPoly A B ∣ q₁)
  ndvd_q₂ : ¬ (weierPoly A B ∣ q₂)
  nonconst : (∀ x₀ : ℚ, ¬ (weierPoly A B ∣ p₁ - MvPolynomial.C x₀ * q₁)) ∨
             (∀ y₀ : ℚ, ¬ (weierPoly A B ∣ p₂ - MvPolynomial.C y₀ * q₂))
  maps_into : ∀ u v : K,
    v ^ 2 = u ^ 3 + algebraMap ℚ K A * u + algebraMap ℚ K B →
    MvPolynomial.aeval ![u, v] q₁ ≠ 0 →
    MvPolynomial.aeval ![u, v] q₂ ≠ 0 →
    MvPolynomial.aeval
      ![MvPolynomial.aeval ![u, v] p₁ / MvPolynomial.aeval ![u, v] q₁,
        MvPolynomial.aeval ![u, v] p₂ / MvPolynomial.aeval ![u, v] q₂] (poly l) = 0

def YesSpec (l : T) : Prop := Nonempty (YesWitness l)

abbrev YesCert := (ℚ × ℚ) × (Poly × Poly × Poly × Poly)

def yesSysDom (fA fB : Fraction) (q₁ q₂ : Poly) : List Poly :=
  [weierAffPoly fA fB 0 1, subP (mulP (varP 2) (mulP q₁ q₂)) SystemOps.one]

def yesSysNC (fA fB : Fraction) (p q : Poly) : List Poly :=
  let p' := shiftN 2 2 p
  let q' := shiftN 2 2 q
  [weierAffPoly fA fB 0 1, weierAffPoly fA fB 2 3,
    subP (mulP (varP 4) (mulP (mulP q q') (subP (mulP p q') (mulP p' q)))) SystemOps.one]

def yesSysMap (l : T) (fA fB : Fraction) (p₁ q₁ p₂ q₂ : Poly) : List Poly :=
  [weierAffPoly fA fB 0 1,
    subP (mulP (varP 2) (mulP (mulP q₁ q₂) (clearedEval l p₁ q₁ p₂ q₂))) SystemOps.one]

lemma prim_yesSysDom :
    Primrec (fun s : (Fraction × Fraction) × (Poly × Poly) =>
      yesSysDom s.1.1 s.1.2 s.2.1 s.2.2) :=
  Primrec.list_cons.comp
    (prim_weierAffPoly.comp (Primrec.fst.pair (Primrec.const (0, 1))))
    (Primrec.list_cons.comp
      (prim_subP.comp (prim_mulP.comp (Primrec.const (varP 2))
        (prim_mulP.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
        (Primrec.const SystemOps.one))
      (Primrec.const []))

lemma prim_yesSysNC :
    Primrec (fun s : (Fraction × Fraction) × (Poly × Poly) =>
      yesSysNC s.1.1 s.1.2 s.2.1 s.2.2) := by
  let α := (Fraction × Fraction) × (Poly × Poly)
  have hw1 : Primrec (fun s : α => weierAffPoly s.1.1 s.1.2 0 1) :=
    (prim_weierAffPoly.comp (Primrec.fst.pair (Primrec.const (0, 1)))).of_eq fun _ => rfl
  have hw2 : Primrec (fun s : α => weierAffPoly s.1.1 s.1.2 2 3) :=
    (prim_weierAffPoly.comp (Primrec.fst.pair (Primrec.const (2, 3)))).of_eq fun _ => rfl
  have hp : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun s : α => s.2.2) := Primrec.snd.comp Primrec.snd
  have hp' : Primrec (fun s : α => shiftN 2 2 s.2.1) :=
    (prim_shiftN.comp ((Primrec.const (2, 2)).pair hp)).of_eq fun _ => rfl
  have hq' : Primrec (fun s : α => shiftN 2 2 s.2.2) :=
    (prim_shiftN.comp ((Primrec.const (2, 2)).pair hq)).of_eq fun _ => rfl
  have hqq : Primrec (fun s : α => mulP s.2.2 (shiftN 2 2 s.2.2)) :=
    (prim_mulP.comp hq hq').of_eq fun _ => rfl
  have h1 : Primrec (fun s : α => mulP s.2.1 (shiftN 2 2 s.2.2)) :=
    (prim_mulP.comp hp hq').of_eq fun _ => rfl
  have h2 : Primrec (fun s : α => mulP (shiftN 2 2 s.2.1) s.2.2) :=
    (prim_mulP.comp hp' hq).of_eq fun _ => rfl
  have hdiff : Primrec (fun s : α =>
      subP (mulP s.2.1 (shiftN 2 2 s.2.2)) (mulP (shiftN 2 2 s.2.1) s.2.2)) :=
    (prim_subP.comp h1 h2).of_eq fun _ => rfl
  have hprod : Primrec (fun s : α =>
      mulP (mulP s.2.2 (shiftN 2 2 s.2.2))
        (subP (mulP s.2.1 (shiftN 2 2 s.2.2)) (mulP (shiftN 2 2 s.2.1) s.2.2))) :=
    (prim_mulP.comp hqq hdiff).of_eq fun _ => rfl
  have h3 : Primrec (fun s : α =>
      subP (mulP (varP 4) (mulP (mulP s.2.2 (shiftN 2 2 s.2.2))
        (subP (mulP s.2.1 (shiftN 2 2 s.2.2)) (mulP (shiftN 2 2 s.2.1) s.2.2)))) SystemOps.one) :=
    (prim_subP.comp (prim_mulP.comp (Primrec.const (varP 4)) hprod) (Primrec.const SystemOps.one)).of_eq
      fun _ => rfl
  have hl1 : Primrec (fun s : α => [subP (mulP (varP 4) (mulP (mulP s.2.2 (shiftN 2 2 s.2.2))
        (subP (mulP s.2.1 (shiftN 2 2 s.2.2)) (mulP (shiftN 2 2 s.2.1) s.2.2)))) SystemOps.one]) :=
    (Primrec.list_cons.comp h3 (Primrec.const [])).of_eq fun _ => rfl
  have hl2 : Primrec (fun s : α => weierAffPoly s.1.1 s.1.2 2 3 ::
      [subP (mulP (varP 4) (mulP (mulP s.2.2 (shiftN 2 2 s.2.2))
        (subP (mulP s.2.1 (shiftN 2 2 s.2.2)) (mulP (shiftN 2 2 s.2.1) s.2.2)))) SystemOps.one]) :=
    (Primrec.list_cons.comp hw2 hl1).of_eq fun _ => rfl
  refine (Primrec.list_cons.comp hw1 hl2).of_eq fun s => ?_
  dsimp only [yesSysNC]

lemma prim_yesSysMap :
    Primrec (fun s : (T × (Fraction × Fraction)) × (Poly × Poly × Poly × Poly) =>
      yesSysMap s.1.1 s.1.2.1 s.1.2.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) := by
  let α := (T × (Fraction × Fraction)) × (Poly × Poly × Poly × Poly)
  have hw : Primrec (fun s : α => weierAffPoly s.1.2.1 s.1.2.2 0 1) :=
    (prim_weierAffPoly.comp ((Primrec.snd.comp Primrec.fst).pair (Primrec.const (0, 1)))).of_eq
      fun _ => rfl
  have hq₁ : Primrec (fun s : α => s.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq₂ : Primrec (fun s : α => s.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hqq : Primrec (fun s : α => mulP s.2.2.1 s.2.2.2.2) :=
    (prim_mulP.comp hq₁ hq₂).of_eq fun _ => rfl
  have hcl : Primrec (fun s : α => clearedEval s.1.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) :=
    (prim_clearedEval.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).of_eq fun _ => rfl
  have hprod : Primrec (fun s : α =>
      mulP (mulP s.2.2.1 s.2.2.2.2) (clearedEval s.1.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)) :=
    (prim_mulP.comp hqq hcl).of_eq fun _ => rfl
  have h2 : Primrec (fun s : α =>
      subP (mulP (varP 2)
        (mulP (mulP s.2.2.1 s.2.2.2.2) (clearedEval s.1.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)))
        SystemOps.one) :=
    (prim_subP.comp (prim_mulP.comp (Primrec.const (varP 2)) hprod) (Primrec.const SystemOps.one)).of_eq
      fun _ => rfl
  have hl1 : Primrec (fun s : α =>
      [subP (mulP (varP 2)
        (mulP (mulP s.2.2.1 s.2.2.2.2) (clearedEval s.1.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)))
        SystemOps.one]) :=
    (Primrec.list_cons.comp h2 (Primrec.const [])).of_eq fun _ => rfl
  refine (Primrec.list_cons.comp hw hl1).of_eq fun s => ?_
  dsimp only [yesSysMap]

def checkYes (r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ) (fSys : List Poly → Bool)
    (l : T) (c : YesCert) : Bool :=
  let A := c.1.1
  let B := c.1.2
  let fA := fromRatF A
  let fB := fromRatF B
  let p₁ := restrictN 2 c.2.1
  let q₁ := restrictN 2 c.2.2.1
  let p₂ := restrictN 2 c.2.2.2.1
  let q₂ := restrictN 2 c.2.2.2.2
  discNZBool fA fB &&
  decide (0 < r (0, 0, 0, A, B)) &&
  fSys (yesSysDom fA fB q₁ q₂) &&
  (fSys (yesSysNC fA fB p₁ q₁) || fSys (yesSysNC fA fB p₂ q₂)) &&
  !fSys (yesSysMap l fA fB p₁ q₁ p₂ q₂)

lemma computable_checkYes {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : Computable r) (hfSys : Computable fSys) :
    Computable₂ (checkYes r fSys) := by
  let α := T × YesCert
  have hl : Computable (fun s : α => s.1) := Computable.fst
  have hA : Computable (fun s : α => s.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hB : Computable (fun s : α => s.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hfA : Computable (fun s : α => fromRatF s.2.1.1) := computable_fromRatF.comp hA
  have hfB : Computable (fun s : α => fromRatF s.2.1.2) := computable_fromRatF.comp hB
  have hfAB : Computable (fun s : α => (fromRatF s.2.1.1, fromRatF s.2.1.2)) := hfA.pair hfB
  have hp₁ : Computable (fun s : α => restrictN 2 s.2.2.1) :=
    prim_restrictN.to_comp.comp (Computable.const 2)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hq₁ : Computable (fun s : α => restrictN 2 s.2.2.2.1) :=
    prim_restrictN.to_comp.comp (Computable.const 2)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hp₂ : Computable (fun s : α => restrictN 2 s.2.2.2.2.1) :=
    prim_restrictN.to_comp.comp (Computable.const 2)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hq₂ : Computable (fun s : α => restrictN 2 s.2.2.2.2.2) :=
    prim_restrictN.to_comp.comp (Computable.const 2)
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hdisc := prim_discNZBool.to_comp.comp hfA hfB
  have hrank : Computable (fun s : α => decide (0 < r (0, 0, 0, s.2.1.1, s.2.1.2))) :=
    Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (hr.comp ((Computable.const 0).pair ((Computable.const 0).pair
        ((Computable.const 0).pair (hA.pair hB)))))
  have hdom := hfSys.comp (prim_yesSysDom.to_comp.comp (hfAB.pair (hq₁.pair hq₂)))
  have hnc1 := hfSys.comp (prim_yesSysNC.to_comp.comp (hfAB.pair (hp₁.pair hq₁)))
  have hnc2 := hfSys.comp (prim_yesSysNC.to_comp.comp (hfAB.pair (hp₂.pair hq₂)))
  have hmap := computable_bool_not
    (hfSys.comp (prim_yesSysMap.to_comp.comp ((hl.pair hfAB).pair (hp₁.pair (hq₁.pair (hp₂.pair hq₂))))))
  exact (computable_bool_and
    (computable_bool_and
      (computable_bool_and (computable_bool_and hdisc hrank) hdom)
      (computable_bool_or hnc1 hnc2))
    hmap).to₂

lemma checkYes_sound {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {l : T} {c : YesCert} (hc : checkYes r fSys l c = true) :
    (Z l).Infinite := by
  rcases c with ⟨⟨A, B⟩, ⟨p₁C, q₁C, p₂C, q₂C⟩⟩
  unfold checkYes yesSysDom yesSysNC yesSysMap at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨⟨⟨hdiscB, hrposB⟩, hdomB⟩, hncB⟩, hmapB⟩
  have hA := fromRatF_den_ne_zero A
  have hB := fromRatF_den_ne_zero B
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have h := (discNZBool_iff hA hB).mp hdiscB
    rwa [value_fromRatF, value_fromRatF] at h
  have hEll : (shortE A B).IsElliptic := (isElliptic_shortE_iff A B).mpr hdisc
  have hrpos : 0 < Module.finrank ℤ (shortE A B).toAffine.Point := by
    have h1 : 0 < r (0, 0, 0, A, B) := of_decide_eq_true hrposB
    have h2 : r (0, 0, 0, A, B) = Module.finrank ℤ (shortE A B).toAffine.Point :=
      @hr (0, 0, 0, A, B) hEll
    omega
  have hInfE : Infinite (shortE A B).toAffine.Point := infinite_of_finrank_pos (shortE A B) hrpos
  set Eaff : Set (ℚ × ℚ) := {u : ℚ × ℚ | u.2 ^ 2 = u.1 ^ 3 + A * u.1 + B}
  have hInfAff : Eaff.Infinite := by
    intro hfin
    have hfinPt : Finite (shortE A B).toAffine.Point := by
      have hinj : Function.Injective (toOpt (A := A) (B := B)) := toOpt_injective
      have hsub : Set.range (toOpt (A := A) (B := B)) ⊆ insert none (Option.some '' Eaff) := by
        rintro p ⟨P, rfl⟩
        cases P with
        | zero => exact Set.mem_insert none _
        | some x y hns =>
          exact Set.mem_insert_of_mem none ⟨(x, y), (shortE_nonsingular_iff A B x y).mp hns, rfl⟩
      have hfinR : (Set.range (toOpt (A := A) (B := B))).Finite :=
        ((hfin.image Option.some).insert none).subset hsub
      have : Finite (Set.range (toOpt (A := A) (B := B))) := hfinR.to_subtype
      exact Finite.of_injective_finite_range hinj
    exact not_finite (shortE A B).toAffine.Point
  set p₁ := toPlane2 p₁C
  set q₁ := toPlane2 q₁C
  set p₂ := toPlane2 p₂C
  set q₂ := toPlane2 q₂C
  obtain ⟨xDom, hxDom⟩ := (hfSys _).mp hdomB
  have hDomE : (xDom 1) ^ 2 = (xDom 0) ^ 3 + algebraMap ℚ K A * xDom 0 + algebraMap ℚ K B := by
    have h := hxDom _ List.mem_cons_self
    rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at h
    exact h
  have hDomQ : MvPolynomial.aeval ![xDom 0, xDom 1] q₁ * MvPolynomial.aeval ![xDom 0, xDom 1] q₂ ≠ 0 := by
    have h := hxDom _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
      MvPolynomial.aeval_X, aeval_restrictN_two, sub_eq_zero] at h
    intro hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  have hWeval : ∀ u v : K, v ^ 2 = u ^ 3 + algebraMap ℚ K A * u + algebraMap ℚ K B →
      MvPolynomial.aeval ![u, v] (weierPoly A B) = 0 := fun u v huv => by
    simp only [weierPoly, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination huv
  have hnd_q₁ : ¬ weierPoly A B ∣ q₁ := by
    rintro ⟨r, hr⟩
    have hc := congrArg (MvPolynomial.aeval ![xDom 0, xDom 1]) hr
    rw [map_mul, hWeval _ _ hDomE, zero_mul] at hc
    exact left_ne_zero_of_mul hDomQ hc
  have hnd_q₂ : ¬ weierPoly A B ∣ q₂ := by
    rintro ⟨r, hr⟩
    have hc := congrArg (MvPolynomial.aeval ![xDom 0, xDom 1]) hr
    rw [map_mul, hWeval _ _ hDomE, zero_mul] at hc
    exact right_ne_zero_of_mul hDomQ hc
  set S : Set (ℚ × ℚ) := {u ∈ Eaff | MvPolynomial.eval ![u.1, u.2] q₁ ≠ 0 ∧ MvPolynomial.eval ![u.1, u.2] q₂ ≠ 0}
  have hInfS : S.Infinite := by
    have hfin1 := finite_roots_on_E_of_not_dvd hnd_q₁
    have hfin2 := finite_roots_on_E_of_not_dvd hnd_q₂
    have hdiff : Eaff \ ({u : ℚ × ℚ | u.2 ^ 2 = u.1 ^ 3 + A * u.1 + B ∧ MvPolynomial.eval ![u.1, u.2] q₁ = 0} ∪
        {u : ℚ × ℚ | u.2 ^ 2 = u.1 ^ 3 + A * u.1 + B ∧ MvPolynomial.eval ![u.1, u.2] q₂ = 0}) ⊆ S := by
      rintro u ⟨huE, hnot⟩
      refine ⟨huE, fun h1 => hnot (Or.inl ⟨huE, h1⟩), fun h2 => hnot (Or.inr ⟨huE, h2⟩)⟩
    exact (hInfAff.sdiff (hfin1.union hfin2)).mono hdiff
  let ψ : ℚ × ℚ → ℚ × ℚ := fun u =>
    (MvPolynomial.eval ![u.1, u.2] p₁ / MvPolynomial.eval ![u.1, u.2] q₁,
     MvPolynomial.eval ![u.1, u.2] p₂ / MvPolynomial.eval ![u.1, u.2] q₂)
  have hmaps : ∀ u ∈ S, ψ u ∈ Z l := by
    rintro ⟨u, v⟩ ⟨huv, hq1u, hq2u⟩
    change MvPolynomial.aeval ![(ψ (u, v)).1, (ψ (u, v)).2] (poly l) = 0
    apply (algebraMap ℚ K).injective
    rw [map_zero]
    let xK : ℕ → K := fun i => if i = 0 then algebraMap ℚ K u else if i = 1 then algebraMap ℚ K v else 0
    have hK_eq : (xK 1) ^ 2 = (xK 0) ^ 3 + algebraMap ℚ K A * xK 0 + algebraMap ℚ K B := by
      simp only [xK, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      have := congrArg (algebraMap ℚ K) huv
      simpa only [map_pow, map_add, map_mul] using this
    have hK_eval : ∀ g : MvPolynomial (Fin 2) ℚ,
        MvPolynomial.aeval ![xK 0, xK 1] g = algebraMap ℚ K (MvPolynomial.eval ![u, v] g) := fun g => by
      simp only [xK, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      exact aeval_map_rat_K u v g
    have hq1K : MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₁C)) ≠ 0 := by
      rw [aeval_restrictN_two, hK_eval]
      exact (map_ne_zero (algebraMap ℚ K)).mpr hq1u
    have hq2K : MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₂C)) ≠ 0 := by
      rw [aeval_restrictN_two, hK_eval]
      exact (map_ne_zero (algebraMap ℚ K)).mpr hq2u
    have hcl0 : MvPolynomial.aeval xK (SystemOps.P (clearedEval l (restrictN 2 p₁C)
        (restrictN 2 q₁C) (restrictN 2 p₂C) (restrictN 2 q₂C))) = 0 := by
      by_contra hclne
      set prodV := MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₁C)) *
        MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₂C)) *
        MvPolynomial.aeval xK (SystemOps.P (clearedEval l (restrictN 2 p₁C)
          (restrictN 2 q₁C) (restrictN 2 p₂C) (restrictN 2 q₂C)))
      have hprod_ne : prodV ≠ 0 := mul_ne_zero (mul_ne_zero hq1K hq2K) hclne
      let yK : ℕ → K := fun i => if i = 2 then prodV⁻¹ else xK i
      have hy0 : yK 0 = xK 0 := rfl
      have hy1 : yK 1 = xK 1 := rfl
      have hy_cl : MvPolynomial.aeval yK (SystemOps.P (clearedEval l (restrictN 2 p₁C)
          (restrictN 2 q₁C) (restrictN 2 p₂C) (restrictN 2 q₂C))) =
          MvPolynomial.aeval xK (SystemOps.P (clearedEval l (restrictN 2 p₁C)
            (restrictN 2 q₁C) (restrictN 2 p₂C) (restrictN 2 q₂C))) := by
        rw [aeval_clearedEval _ _ _ _ _ _ (by rw [aeval_restrictN_two, hy0, hy1, ← aeval_restrictN_two]; exact hq1K)
          (by rw [aeval_restrictN_two, hy0, hy1, ← aeval_restrictN_two]; exact hq2K),
          aeval_clearedEval _ _ _ _ _ _ hq1K hq2K]
        simp only [aeval_restrictN_two, hy0, hy1]
      have htrue : fSys [weierAffPoly (fromRatF A) (fromRatF B) 0 1,
          subP (mulP (varP 2) (mulP (mulP (restrictN 2 q₁C) (restrictN 2 q₂C))
            (clearedEval l (restrictN 2 p₁C) (restrictN 2 q₁C) (restrictN 2 p₂C) (restrictN 2 q₂C))))
            SystemOps.one] = true := by
        refine (hfSys _).mpr ⟨yK, fun e he => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, hy0, hy1, sub_eq_zero]
          exact hK_eq
        · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
            MvPolynomial.aeval_X, sub_eq_zero]
          have hyq1 : MvPolynomial.aeval yK (SystemOps.P (restrictN 2 q₁C)) =
              MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₁C)) := by
            rw [aeval_restrictN_two, hy0, hy1, ← aeval_restrictN_two]
          have hyq2 : MvPolynomial.aeval yK (SystemOps.P (restrictN 2 q₂C)) =
              MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₂C)) := by
            rw [aeval_restrictN_two, hy0, hy1, ← aeval_restrictN_two]
          rw [hyq1, hyq2, hy_cl]
          have hy2 : yK 2 = prodV⁻¹ := by simp [yK]
          rw [hy2]
          exact inv_mul_cancel₀ hprod_ne
      rw [htrue] at hmapB
      cases hmapB
    rw [aeval_clearedEval _ _ _ _ _ _ hq1K hq2K] at hcl0
    have hpoly0 : MvPolynomial.aeval
        ![MvPolynomial.aeval xK (SystemOps.P (restrictN 2 p₁C)) / MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₁C)),
          MvPolynomial.aeval xK (SystemOps.P (restrictN 2 p₂C)) / MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₂C))]
        (q l) = 0 :=
      (mul_eq_zero.mp hcl0).resolve_left (mul_ne_zero (pow_ne_zero _ hq1K) (pow_ne_zero _ hq2K))
    have heq_vec : ![MvPolynomial.aeval xK (SystemOps.P (restrictN 2 p₁C)) / MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₁C)),
        MvPolynomial.aeval xK (SystemOps.P (restrictN 2 p₂C)) / MvPolynomial.aeval xK (SystemOps.P (restrictN 2 q₂C))] =
        ![algebraMap ℚ K (ψ (u, v)).1, algebraMap ℚ K (ψ (u, v)).2] := by
      funext i
      fin_cases i
      · simp only [aeval_restrictN_two, hK_eval, ψ, p₁, q₁, Fin.zero_eta, Matrix.cons_val_zero, map_div₀]
      · simp only [aeval_restrictN_two, hK_eval, ψ, p₂, q₂, Fin.mk_one, Matrix.cons_val_one, map_div₀]
    rw [heq_vec, aeval_map_rat_K] at hpoly0
    have hql_eq : MvPolynomial.eval ![(ψ (u, v)).1, (ψ (u, v)).2] (q l) =
        MvPolynomial.aeval ![(ψ (u, v)).1, (ψ (u, v)).2] (poly l) := by
      rw [q, MvPolynomial.eval_map]
      rfl
    rwa [hql_eq] at hpoly0
  have hfib : ∀ w : ℚ × ℚ, (S ∩ ψ ⁻¹' {w}).Finite := by
    rintro ⟨x₀, y₀⟩
    rcases hncB with hnc1 | hnc2
    · obtain ⟨xNC, hxNC⟩ := (hfSys _).mp hnc1
      have hE1 : (xNC 1) ^ 2 = (xNC 0) ^ 3 + algebraMap ℚ K A * xNC 0 + algebraMap ℚ K B := by
        have h := hxNC _ List.mem_cons_self
        rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at h
        exact h
      have hE2 : (xNC 3) ^ 2 = (xNC 2) ^ 3 + algebraMap ℚ K A * xNC 2 + algebraMap ℚ K B := by
        have h := hxNC _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at h
        exact h
      have hdiff_ne : MvPolynomial.aeval ![xNC 0, xNC 1] p₁ * MvPolynomial.aeval ![xNC 2, xNC 3] q₁ -
          MvPolynomial.aeval ![xNC 2, xNC 3] p₁ * MvPolynomial.aeval ![xNC 0, xNC 1] q₁ ≠ 0 := by
        have h := hxNC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, aeval_restrictN_two, aeval_shiftN_two, sub_eq_zero] at h
        have hsp : toPlane2 (restrictN 2 p₁C) = p₁ := toPlane2_of_embed2 (P_restrictN_two p₁C)
        have hsq : toPlane2 (restrictN 2 q₁C) = q₁ := toPlane2_of_embed2 (P_restrictN_two q₁C)
        rw [hsp, hsq] at h
        intro hz
        rw [hz, mul_zero, mul_zero] at h
        exact zero_ne_one h
      have hnd : ¬ weierPoly A B ∣ p₁ - MvPolynomial.C x₀ * q₁ := by
        rintro ⟨r, hr⟩
        have h1 := congrArg (MvPolynomial.aeval ![xNC 0, xNC 1]) hr
        have h2 := congrArg (MvPolynomial.aeval ![xNC 2, xNC 3]) hr
        simp only [map_sub, map_mul, MvPolynomial.aeval_C, hWeval _ _ hE1, hWeval _ _ hE2,
          zero_mul, sub_eq_zero] at h1 h2
        apply hdiff_ne
        rw [h1, h2]
        ring
      refine (finite_roots_on_E_of_not_dvd hnd).subset ?_
      rintro u ⟨⟨huE, hq1u, _⟩, hψ⟩
      have hx : MvPolynomial.eval ![u.1, u.2] p₁ / MvPolynomial.eval ![u.1, u.2] q₁ = x₀ :=
        congrArg Prod.fst hψ
      refine ⟨huE, ?_⟩
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C, sub_eq_zero]
      exact (div_eq_iff hq1u).mp hx
    · obtain ⟨xNC, hxNC⟩ := (hfSys _).mp hnc2
      have hE1 : (xNC 1) ^ 2 = (xNC 0) ^ 3 + algebraMap ℚ K A * xNC 0 + algebraMap ℚ K B := by
        have h := hxNC _ List.mem_cons_self
        rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at h
        exact h
      have hE2 : (xNC 3) ^ 2 = (xNC 2) ^ 3 + algebraMap ℚ K A * xNC 2 + algebraMap ℚ K B := by
        have h := hxNC _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at h
        exact h
      have hdiff_ne : MvPolynomial.aeval ![xNC 0, xNC 1] p₂ * MvPolynomial.aeval ![xNC 2, xNC 3] q₂ -
          MvPolynomial.aeval ![xNC 2, xNC 3] p₂ * MvPolynomial.aeval ![xNC 0, xNC 1] q₂ ≠ 0 := by
        have h := hxNC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, aeval_restrictN_two, aeval_shiftN_two, sub_eq_zero] at h
        have hsp : toPlane2 (restrictN 2 p₂C) = p₂ := toPlane2_of_embed2 (P_restrictN_two p₂C)
        have hsq : toPlane2 (restrictN 2 q₂C) = q₂ := toPlane2_of_embed2 (P_restrictN_two q₂C)
        rw [hsp, hsq] at h
        intro hz
        rw [hz, mul_zero, mul_zero] at h
        exact zero_ne_one h
      have hnd : ¬ weierPoly A B ∣ p₂ - MvPolynomial.C y₀ * q₂ := by
        rintro ⟨r, hr⟩
        have h1 := congrArg (MvPolynomial.aeval ![xNC 0, xNC 1]) hr
        have h2 := congrArg (MvPolynomial.aeval ![xNC 2, xNC 3]) hr
        simp only [map_sub, map_mul, MvPolynomial.aeval_C, hWeval _ _ hE1, hWeval _ _ hE2,
          zero_mul, sub_eq_zero] at h1 h2
        apply hdiff_ne
        rw [h1, h2]
        ring
      refine (finite_roots_on_E_of_not_dvd hnd).subset ?_
      rintro u ⟨⟨huE, _, hq2u⟩, hψ⟩
      have hy : MvPolynomial.eval ![u.1, u.2] p₂ / MvPolynomial.eval ![u.1, u.2] q₂ = y₀ :=
        congrArg Prod.snd hψ
      refine ⟨huE, ?_⟩
      simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C, sub_eq_zero]
      exact (div_eq_iff hq2u).mp hy
  intro hfinZ
  have hfinIm : (ψ '' S).Finite := hfinZ.subset (by rintro _ ⟨u, hu, rfl⟩; exact hmaps u hu)
  have hSsub : S ⊆ ⋃ w ∈ ψ '' S, S ∩ ψ ⁻¹' {w} := fun u hu =>
    Set.mem_iUnion₂.mpr ⟨ψ u, ⟨u, hu, rfl⟩, hu, rfl⟩
  exact hInfS ((hfinIm.biUnion fun w _ => hfib w).subset hSsub)

lemma checkYes_complete {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {l : T} (hw : YesSpec l) :
    ∃ c : YesCert, checkYes r fSys l c = true := by
  obtain ⟨w⟩ := hw
  obtain ⟨p₁C, hp₁C⟩ := SystemOps.surj (embed2 w.p₁)
  obtain ⟨q₁C, hq₁C⟩ := SystemOps.surj (embed2 w.q₁)
  obtain ⟨p₂C, hp₂C⟩ := SystemOps.surj (embed2 w.p₂)
  obtain ⟨q₂C, hq₂C⟩ := SystemOps.surj (embed2 w.q₂)
  have ht_p₁ : toPlane2 p₁C = w.p₁ := toPlane2_of_embed2 hp₁C
  have ht_q₁ : toPlane2 q₁C = w.q₁ := toPlane2_of_embed2 hq₁C
  have ht_p₂ : toPlane2 p₂C = w.p₂ := toPlane2_of_embed2 hp₂C
  have ht_q₂ : toPlane2 q₂C = w.q₂ := toPlane2_of_embed2 hq₂C
  have ht_rp₁ : toPlane2 (restrictN 2 p₁C) = w.p₁ :=
    (toPlane2_of_embed2 (P_restrictN_two p₁C)).trans ht_p₁
  have ht_rq₁ : toPlane2 (restrictN 2 q₁C) = w.q₁ :=
    (toPlane2_of_embed2 (P_restrictN_two q₁C)).trans ht_q₁
  have ht_rp₂ : toPlane2 (restrictN 2 p₂C) = w.p₂ :=
    (toPlane2_of_embed2 (P_restrictN_two p₂C)).trans ht_p₂
  have ht_rq₂ : toPlane2 (restrictN 2 q₂C) = w.q₂ :=
    (toPlane2_of_embed2 (P_restrictN_two q₂C)).trans ht_q₂
  refine ⟨((w.A, w.B), (p₁C, q₁C, p₂C, q₂C)), ?_⟩
  have hA := fromRatF_den_ne_zero w.A
  have hB := fromRatF_den_ne_zero w.B
  have hEll : (shortE w.A w.B).IsElliptic := w.isElliptic
  have hdisc : 4 * w.A ^ 3 + 27 * w.B ^ 2 ≠ 0 := (isElliptic_shortE_iff w.A w.B).mp w.isElliptic
  unfold checkYes yesSysDom yesSysNC yesSysMap
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  have hnd_q₁K : ¬ MvPolynomial.map (algebraMap ℚ K) (weierPoly w.A w.B) ∣
      MvPolynomial.map (algebraMap ℚ K) w.q₁ := fun h => w.ndvd_q₁ (dvd_of_map_dvd h)
  have hnd_q₂K : ¬ MvPolynomial.map (algebraMap ℚ K) (weierPoly w.A w.B) ∣
      MvPolynomial.map (algebraMap ℚ K) w.q₂ := fun h => w.ndvd_q₂ (dvd_of_map_dvd h)
  have eval_map_K : ∀ (u v : K) (g : MvPolynomial (Fin 2) ℚ),
      MvPolynomial.aeval ![u, v] (MvPolynomial.map (algebraMap ℚ K) g) =
        MvPolynomial.aeval ![u, v] g := fun u v g => by
    rw [MvPolynomial.aeval_map_algebraMap]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [discNZBool_iff hA hB, value_fromRatF, value_fromRatF]
    exact hdisc
  · rw [decide_eq_true_eq, @hr (0, 0, 0, w.A, w.B) hEll]
    exact w.rankPos
  · refine (hfSys _).mpr ?_
    obtain ⟨u, v, huv, hq1, hq2⟩ := exists_point_on_E_ne_zero w.A w.B hnd_q₁K hnd_q₂K
    rw [eval_map_K] at hq1 hq2
    let x : ℕ → K := fun i =>
      if i = 0 then u else if i = 1 then v
      else if i = 2 then (MvPolynomial.aeval ![u, v] w.q₁ * MvPolynomial.aeval ![u, v] w.q₂)⁻¹
      else 0
    refine ⟨x, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero]
      simpa [x] using huv
    · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, aeval_restrictN_two, ht_q₁, ht_q₂, sub_eq_zero, x, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      exact inv_mul_cancel₀ (mul_ne_zero hq1 hq2)
  · rcases w.nonconst with hnc1 | hnc2
    · left
      refine (hfSys _).mpr ?_
      obtain ⟨u₁, v₁, huv₁, hq1_1, _⟩ := exists_point_on_E_ne_zero w.A w.B hnd_q₁K hnd_q₁K
      rw [eval_map_K] at hq1_1
      set lam : K := MvPolynomial.aeval ![u₁, v₁] w.p₁ / MvPolynomial.aeval ![u₁, v₁] w.q₁
      have hnd_lam : ¬ MvPolynomial.map (algebraMap ℚ K) (weierPoly w.A w.B) ∣
          MvPolynomial.map (algebraMap ℚ K) w.p₁ - MvPolynomial.C lam * MvPolynomial.map (algebraMap ℚ K) w.q₁ :=
        not_dvd_sub_C_K w.ndvd_q₁ hnc1 lam
      obtain ⟨u₂, v₂, huv₂, hq1_2, hdiff⟩ := exists_point_on_E_ne_zero w.A w.B hnd_q₁K hnd_lam
      rw [eval_map_K] at hq1_2
      simp only [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        eval_map_K] at hdiff
      have hcross : MvPolynomial.aeval ![u₁, v₁] w.p₁ * MvPolynomial.aeval ![u₂, v₂] w.q₁ -
          MvPolynomial.aeval ![u₂, v₂] w.p₁ * MvPolynomial.aeval ![u₁, v₁] w.q₁ ≠ 0 := by
        intro hz
        apply hdiff
        dsimp only [lam]
        field_simp
        linear_combination -hz
      let prodV := MvPolynomial.aeval ![u₁, v₁] w.q₁ * MvPolynomial.aeval ![u₂, v₂] w.q₁ *
        (MvPolynomial.aeval ![u₁, v₁] w.p₁ * MvPolynomial.aeval ![u₂, v₂] w.q₁ -
          MvPolynomial.aeval ![u₂, v₂] w.p₁ * MvPolynomial.aeval ![u₁, v₁] w.q₁)
      have hprod : prodV ≠ 0 := mul_ne_zero (mul_ne_zero hq1_1 hq1_2) hcross
      let x : ℕ → K := fun i =>
        if i = 0 then u₁ else if i = 1 then v₁
        else if i = 2 then u₂ else if i = 3 then v₂
        else if i = 4 then prodV⁻¹ else 0
      refine ⟨x, fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero]
        simpa [x] using huv₁
      · rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero]
        simpa [x] using huv₂
      · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, aeval_restrictN_two, aeval_shiftN_two, ht_p₁, ht_q₁, ht_rp₁,
          ht_rq₁, sub_eq_zero, x, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
          show (4 : ℕ) ≠ 3 by decide]
        exact inv_mul_cancel₀ hprod
    · right
      refine (hfSys _).mpr ?_
      obtain ⟨u₁, v₁, huv₁, hq2_1, _⟩ := exists_point_on_E_ne_zero w.A w.B hnd_q₂K hnd_q₂K
      rw [eval_map_K] at hq2_1
      set lam : K := MvPolynomial.aeval ![u₁, v₁] w.p₂ / MvPolynomial.aeval ![u₁, v₁] w.q₂
      have hnd_lam : ¬ MvPolynomial.map (algebraMap ℚ K) (weierPoly w.A w.B) ∣
          MvPolynomial.map (algebraMap ℚ K) w.p₂ - MvPolynomial.C lam * MvPolynomial.map (algebraMap ℚ K) w.q₂ :=
        not_dvd_sub_C_K w.ndvd_q₂ hnc2 lam
      obtain ⟨u₂, v₂, huv₂, hq2_2, hdiff⟩ := exists_point_on_E_ne_zero w.A w.B hnd_q₂K hnd_lam
      rw [eval_map_K] at hq2_2
      simp only [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
        eval_map_K] at hdiff
      have hcross : MvPolynomial.aeval ![u₁, v₁] w.p₂ * MvPolynomial.aeval ![u₂, v₂] w.q₂ -
          MvPolynomial.aeval ![u₂, v₂] w.p₂ * MvPolynomial.aeval ![u₁, v₁] w.q₂ ≠ 0 := by
        intro hz
        apply hdiff
        dsimp only [lam]
        field_simp
        linear_combination -hz
      let prodV := MvPolynomial.aeval ![u₁, v₁] w.q₂ * MvPolynomial.aeval ![u₂, v₂] w.q₂ *
        (MvPolynomial.aeval ![u₁, v₁] w.p₂ * MvPolynomial.aeval ![u₂, v₂] w.q₂ -
          MvPolynomial.aeval ![u₂, v₂] w.p₂ * MvPolynomial.aeval ![u₁, v₁] w.q₂)
      have hprod : prodV ≠ 0 := mul_ne_zero (mul_ne_zero hq2_1 hq2_2) hcross
      let x : ℕ → K := fun i =>
        if i = 0 then u₁ else if i = 1 then v₁
        else if i = 2 then u₂ else if i = 3 then v₂
        else if i = 4 then prodV⁻¹ else 0
      refine ⟨x, fun e he => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero]
        simpa [x] using huv₁
      · rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero]
        simpa [x] using huv₂
      · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
          MvPolynomial.aeval_X, aeval_restrictN_two, aeval_shiftN_two, ht_p₂, ht_q₂, ht_rp₂,
          ht_rq₂, sub_eq_zero, x, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
          show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
          show (4 : ℕ) ≠ 3 by decide]
        exact inv_mul_cancel₀ hprod
  · rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨x, hx⟩ := (hfSys _).mp htrue
    have huv : (x 1) ^ 2 = (x 0) ^ 3 + algebraMap ℚ K w.A * x 0 + algebraMap ℚ K w.B := by
      have h := hx _ List.mem_cons_self
      rw [aeval_weierAffPoly hA hB, value_fromRatF, value_fromRatF, sub_eq_zero] at h
      exact h
    have h1 := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
      MvPolynomial.aeval_X, sub_eq_zero] at h1
    have hq1 : MvPolynomial.aeval x (SystemOps.P (restrictN 2 q₁C)) ≠ 0 := by
      intro hz
      rw [hz, zero_mul, zero_mul, mul_zero] at h1
      exact zero_ne_one h1
    have hq2 : MvPolynomial.aeval x (SystemOps.P (restrictN 2 q₂C)) ≠ 0 := by
      intro hz
      rw [hz, mul_zero, zero_mul, mul_zero] at h1
      exact zero_ne_one h1
    rw [aeval_clearedEval _ _ _ _ _ _ hq1 hq2] at h1
    rw [aeval_restrictN_two, ht_q₁] at hq1
    rw [aeval_restrictN_two, ht_q₂] at hq2
    have hm0 := w.maps_into (x 0) (x 1) huv hq1 hq2
    simp only [aeval_restrictN_two, ht_p₁, ht_q₁, ht_p₂, ht_q₂] at h1
    rw [aeval_q_eq_poly, hm0, mul_zero, mul_zero, mul_zero] at h1
    exact zero_ne_one h1

structure NoAWitness (l : T) : Type where
  A : ℚ
  B : ℚ
  r₁ : T
  d₁ : T
  r₂ : T
  d₂ : T
  isElliptic : (shortE A B).IsElliptic
  rankZero : Module.finrank ℤ (shortE A B).toAffine.Point = 0
  ndvd_d₁ : ¬ (q l ∣ q d₁)
  ndvd_d₂ : ¬ (q l ∣ q d₂)
  nonconst : ∀ x₀ : ℚ, ¬ (q l ∣ q r₁ - MvPolynomial.C x₀ * q d₁)
  weierstrass_dvd : q l ∣ (q r₂) ^ 2 * (q d₁) ^ 3 -
    ((q r₁) ^ 3 + MvPolynomial.C A * (q r₁) * (q d₁) ^ 2 + MvPolynomial.C B * (q d₁) ^ 3) * (q d₂) ^ 2

def NoASpec (l : T) : Prop := Nonempty (NoAWitness l)

abbrev NoACert := (ℚ × ℚ) × (T × T × T × T)

def weierClearPoly (fA fB : Fraction) (r₁ d₁ r₂ d₂ : Poly) : Poly :=
  subP (mulP (powP r₂ 2) (powP d₁ 3))
    (mulP (addP (addP (powP r₁ 3) (mulP (constFrac fA) (mulP r₁ (powP d₁ 2))))
      (mulP (constFrac fB) (powP d₁ 3))) (powP d₂ 2))

lemma prim_weierClearPoly :
    Primrec (fun s : (Fraction × Fraction) × (Poly × Poly × Poly × Poly) =>
      weierClearPoly s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) := by
  let α := (Fraction × Fraction) × (Poly × Poly × Poly × Poly)
  have hfA : Primrec (fun s : α => constFrac s.1.1) :=
    prim_constFrac.comp (Primrec.fst.comp Primrec.fst)
  have hfB : Primrec (fun s : α => constFrac s.1.2) :=
    prim_constFrac.comp (Primrec.snd.comp Primrec.fst)
  have hr₁ : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have hd₁ : Primrec (fun s : α => s.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr₂ : Primrec (fun s : α => s.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hd₂ : Primrec (fun s : α => s.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact prim_subP.comp
    (prim_mulP.comp (prim_powP.comp hr₂ (Primrec.const 2)) (prim_powP.comp hd₁ (Primrec.const 3)))
    (prim_mulP.comp
      (prim_addP.comp
        (prim_addP.comp (prim_powP.comp hr₁ (Primrec.const 3))
          (prim_mulP.comp hfA (prim_mulP.comp hr₁ (prim_powP.comp hd₁ (Primrec.const 2)))))
        (prim_mulP.comp hfB (prim_powP.comp hd₁ (Primrec.const 3))))
      (prim_powP.comp hd₂ (Primrec.const 2)))

def noASysDom (pl d₁ d₂ : Poly) : List Poly :=
  [pl, subP (mulP (varP 2) (mulP d₁ d₂)) SystemOps.one]

def noASysNC (pl r₁ d₁ : Poly) : List Poly :=
  let pl' := shiftN 2 2 pl
  let r₁' := shiftN 2 2 r₁
  let d₁' := shiftN 2 2 d₁
  [pl, pl',
    subP (mulP (varP 4) (mulP (mulP d₁ d₁') (subP (mulP r₁ d₁') (mulP r₁' d₁)))) SystemOps.one]

def noASysW (fA fB : Fraction) (pl r₁ d₁ r₂ d₂ : Poly) : List Poly :=
  [pl, subP (mulP (varP 2) (mulP (mulP d₁ d₂) (weierClearPoly fA fB r₁ d₁ r₂ d₂))) SystemOps.one]

lemma prim_noASysDom :
    Primrec (fun s : Poly × (Poly × Poly) => noASysDom s.1 s.2.1 s.2.2) :=
  Primrec.list_cons.comp Primrec.fst
    (Primrec.list_cons.comp
      (prim_subP.comp (prim_mulP.comp (Primrec.const (varP 2))
        (prim_mulP.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
        (Primrec.const SystemOps.one))
      (Primrec.const []))

lemma prim_noASysNC :
    Primrec (fun s : Poly × (Poly × Poly) => noASysNC s.1 s.2.1 s.2.2) := by
  let α := Poly × (Poly × Poly)
  have hpl : Primrec (fun s : α => s.1) := Primrec.fst
  have hr₁ : Primrec (fun s : α => s.2.1) := Primrec.fst.comp Primrec.snd
  have hd₁ : Primrec (fun s : α => s.2.2) := Primrec.snd.comp Primrec.snd
  have hpl' : Primrec (fun s : α => shiftN 2 2 s.1) :=
    prim_shiftN.comp ((Primrec.const (2, 2)).pair hpl)
  have hr₁' : Primrec (fun s : α => shiftN 2 2 s.2.1) :=
    prim_shiftN.comp ((Primrec.const (2, 2)).pair hr₁)
  have hd₁' : Primrec (fun s : α => shiftN 2 2 s.2.2) :=
    prim_shiftN.comp ((Primrec.const (2, 2)).pair hd₁)
  exact Primrec.list_cons.comp hpl (Primrec.list_cons.comp hpl'
    (Primrec.list_cons.comp
      (prim_subP.comp (prim_mulP.comp (Primrec.const (varP 4))
        (prim_mulP.comp (prim_mulP.comp hd₁ hd₁')
          (prim_subP.comp (prim_mulP.comp hr₁ hd₁') (prim_mulP.comp hr₁' hd₁))))
        (Primrec.const SystemOps.one))
      (Primrec.const [])))

lemma prim_noASysW :
    Primrec (fun s : ((Fraction × Fraction) × Poly) × (Poly × Poly × Poly × Poly) =>
      noASysW s.1.1.1 s.1.1.2 s.1.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) := by
  let α := ((Fraction × Fraction) × Poly) × (Poly × Poly × Poly × Poly)
  have hpl : Primrec (fun s : α => s.1.2) := Primrec.snd.comp Primrec.fst
  have hd₁ : Primrec (fun s : α => s.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd₂ : Primrec (fun s : α => s.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hdd : Primrec (fun s : α => mulP s.2.2.1 s.2.2.2.2) :=
    (prim_mulP.comp hd₁ hd₂).of_eq fun _ => rfl
  have hwc : Primrec (fun s : α =>
      weierClearPoly s.1.1.1 s.1.1.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) :=
    (prim_weierClearPoly.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).of_eq fun _ => rfl
  have hprod : Primrec (fun s : α =>
      mulP (mulP s.2.2.1 s.2.2.2.2)
        (weierClearPoly s.1.1.1 s.1.1.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)) :=
    (prim_mulP.comp hdd hwc).of_eq fun _ => rfl
  have h2 : Primrec (fun s : α =>
      subP (mulP (varP 2)
        (mulP (mulP s.2.2.1 s.2.2.2.2)
          (weierClearPoly s.1.1.1 s.1.1.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)))
        SystemOps.one) :=
    (prim_subP.comp (prim_mulP.comp (Primrec.const (varP 2)) hprod) (Primrec.const SystemOps.one)).of_eq
      fun _ => rfl
  have hl1 : Primrec (fun s : α =>
      [subP (mulP (varP 2)
        (mulP (mulP s.2.2.1 s.2.2.2.2)
          (weierClearPoly s.1.1.1 s.1.1.2 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)))
        SystemOps.one]) :=
    (Primrec.list_cons.comp h2 (Primrec.const [])).of_eq fun _ => rfl
  refine (Primrec.list_cons.comp hpl hl1).of_eq fun s => ?_
  dsimp only [noASysW]

def checkNoA (r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ) (fSys : List Poly → Bool)
    (l : T) (c : NoACert) : Bool :=
  let A := c.1.1
  let B := c.1.2
  let fA := fromRatF A
  let fB := fromRatF B
  let pl := tToSys l
  let r₁ := tToSys c.2.1
  let d₁ := tToSys c.2.2.1
  let r₂ := tToSys c.2.2.2.1
  let d₂ := tToSys c.2.2.2.2
  discNZBool fA fB &&
  decide (r (0, 0, 0, A, B) = 0) &&
  fSys (noASysDom pl d₁ d₂) &&
  fSys (noASysNC pl r₁ d₁) &&
  !fSys (noASysW fA fB pl r₁ d₁ r₂ d₂)

lemma computable_checkNoA {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : Computable r) (hfSys : Computable fSys) :
    Computable₂ (checkNoA r fSys) := by
  let α := T × NoACert
  have hl : Computable (fun s : α => tToSys s.1) := prim_tToSys.to_comp.comp Computable.fst
  have hA : Computable (fun s : α => s.2.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hB : Computable (fun s : α => s.2.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.snd)
  have hfA : Computable (fun s : α => fromRatF s.2.1.1) := computable_fromRatF.comp hA
  have hfB : Computable (fun s : α => fromRatF s.2.1.2) := computable_fromRatF.comp hB
  have hfAB : Computable (fun s : α => (fromRatF s.2.1.1, fromRatF s.2.1.2)) := hfA.pair hfB
  have hr₁ : Computable (fun s : α => tToSys s.2.2.1) :=
    prim_tToSys.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  have hd₁ : Computable (fun s : α => tToSys s.2.2.2.1) :=
    prim_tToSys.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hr₂ : Computable (fun s : α => tToSys s.2.2.2.2.1) :=
    prim_tToSys.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hd₂ : Computable (fun s : α => tToSys s.2.2.2.2.2) :=
    prim_tToSys.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
  have hdisc := prim_discNZBool.to_comp.comp hfA hfB
  have hrank : Computable (fun s : α => decide (r (0, 0, 0, s.2.1.1, s.2.1.2) = 0)) :=
    Primrec.eq.decide.to_comp.comp
      (hr.comp ((Computable.const 0).pair ((Computable.const 0).pair
        ((Computable.const 0).pair (hA.pair hB)))))
      (Computable.const 0)
  have hdom := hfSys.comp (prim_noASysDom.to_comp.comp (hl.pair (hd₁.pair hd₂)))
  have hnc := hfSys.comp (prim_noASysNC.to_comp.comp (hl.pair (hr₁.pair hd₁)))
  have hw := computable_bool_not
    (hfSys.comp (prim_noASysW.to_comp.comp ((hfAB.pair hl).pair (hr₁.pair (hd₁.pair (hr₂.pair hd₂))))))
  exact (computable_bool_and
    (computable_bool_and (computable_bool_and (computable_bool_and hdisc hrank) hdom) hnc)
    hw).to₂

lemma aeval_tToSys_q {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F) (l : T) :
    MvPolynomial.aeval x (SystemOps.P (tToSys l)) =
      MvPolynomial.aeval ![x 0, x 1] (q l) := by
  rw [P_tToSys, MvPolynomial.aeval_rename]
  have h1 : (x ∘ fun i : Fin 2 => (i : ℕ)) = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h1]

lemma aeval_shiftN_tToSys {F : Type*} [CommRing F] [Algebra ℚ F] (x : ℕ → F) (k : ℕ) (l : T) :
    MvPolynomial.aeval x (SystemOps.P (shiftN k 2 (tToSys l))) =
      MvPolynomial.aeval ![x k, x (k + 1)] (q l) := by
  rw [aeval_shiftN_two, toPlane2_of_embed2 (P_tToSys l)]

lemma checkNoA_sound {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {l : T} (ha : absq l) {c : NoACert} (hc : checkNoA r fSys l c = true) :
    (Z l).Finite := by
  classical
  rcases c with ⟨⟨A, B⟩, ⟨r₁, d₁, r₂, d₂⟩⟩
  unfold checkNoA noASysDom noASysNC noASysW at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  rcases hc with ⟨⟨⟨⟨hdiscB, hr0B⟩, hdomB⟩, hncB⟩, hwB⟩
  have hA := fromRatF_den_ne_zero A
  have hB := fromRatF_den_ne_zero B
  have hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    have h := (discNZBool_iff hA hB).mp hdiscB
    rwa [value_fromRatF, value_fromRatF] at h
  have hEll : (shortE A B).IsElliptic := (isElliptic_shortE_iff A B).mpr hdisc
  have hr0 : Module.finrank ℤ (shortE A B).toAffine.Point = 0 := by
    have h1 : r (0, 0, 0, A, B) = 0 := of_decide_eq_true hr0B
    have h2 : r (0, 0, 0, A, B) = Module.finrank ℤ (shortE A B).toAffine.Point :=
      @hr (0, 0, 0, A, B) hEll
    omega
  have hFinPt : Finite (shortE A B).toAffine.Point := finite_of_finrank_eq_zero (shortE A B) hr0
  set Eaff : Set (ℚ × ℚ) := {u : ℚ × ℚ | u.2 ^ 2 = u.1 ^ 3 + A * u.1 + B}
  have hFinAff : Eaff.Finite := by
    have hinj : Function.Injective (fun u : Eaff =>
        Point.some u.1.1 u.1.2 ((shortE_nonsingular_iff A B u.1.1 u.1.2).mpr u.2)) := by
      rintro ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq
      have := congrArg (toOpt (A := A) (B := B)) heq
      simp only [toOpt, Option.some.injEq, Prod.mk.injEq] at this
      exact Subtype.ext (Prod.ext this.1 this.2)
    have : Finite Eaff := Finite.of_injective _ hinj
    exact Set.toFinite Eaff
  have hirr : Irreducible (q l) := rational_irred ha
  obtain ⟨xDom, hxDom⟩ := (hfSys _).mp hdomB
  have hDomF : MvPolynomial.aeval ![xDom 0, xDom 1] (q l) = 0 := by
    have h := hxDom _ List.mem_cons_self
    rwa [aeval_tToSys_q] at h
  have hDomD : MvPolynomial.aeval ![xDom 0, xDom 1] (q d₁ * q d₂) ≠ 0 := by
    have h := hxDom _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
      MvPolynomial.aeval_X, aeval_tToSys_q, sub_eq_zero] at h
    intro hz
    rw [map_mul] at hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  have hnd_d : ¬ q l ∣ q d₁ * q d₂ := by
    rintro ⟨s, hs⟩
    have hc := congrArg (MvPolynomial.aeval ![xDom 0, xDom 1]) hs
    rw [map_mul (MvPolynomial.aeval ![xDom 0, xDom 1]) (q l) s, hDomF, zero_mul] at hc
    exact hDomD hc
  obtain ⟨xNC, hxNC⟩ := (hfSys _).mp hncB
  have hNCF1 : MvPolynomial.aeval ![xNC 0, xNC 1] (q l) = 0 := by
    have h := hxNC _ List.mem_cons_self
    rwa [aeval_tToSys_q] at h
  have hNCF2 : MvPolynomial.aeval ![xNC 2, xNC 3] (q l) = 0 := by
    have h := hxNC _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rwa [aeval_shiftN_tToSys] at h
  have hNCdiff : MvPolynomial.aeval ![xNC 0, xNC 1] (q r₁) * MvPolynomial.aeval ![xNC 2, xNC 3] (q d₁) -
      MvPolynomial.aeval ![xNC 2, xNC 3] (q r₁) * MvPolynomial.aeval ![xNC 0, xNC 1] (q d₁) ≠ 0 := by
    have h := hxNC _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
      MvPolynomial.aeval_X, aeval_tToSys_q, aeval_shiftN_tToSys, sub_eq_zero] at h
    intro hz
    rw [show (2 + 1 : ℕ) = 3 from rfl] at h
    rw [hz, mul_zero, mul_zero] at h
    exact zero_ne_one h
  have hnd_fib : ∀ x₀ : ℚ, ¬ q l ∣ q r₁ - MvPolynomial.C x₀ * q d₁ := by
    intro x₀ ⟨s, hs⟩
    have h1 := congrArg (MvPolynomial.aeval ![xNC 0, xNC 1]) hs
    have h2 := congrArg (MvPolynomial.aeval ![xNC 2, xNC 3]) hs
    simp only [map_sub, map_mul, MvPolynomial.aeval_C, hNCF1, hNCF2, zero_mul, sub_eq_zero] at h1 h2
    apply hNCdiff
    rw [h1, h2]
    ring
  have hfinBad : {u : ℚ × ℚ | MvPolynomial.eval ![u.1, u.2] (q l) = 0 ∧
      MvPolynomial.eval ![u.1, u.2] (q d₁ * q d₂) = 0}.Finite :=
    finite_of_irred_not_dvd hirr hnd_d
  have hfinFib : ∀ x₀ : ℚ, {u : ℚ × ℚ | MvPolynomial.eval ![u.1, u.2] (q l) = 0 ∧
      MvPolynomial.eval ![u.1, u.2] (q r₁ - MvPolynomial.C x₀ * q d₁) = 0}.Finite :=
    fun x₀ => finite_of_irred_not_dvd hirr (hnd_fib x₀)
  refine (hfinBad.union (hFinAff.biUnion fun w _ => hfinFib w.1)).subset ?_
  rintro ⟨u, v⟩ huv
  have hql : MvPolynomial.eval ![u, v] (q l) = 0 := by
    rw [q, MvPolynomial.eval_map]
    exact huv
  by_cases hd : MvPolynomial.eval ![u, v] (q d₁ * q d₂) = 0
  · exact Or.inl ⟨hql, hd⟩
  · right
    have hd1 : MvPolynomial.eval ![u, v] (q d₁) ≠ 0 := left_ne_zero_of_mul (by simpa [MvPolynomial.eval_mul] using hd)
    have hd2 : MvPolynomial.eval ![u, v] (q d₂) ≠ 0 := right_ne_zero_of_mul (by simpa [MvPolynomial.eval_mul] using hd)
    have hweier : (MvPolynomial.eval ![u, v] (q r₂)) ^ 2 * (MvPolynomial.eval ![u, v] (q d₁)) ^ 3 -
        ((MvPolynomial.eval ![u, v] (q r₁)) ^ 3 +
          A * MvPolynomial.eval ![u, v] (q r₁) * (MvPolynomial.eval ![u, v] (q d₁)) ^ 2 +
          B * (MvPolynomial.eval ![u, v] (q d₁)) ^ 3) * (MvPolynomial.eval ![u, v] (q d₂)) ^ 2 = 0 := by
      by_contra hne
      set prodQ := MvPolynomial.eval ![u, v] (q d₁) * MvPolynomial.eval ![u, v] (q d₂) *
        ((MvPolynomial.eval ![u, v] (q r₂)) ^ 2 * (MvPolynomial.eval ![u, v] (q d₁)) ^ 3 -
          ((MvPolynomial.eval ![u, v] (q r₁)) ^ 3 +
            A * MvPolynomial.eval ![u, v] (q r₁) * (MvPolynomial.eval ![u, v] (q d₁)) ^ 2 +
            B * (MvPolynomial.eval ![u, v] (q d₁)) ^ 3) * (MvPolynomial.eval ![u, v] (q d₂)) ^ 2)
      have hprodQ : prodQ ≠ 0 := mul_ne_zero (mul_ne_zero hd1 hd2) hne
      let xK : ℕ → K := fun i =>
        if i = 0 then algebraMap ℚ K u else if i = 1 then algebraMap ℚ K v
        else if i = 2 then algebraMap ℚ K prodQ⁻¹ else 0
      have hevK : ∀ t : T, MvPolynomial.aeval xK (SystemOps.P (tToSys t)) =
          algebraMap ℚ K (MvPolynomial.eval ![u, v] (q t)) := fun t => by
        rw [aeval_tToSys_q]
        simp only [xK, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
        exact aeval_map_rat_K u v (q t)
      have htrue : fSys [tToSys l,
          subP (mulP (varP 2) (mulP (mulP (tToSys d₁) (tToSys d₂))
            (weierClearPoly (fromRatF A) (fromRatF B) (tToSys r₁) (tToSys d₁) (tToSys r₂) (tToSys d₂))))
            SystemOps.one] = true := by
        refine (hfSys _).mpr ⟨xK, fun e he => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [hevK, hql, map_zero]
        · simp only [weierClearPoly, P_subP, P_addP, P_mulP, P_powP, P_varP, P_constFrac hA,
            P_constFrac hB, SystemOps.oneP, value_fromRatF, map_sub, map_add, map_mul, map_pow,
            map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hevK, sub_eq_zero]
          have hx2 : xK 2 = algebraMap ℚ K prodQ⁻¹ := by simp [xK]
          rw [hx2]
          calc
            _ = algebraMap ℚ K (prodQ⁻¹ * prodQ) := by
              simp only [prodQ, map_mul, map_sub, map_add, map_pow]
              ring
            _ = 1 := by rw [inv_mul_cancel₀ hprodQ, map_one]
      rw [htrue] at hwB
      cases hwB
    set x₀ := MvPolynomial.eval ![u, v] (q r₁) / MvPolynomial.eval ![u, v] (q d₁)
    set y₀ := MvPolynomial.eval ![u, v] (q r₂) / MvPolynomial.eval ![u, v] (q d₂)
    have hpt : (x₀, y₀) ∈ Eaff := by
      change y₀ ^ 2 = x₀ ^ 3 + A * x₀ + B
      dsimp only [x₀, y₀]
      field_simp
      linear_combination hweier
    refine Set.mem_iUnion₂.mpr ⟨(x₀, y₀), hpt, hql, ?_⟩
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_C, x₀, sub_eq_zero]
    exact (div_mul_cancel₀ _ hd1).symm

lemma checkNoA_complete {r : (ℚ × ℚ × ℚ × ℚ × ℚ) → ℕ} {fSys : List Poly → Bool}
    (hr : ∀ a, ∀ [(W a).IsElliptic], r a = Module.finrank ℤ (W a).toAffine.Point)
    (hfSys : ∀ s, fSys s = true ↔ ∃ x : ℕ → K, ∀ p ∈ s, MvPolynomial.aeval x (SystemOps.P p) = 0)
    {l : T} (ha : absq l) (hw : NoASpec l) :
    ∃ c : NoACert, checkNoA r fSys l c = true := by
  obtain ⟨w⟩ := hw
  refine ⟨((w.A, w.B), (w.r₁, w.d₁, w.r₂, w.d₂)), ?_⟩
  have hA := fromRatF_den_ne_zero w.A
  have hB := fromRatF_den_ne_zero w.B
  have hEll : (shortE w.A w.B).IsElliptic := w.isElliptic
  have hdisc : 4 * w.A ^ 3 + 27 * w.B ^ 2 ≠ 0 := (isElliptic_shortE_iff w.A w.B).mp w.isElliptic
  have hirrK : Irreducible (MvPolynomial.map (algebraMap ℚ K) (q l)) := by
    unfold q
    rw [MvPolynomial.map_map, show (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K by ext; simp]
    exact ha
  have hirrQ : Irreducible (q l) := rational_irred ha
  have hnd_d : ¬ q l ∣ q w.d₁ * q w.d₂ := fun hd =>
    (hirrQ.prime.dvd_or_dvd hd).elim w.ndvd_d₁ w.ndvd_d₂
  have hnd_dK : ¬ MvPolynomial.map (algebraMap ℚ K) (q l) ∣
      MvPolynomial.map (algebraMap ℚ K) (q w.d₁ * q w.d₂) := fun h => hnd_d (dvd_of_map_dvd h)
  have hnd_d1K : ¬ MvPolynomial.map (algebraMap ℚ K) (q l) ∣
      MvPolynomial.map (algebraMap ℚ K) (q w.d₁) := fun h => w.ndvd_d₁ (dvd_of_map_dvd h)
  have eval_map_K : ∀ (u v : K) (g : MvPolynomial (Fin 2) ℚ),
      MvPolynomial.aeval ![u, v] (MvPolynomial.map (algebraMap ℚ K) g) =
        MvPolynomial.aeval ![u, v] g := fun u v g => by
    rw [MvPolynomial.aeval_map_algebraMap]
  unfold checkNoA noASysDom noASysNC noASysW
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [discNZBool_iff hA hB, value_fromRatF, value_fromRatF]
    exact hdisc
  · rw [decide_eq_true_eq, @hr (0, 0, 0, w.A, w.B) hEll]
    exact w.rankZero
  · refine (hfSys _).mpr ?_
    obtain ⟨u, v, huv, hdne⟩ := exists_point_on_irred_ne_zero hirrK hnd_dK
    rw [eval_map_K] at huv
    rw [eval_map_K, map_mul] at hdne
    let x : ℕ → K := fun i =>
      if i = 0 then u else if i = 1 then v
      else if i = 2 then (MvPolynomial.aeval ![u, v] (q w.d₁) * MvPolynomial.aeval ![u, v] (q w.d₂))⁻¹
      else 0
    refine ⟨x, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [aeval_tToSys_q]
      simpa [x] using huv
    · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, aeval_tToSys_q, sub_eq_zero, x, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      exact inv_mul_cancel₀ hdne
  · refine (hfSys _).mpr ?_
    obtain ⟨u₁, v₁, huv₁, hd1_1⟩ := exists_point_on_irred_ne_zero hirrK hnd_d1K
    rw [eval_map_K] at huv₁ hd1_1
    set lam : K := MvPolynomial.aeval ![u₁, v₁] (q w.r₁) / MvPolynomial.aeval ![u₁, v₁] (q w.d₁)
    have hnd_lam : ¬ MvPolynomial.map (algebraMap ℚ K) (q l) ∣
        MvPolynomial.map (algebraMap ℚ K) (q w.r₁) - MvPolynomial.C lam * MvPolynomial.map (algebraMap ℚ K) (q w.d₁) :=
      not_dvd_sub_C_K w.ndvd_d₁ w.nonconst lam
    have hnd_prod : ¬ MvPolynomial.map (algebraMap ℚ K) (q l) ∣
        MvPolynomial.map (algebraMap ℚ K) (q w.d₁) *
          (MvPolynomial.map (algebraMap ℚ K) (q w.r₁) - MvPolynomial.C lam * MvPolynomial.map (algebraMap ℚ K) (q w.d₁)) :=
      fun h => (hirrK.prime.dvd_or_dvd h).elim hnd_d1K hnd_lam
    obtain ⟨u₂, v₂, huv₂, hp2⟩ := exists_point_on_irred_ne_zero hirrK hnd_prod
    rw [eval_map_K] at huv₂
    simp only [map_mul, map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      eval_map_K] at hp2
    have hd1_2 : MvPolynomial.aeval ![u₂, v₂] (q w.d₁) ≠ 0 := left_ne_zero_of_mul hp2
    have hdiff : MvPolynomial.aeval ![u₂, v₂] (q w.r₁) - lam * MvPolynomial.aeval ![u₂, v₂] (q w.d₁) ≠ 0 :=
      right_ne_zero_of_mul hp2
    have hcross : MvPolynomial.aeval ![u₁, v₁] (q w.r₁) * MvPolynomial.aeval ![u₂, v₂] (q w.d₁) -
        MvPolynomial.aeval ![u₂, v₂] (q w.r₁) * MvPolynomial.aeval ![u₁, v₁] (q w.d₁) ≠ 0 := by
      intro hz
      apply hdiff
      dsimp only [lam]
      field_simp
      linear_combination -hz
    let prodV := MvPolynomial.aeval ![u₁, v₁] (q w.d₁) * MvPolynomial.aeval ![u₂, v₂] (q w.d₁) *
      (MvPolynomial.aeval ![u₁, v₁] (q w.r₁) * MvPolynomial.aeval ![u₂, v₂] (q w.d₁) -
        MvPolynomial.aeval ![u₂, v₂] (q w.r₁) * MvPolynomial.aeval ![u₁, v₁] (q w.d₁))
    have hprod : prodV ≠ 0 := mul_ne_zero (mul_ne_zero hd1_1 hd1_2) hcross
    let x : ℕ → K := fun i =>
      if i = 0 then u₁ else if i = 1 then v₁
      else if i = 2 then u₂ else if i = 3 then v₂
      else if i = 4 then prodV⁻¹ else 0
    refine ⟨x, fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [aeval_tToSys_q]
      simpa [x] using huv₁
    · rw [aeval_shiftN_tToSys]
      simpa [x] using huv₂
    · simp only [P_subP, P_mulP, P_varP, SystemOps.oneP, map_sub, map_mul, map_one,
        MvPolynomial.aeval_X, aeval_tToSys_q, aeval_shiftN_tToSys, sub_eq_zero, x,
        ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
      exact inv_mul_cancel₀ hprod
  · rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨x, hx⟩ := (hfSys _).mp htrue
    have hql0 : MvPolynomial.aeval ![x 0, x 1] (q l) = 0 := by
      have h := hx _ List.mem_cons_self
      rwa [aeval_tToSys_q] at h
    obtain ⟨s, hs⟩ := w.weierstrass_dvd
    have hw0 := congrArg (MvPolynomial.aeval ![x 0, x 1]) hs
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, hql0, zero_mul] at hw0
    have h1 := hx _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [weierClearPoly, P_subP, P_addP, P_mulP, P_powP, P_varP, P_constFrac hA,
      P_constFrac hB, SystemOps.oneP, value_fromRatF, map_sub, map_add, map_mul, map_pow,
      map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_C, aeval_tToSys_q, sub_eq_zero] at h1
    have hzero : (MvPolynomial.aeval ![x 0, x 1] (q w.r₂)) ^ 2 * (MvPolynomial.aeval ![x 0, x 1] (q w.d₁)) ^ 3 -
        ((MvPolynomial.aeval ![x 0, x 1] (q w.r₁)) ^ 3 +
          algebraMap ℚ K w.A * (MvPolynomial.aeval ![x 0, x 1] (q w.r₁) *
            (MvPolynomial.aeval ![x 0, x 1] (q w.d₁)) ^ 2) +
          algebraMap ℚ K w.B * (MvPolynomial.aeval ![x 0, x 1] (q w.d₁)) ^ 3) *
        (MvPolynomial.aeval ![x 0, x 1] (q w.d₂)) ^ 2 = 0 := by
      linear_combination hw0
    rw [hzero, mul_zero, mul_zero] at h1
    exact zero_ne_one h1

end Conjectures.CenterManuscripts.PlaneInfinityDetector.GenusOneInfinityDecision
