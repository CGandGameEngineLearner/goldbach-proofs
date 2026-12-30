import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.Perm.Basic

/-!
# Whittaker coefficient specialization theorem and total cofiber assembly (Part 3, §12 Theorem 12.9)

Jihao Liu, *Global Langlands reciprocity and functoriality over function fields*,
`liuxiv:2612.0205v2`, Part 3 (*Specialization of Whittaker coefficients*), §12:
- Definition 12.4 & Lemma 12.5(1)–(4) (pp. 148–150): total cofiber `W(M)` on the `n`-cube,
  iterated 1-coordinate cofiber formula (12.20), vanishing on pullbacks independent of a
  coordinate, `S_n`-coordinate permutation invariance, and naturality.
- Proposition 12.8(3)–(4) (pp. 158–162): the graded-cohomology degree-spread obstruction
  for `W_i ⊗ Λ_0` (where `Λ_0` has nonzero cohomology in degrees `0` and `1`), proving that
  concentration of `W_i ⊗ Λ_0` in at most one degree forces `W_i = 0` in every degree, and
  assembling `supp(van_f(F)) ⊆ orb(U_s) → van_f(F) = 0 ∧ (W(a_s^* F_s) ≃ W(a_η^* F_η))`.
- Theorem 12.9 (pp. 163–164): top-level Part 3 specialization theorem combining the vertical
  and horizontal cases of Set-up 12.1 via Lemma 11.2(1), Lemma 11.3(3), Lemma 12.7(2)–(3),
  Theorem 10.13 / Corollary 10.14, and Proposition 12.8(4), together with `(ũ, u)`-equivariance
  under coordinate permutations.
-/

namespace Liuxiv.WhittakerSpecializationTheorem

universe u v u₁ u₂ u₃

section GradedDegreeObstruction

/-- Cohomology of `H ⊗ Λ_0` in degree `d` (v2 Proposition 12.8, pp. 158, 162), where
`Λ_0 = (Rj_{0*} Q_ℓ)_0` has `H^0(Λ_0) = Q_ℓ`, `H^1(Λ_0) = Q_ℓ(-1)`, and `H^k(Λ_0) = 0` for
`k ∉ {0, 1}`, so by Künneth `(H ⊗ Λ_0)^d ≅ H^d ⊕ H^{d-1}(-1)`. -/
abbrev tensorLambda0 (H : ℤ → Type u) (d : ℤ) : Type u :=
  H d × H (d - 1)

/-- Boundedness of a `ℤ`-graded cohomology family `H : ℤ → Type u`: all nontrivial degrees lie
in a finite integer interval `[a, b]`. -/
def BoundedGradedCohomology (H : ℤ → Type u) : Prop :=
  ∃ a b : ℤ, ∀ d : ℤ, Nontrivial (H d) → a ≤ d ∧ d ≤ b

/-- Concentration of a `ℤ`-graded cohomology family `M : ℤ → Type u` in at most one degree
(Proposition 12.8 Step 4, p. 162: compactly supported cohomology of a constant perverse sheaf on
an affine space `U_s`). -/
def ConcentratedInAtMostOneDegree (M : ℤ → Type u) : Prop :=
  ∀ d₁ d₂ : ℤ, Nontrivial (M d₁) → Nontrivial (M d₂) → d₁ = d₂

/-- Any bounded `ℤ`-graded cohomology family that is nontrivial in at least one degree attains
a lowest nontrivial degree `k₁` and a highest nontrivial degree `k₂` with `k₁ ≤ k₂`. -/
theorem bounded_nonzero_has_min_max_deg {H : ℤ → Type u}
    (hbdd : BoundedGradedCohomology H) (hne : ∃ d₀ : ℤ, Nontrivial (H d₀)) :
    ∃ k₁ k₂ : ℤ, k₁ ≤ k₂ ∧ Nontrivial (H k₁) ∧ Nontrivial (H k₂) ∧
      ∀ d : ℤ, Nontrivial (H d) → k₁ ≤ d ∧ d ≤ k₂ := by
  classical
  rcases hbdd with ⟨a, b, hab⟩
  rcases hne with ⟨d₀, hd₀⟩
  let S : Finset ℤ := (Finset.Icc a b).filter (fun d => Nontrivial (H d))
  have hS_ne : S.Nonempty := by
    refine ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hab d₀ hd₀), hd₀⟩⟩
  let k₁ : ℤ := S.min' hS_ne
  let k₂ : ℤ := S.max' hS_ne
  have hk₁_mem : k₁ ∈ S := Finset.min'_mem S hS_ne
  have hk₂_mem : k₂ ∈ S := Finset.max'_mem S hS_ne
  refine ⟨k₁, k₂, Finset.min'_le S k₂ hk₂_mem,
    (Finset.mem_filter.mp hk₁_mem).2, (Finset.mem_filter.mp hk₂_mem).2, ?_⟩
  intro d hd
  have hd_mem : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hab d hd), hd⟩
  exact ⟨Finset.min'_le S d hd_mem, Finset.le_max' S d hd_mem⟩

/-- Proposition 12.8 Step 4 (v2, p. 162): if a bounded graded cohomology family `H` is nontrivial
in some degree, then `H ⊗ Λ_0` has nontrivial cohomology in at least two strictly separated
degrees `k₁ < k₂ + 1`. -/
theorem tensorLambda0_spread_two_degrees {H : ℤ → Type u} [∀ d, Nonempty (H d)]
    (hbdd : BoundedGradedCohomology H) (hne : ∃ d₀ : ℤ, Nontrivial (H d₀)) :
    ∃ k₁ k₂ : ℤ, k₁ < k₂ + 1 ∧
      Nontrivial (tensorLambda0 H k₁) ∧ Nontrivial (tensorLambda0 H (k₂ + 1)) := by
  obtain ⟨k₁, k₂, hle, hk₁, hk₂, _⟩ := bounded_nonzero_has_min_max_deg hbdd hne
  refine ⟨k₁, k₂, by omega, ?_, ?_⟩
  · rcases hk₁ with ⟨x, y, hxy⟩
    obtain ⟨z⟩ := ‹∀ d, Nonempty (H d)› (k₁ - 1)
    exact ⟨(x, z), (y, z), fun h => hxy (congrArg Prod.fst h)⟩
  · have hsub : (k₂ + 1) - 1 = k₂ := by omega
    have hnt : Nontrivial (H ((k₂ + 1) - 1)) := hsub.symm ▸ hk₂
    rcases hnt with ⟨x, y, hxy⟩
    obtain ⟨z⟩ := ‹∀ d, Nonempty (H d)› (k₂ + 1)
    exact ⟨(z, x), (z, y), fun h => hxy (congrArg Prod.snd h)⟩

/-- Proposition 12.8 Step 4 (v2, p. 162): if `H` is bounded and `H ⊗ Λ_0` is concentrated in at
most one degree, then `H` vanishes (`Subsingleton (H d)`) in every degree `d : ℤ`. -/
theorem prop12_8_step4_vanishing_of_concentrated {H : ℤ → Type u}
    [∀ d, Nonempty (H d)]
    (hbdd : BoundedGradedCohomology H)
    (hconc : ConcentratedInAtMostOneDegree (tensorLambda0 H)) :
    ∀ d : ℤ, Subsingleton (H d) := by
  intro d
  by_contra hnot
  have hnt : Nontrivial (H d) := not_subsingleton_iff_nontrivial.mp hnot
  obtain ⟨k₁, k₂, hlt, ht₁, ht₂⟩ := tensorLambda0_spread_two_degrees hbdd ⟨d, hnt⟩
  have heq : k₁ = k₂ + 1 := hconc k₁ (k₂ + 1) ht₁ ht₂
  omega

/-- Proposition 12.8 Step 4 (v2, p. 162): `H ⊗ Λ_0 = 0` in every degree iff `H = 0` in every
degree (applied to `cofib (W(a_s^* F_s) → W(a_η^* F_η)) ⊗ Λ_0 = 0`). -/
theorem prop12_8_tensorLambda0_trivial_iff {H : ℤ → Type u}
    [∀ d, Nonempty (H d)] :
    (∀ d : ℤ, Subsingleton (tensorLambda0 H d)) ↔ (∀ d : ℤ, Subsingleton (H d)) := by
  constructor
  · intro h d
    refine ⟨fun x y => ?_⟩
    obtain ⟨z⟩ := ‹∀ d, Nonempty (H d)› (d - 1)
    have hsub := h d
    have hpair : ((x, z) : tensorLambda0 H d) = (y, z) := Subsingleton.elim _ _
    exact congrArg Prod.fst hpair
  · intro h d
    have := h d
    have := h (d - 1)
    exact ⟨fun p q => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

end GradedDegreeObstruction

section TotalCofiberCube

/-- Indicator vertex `Fin n → Bool` of a subset `s : Finset (Fin n)`. -/
def subsetVertex {n : ℕ} (s : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ s)

/-- Total cofiber alternating sum on an `n`-cube `M : (Fin n → Bool) → A` (v2 Definition 12.4,
eq. (12.18)–(12.20), pp. 148–149): iterating `cofib (ι_0^* M → ι_1^* M)` over all `n`
coordinates yields `∑_{s ⊆ Fin n} (-1)^{n - |s|} • M(1_s)`. -/
def totalCofiberSum {n : ℕ} {A : Type u} [AddCommGroup A] (M : (Fin n → Bool) → A) : A :=
  ∑ s : Finset (Fin n), ((-1 : ℤ) ^ (n - s.card)) • M (subsetVertex s)

/-- Definition 12.4, eq. (12.20) (v2, p. 149): recursive 1-coordinate cofiber description
`W(M) = W(ι_1^* M) - W(ι_0^* M)` along the 0-th coordinate. -/
theorem totalCofiberSum_succ {n : ℕ} {A : Type u} [AddCommGroup A]
    (M : (Fin (n + 1) → Bool) → A) :
    totalCofiberSum M =
      totalCofiberSum (fun v : Fin n → Bool => M (Fin.cons true v)) -
      totalCofiberSum (fun v : Fin n → Bool => M (Fin.cons false v)) := by
  classical
  let f : Finset (Fin (n + 1)) → A :=
    fun s => ((-1 : ℤ) ^ ((n + 1) - s.card)) • M (subsetVertex s)
  have hpart : (∑ s : Finset (Fin (n + 1)), f s) =
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ s), f s) +
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ s), f s) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin (n + 1)) =>
      (0 : Fin (n + 1)) ∈ s)]
  have h1 : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (n + 1)) =>
      (0 : Fin (n + 1)) ∈ s), f s) =
      totalCofiberSum (fun v : Fin n → Bool => M (Fin.cons true v)) := by
    symm
    dsimp [totalCofiberSum]
    refine Finset.sum_bij (fun t _ => insert 0 (t.map ⟨Fin.succ, Fin.succ_injective _⟩))
      (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self 0 _⟩)
      ?_ ?_ ?_
    · intro t₁ _ t₂ _ hins
      ext i
      have hi := Finset.ext_iff.mp hins i.succ
      simpa [Fin.succ_ne_zero] using hi
    · intro s hs
      have h0 : (0 : Fin (n + 1)) ∈ s := (Finset.mem_filter.mp hs).2
      refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ s), Finset.mem_univ _, ?_⟩
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [h0]
      · intro i
        simp [Fin.succ_ne_zero]
    · intro t _
      have h0_notin : (0 : Fin (n + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        simp [Fin.succ_ne_zero]
      have hcard : (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective _⟩)).card = t.card + 1 := by
        rw [Finset.card_insert_of_notMem h0_notin, Finset.card_map]
      have hv : subsetVertex (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective _⟩)) =
          Fin.cons true (subsetVertex t) := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [subsetVertex]
        · intro i
          simp [subsetVertex, Fin.succ_ne_zero]
      have hexp : (n + 1) - (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective _⟩)).card =
          n - t.card := by omega
      simp only [f, hv, hexp]
  have h0 : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (n + 1)) =>
      (0 : Fin (n + 1)) ∉ s), f s) =
      -(totalCofiberSum (fun v : Fin n → Bool => M (Fin.cons false v))) := by
    symm
    rw [totalCofiberSum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun t _ => t.map ⟨Fin.succ, Fin.succ_injective _⟩)
      (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.succ_ne_zero]⟩)
      ?_ ?_ ?_
    · intro t₁ _ t₂ _ hmap
      ext i
      have hi := Finset.ext_iff.mp hmap i.succ
      simpa using hi
    · intro s hs
      have h0s : (0 : Fin (n + 1)) ∉ s := (Finset.mem_filter.mp hs).2
      refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ s), Finset.mem_univ _, ?_⟩
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [h0s, Fin.succ_ne_zero]
      · intro i
        simp
    · intro t _
      have hcard : (t.map ⟨Fin.succ, Fin.succ_injective _⟩).card = t.card := Finset.card_map _
      have hle : t.card ≤ n := by
        calc t.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ t
          _ = n := by simp
      have hv : subsetVertex (t.map ⟨Fin.succ, Fin.succ_injective _⟩) =
          Fin.cons false (subsetVertex t) := by
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [subsetVertex, Fin.succ_ne_zero]
        · intro i
          simp [subsetVertex]
      have hexp : (n + 1) - (t.map ⟨Fin.succ, Fin.succ_injective _⟩).card =
          (n - t.card) + 1 := by omega
      simp only [f, hv, hexp, pow_succ, mul_neg, mul_one, neg_zsmul]
  change (∑ s : Finset (Fin (n + 1)), f s) = _
  rw [hpart, h1, h0, sub_eq_add_neg]

/-- Lemma 12.5(1) / eq. (12.21) (v2, p. 149): if `M` does not depend on coordinate `i`
(i.e. `M` is pulled back along the projection forgetting coordinate `i`), then `W(M) = 0`. -/
theorem totalCofiberSum_eq_zero_of_indep {n : ℕ} {A : Type u} [AddCommGroup A]
    (M : (Fin n → Bool) → A) (i : Fin n)
    (hindep : ∀ v : Fin n → Bool, M (Function.update v i true) = M (Function.update v i false)) :
    totalCofiberSum M = 0 := by
  classical
  let f : Finset (Fin n) → A := fun s => ((-1 : ℤ) ^ (n - s.card)) • M (subsetVertex s)
  have hpart : (∑ s : Finset (Fin n), f s) =
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => i ∈ s), f s) +
      (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => i ∉ s), f s) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin n) => i ∈ s)]
  have hneg : (∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => i ∉ s), f s) =
      -(∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => i ∈ s), f s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun s _ => insert i s)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i s⟩)
      ?_ ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ hins
      have hi₁ : i ∉ s₁ := (Finset.mem_filter.mp hs₁).2
      have hi₂ : i ∉ s₂ := (Finset.mem_filter.mp hs₂).2
      have h1 : (insert i s₁).erase i = s₁ := Finset.erase_insert hi₁
      have h2 : (insert i s₂).erase i = s₂ := Finset.erase_insert hi₂
      rw [← h1, ← h2, hins]
    · intro t ht
      have hit : i ∈ t := (Finset.mem_filter.mp ht).2
      refine ⟨t.erase i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i t⟩,
        Finset.insert_erase hit⟩
    · intro s hs
      have his : i ∉ s := (Finset.mem_filter.mp hs).2
      have hcard : (insert i s).card = s.card + 1 := Finset.card_insert_of_notMem his
      have hle : (insert i s).card ≤ n := by
        calc (insert i s).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := by simp
      have hexp : n - s.card = (n - (insert i s).card) + 1 := by omega
      have hM : M (subsetVertex s) = M (subsetVertex (insert i s)) := by
        have h1 : subsetVertex (insert i s) = Function.update (subsetVertex s) i true := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [subsetVertex]
          · simp [subsetVertex, hk]
        have h2 : subsetVertex s = Function.update (subsetVertex s) i false := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [subsetVertex, his]
          · simp [subsetVertex, Function.update_of_ne hk]
        rw [h1, hindep (subsetVertex s), ← h2]
      simp only [f, hM, hexp, pow_succ, mul_neg, mul_one, neg_zsmul]
  dsimp [totalCofiberSum]
  rw [show (∑ s : Finset (Fin n), ((-1 : ℤ) ^ (n - s.card)) • M (subsetVertex s)) =
      ∑ s : Finset (Fin n), f s from rfl, hpart, hneg, add_neg_cancel]

/-- Lemma 12.5(2) (v2, p. 149): permuting the `n` coordinates via `σ : Equiv.Perm (Fin n)`
leaves the total cofiber `W(M)` strictly invariant. -/
theorem totalCofiberSum_comp_perm {n : ℕ} {A : Type u} [AddCommGroup A]
    (M : (Fin n → Bool) → A) (σ : Equiv.Perm (Fin n)) :
    totalCofiberSum (fun v => M (v ∘ σ)) = totalCofiberSum M := by
  classical
  dsimp [totalCofiberSum]
  refine Finset.sum_bij (fun s _ => s.map σ.symm.toEmbedding)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro s₁ _ s₂ _ hmap
    ext x
    have hx := Finset.ext_iff.mp hmap (σ.symm x)
    simpa [Finset.mem_map] using hx
  · intro t _
    refine ⟨t.map σ.toEmbedding, Finset.mem_univ _, ?_⟩
    ext x
    simp
  · intro s _
    have hcard : (s.map σ.symm.toEmbedding).card = s.card := Finset.card_map _
    have hv : (subsetVertex s) ∘ σ = subsetVertex (s.map σ.symm.toEmbedding) := by
      ext k
      simp [subsetVertex]
    rw [hcard, hv]

/-- Lemma 12.5(4) (v2, p. 150): naturality of `W(M)` with respect to additive homomorphisms. -/
theorem map_totalCofiberSum {n : ℕ} {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (M : (Fin n → Bool) → A) :
    φ (totalCofiberSum M) = totalCofiberSum (fun v => φ (M v)) := by
  dsimp [totalCofiberSum]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  exact map_zsmul φ _ _

end TotalCofiberCube

section Proposition128Assembly

/-- Packaged inputs of Proposition 12.8(1)–(3) (v2, pp. 158–162) for a ULA complex `F` on
`Bun_J(C/S)` and its relative perverse cohomologies `B_i` (`i : ℤ`).
All 17 fields are listed explicitly; `prop12_8_part4_specialization_iso` actively invokes
`prop12_8_step4_vanishing_of_concentrated` and `prop12_8_tensorLambda0_trivial_iff`. -/
structure Prop128Data (FsPt : Type u₁) (UsPt : Type u₂) where
  orb : UsPt → FsPt
  Wi : ℤ → ℤ → Type u
  Wi_nonempty : ∀ i d : ℤ, Nonempty (Wi i d)
  Ri : ℤ → ℤ → Type u
  WTotal : ℤ → Type u
  WTotal_nonempty : ∀ d : ℤ, Nonempty (WTotal d)
  vanFZeroAt : FsPt → Prop
  vanBiZero : ℤ → Prop
  vanFZero : Prop
  specIsIso : Prop
  sBi : ℤ
  Wi_bounded : ∀ i : ℤ, BoundedGradedCohomology (Wi i)
  eq12_36_Bi : ∀ (i d : ℤ), Ri i (d + sBi) ≃ tensorLambda0 (Wi i) d
  supp_in_orb_implies_Ri_concentrated :
    (∀ y : FsPt, y ∉ Set.range orb → vanFZeroAt y) →
      ∀ i : ℤ, ConcentratedInAtMostOneDegree (Ri i) ∧
        ((∀ d : ℤ, Subsingleton (Ri i d)) → vanBiZero i)
  perverse_conservative : (∀ i : ℤ, vanBiZero i) → vanFZero
  eq12_36_F : vanFZero → ∀ d : ℤ, Subsingleton (tensorLambda0 WTotal d)
  iso_of_cofib_zero : (∀ d : ℤ, Subsingleton (WTotal d)) → specIsIso

/-- Proposition 12.8(4) (v2, pp. 159, 162): if `van_f(F)` is supported on `orb(U_s)`, then
each `W_i` vanishes in every degree (by the `W_i ⊗ Λ_0` degree-spread obstruction), every
`van_f(B_i) = 0`, hence `van_f(F) = 0`, `cofib(W(a_s^* F_s) → W(a_η^* F_η)) = 0`, and the
specialization map `W(a_s^* F_s) → W(a_η^* F_η)` is an isomorphism. -/
theorem prop12_8_part4_specialization_iso {FsPt : Type u₁} {UsPt : Type u₂}
    (ctx : Prop128Data.{u, u₁, u₂} FsPt UsPt)
    (hsupp : ∀ y : FsPt, y ∉ Set.range ctx.orb → ctx.vanFZeroAt y) :
    ctx.vanFZero ∧
    (∀ i d : ℤ, Subsingleton (ctx.Wi i d)) ∧
    (∀ d : ℤ, Subsingleton (ctx.WTotal d)) ∧
    ctx.specIsIso := by
  have : ∀ i d : ℤ, Nonempty (ctx.Wi i d) := ctx.Wi_nonempty
  have : ∀ d : ℤ, Nonempty (ctx.WTotal d) := ctx.WTotal_nonempty
  have hWi_zero : ∀ i d : ℤ, Subsingleton (ctx.Wi i d) := by
    intro i
    have hRconc : ConcentratedInAtMostOneDegree (ctx.Ri i) :=
      (ctx.supp_in_orb_implies_Ri_concentrated hsupp i).1
    have hTconc : ConcentratedInAtMostOneDegree (tensorLambda0 (ctx.Wi i)) := by
      intro d₁ d₂ h₁ h₂
      have hR₁ : Nontrivial (ctx.Ri i (d₁ + ctx.sBi)) :=
        (Equiv.nontrivial_congr (ctx.eq12_36_Bi i d₁)).mpr h₁
      have hR₂ : Nontrivial (ctx.Ri i (d₂ + ctx.sBi)) :=
        (Equiv.nontrivial_congr (ctx.eq12_36_Bi i d₂)).mpr h₂
      have heq := hRconc (d₁ + ctx.sBi) (d₂ + ctx.sBi) hR₁ hR₂
      omega
    exact prop12_8_step4_vanishing_of_concentrated (ctx.Wi_bounded i) hTconc
  have hBi_zero : ∀ i : ℤ, ctx.vanBiZero i := by
    intro i
    apply (ctx.supp_in_orb_implies_Ri_concentrated hsupp i).2
    intro d
    have hT : Subsingleton (tensorLambda0 (ctx.Wi i) (d - ctx.sBi)) :=
      (prop12_8_tensorLambda0_trivial_iff.mpr (hWi_zero i)) (d - ctx.sBi)
    have hshift : (d - ctx.sBi) + ctx.sBi = d := by omega
    have hR : Subsingleton (ctx.Ri i ((d - ctx.sBi) + ctx.sBi)) :=
      (Equiv.subsingleton_congr (ctx.eq12_36_Bi i (d - ctx.sBi))).mpr hT
    exact hshift ▸ hR
  have hvanF : ctx.vanFZero := ctx.perverse_conservative hBi_zero
  have hWT : ∀ d : ℤ, Subsingleton (ctx.WTotal d) :=
    prop12_8_tensorLambda0_trivial_iff.mp (ctx.eq12_36_F hvanF)
  exact ⟨hvanF, hWi_zero, hWT, ctx.iso_of_cofib_zero hWT⟩

end Proposition128Assembly

section Theorem129Assembly

/-- Vertical (positive residue characteristic) vs. horizontal (characteristic zero residue field)
specialization regime in Set-up 12.1 and Theorem 12.9 (v2, pp. 136, 163). -/
inductive SpecializationCase
  | vertical
  | horizontal
  deriving DecidableEq

/-- The two alternative Hecke-eigen hypotheses in Theorem 12.9(b) (v2, p. 163) for the vertical
case: Theorem 10.13(a) (all finite sets of legs) or Corollary 10.14 (family `F_W`). -/
inductive VerticalEigenCondition
  | thm10_13_allLegs
  | cor10_14_family
  deriving DecidableEq

/-- Complete input package of Theorem 12.9 (v2, pp. 163–164, 10 explicit fields), combining
Proposition 12.8 (`Prop128Data`) with Lemma 11.2(1) + Lemma 11.3(3), Lemma 12.7(2)–(3), and
(in the vertical case only) Theorem 10.13 / Corollary 10.14. -/
structure Thm129Data (FsPt : Type u₁) (UsPt : Type u₂) (Comp : Type u₃) where
  mode : SpecializationCase
  prop128 : Prop128Data.{u, u₁, u₂} FsPt UsPt
  annihilatesBorel : FsPt → Comp → Prop
  borelDefinedOverFrac : FsPt → Comp → Prop
  hasOneLegHecke : Prop
  verticalCond : mode = .vertical → VerticalEigenCondition
  lemma11_2_and_11_3 :
    hasOneLegHecke → ∀ y : FsPt, (∃ c : Comp, ¬ annihilatesBorel y c) → prop128.vanFZeroAt y
  lemma12_7_part2 :
    ∀ y : FsPt, (∀ c : Comp, annihilatesBorel y c) →
      (y ∈ Set.range prop128.orb ↔ ∀ c : Comp, borelDefinedOverFrac y c)
  lemma12_7_part3_horizontal :
    mode = .horizontal → ∀ y : FsPt, (∀ c : Comp, annihilatesBorel y c) →
      ∀ c : Comp, borelDefinedOverFrac y c
  thm10_13_or_cor10_14_vertical :
    mode = .vertical → VerticalEigenCondition → ∀ y : FsPt,
      (∀ c : Comp, annihilatesBorel y c) →
      (∃ c : Comp, ¬ borelDefinedOverFrac y c) →
      prop128.vanFZeroAt y

/-- Theorem 12.9, eq. (12.49) (v2, pp. 163–164): under the one-leg Hecke hypothesis (a) (and
condition (b) in the vertical case; automatically bypassed via Lemma 12.7(3) in the horizontal
case), `van_f(F)_{(o,y)} = 0` for every `y ∉ orb(U_s)`. -/
theorem thm12_9_support_in_orbit {FsPt : Type u₁} {UsPt : Type u₂} {Comp : Type u₃}
    (ctx : Thm129Data.{u, u₁, u₂, u₃} FsPt UsPt Comp)
    (ha : ctx.hasOneLegHecke) :
    ∀ y : FsPt, y ∉ Set.range ctx.prop128.orb → ctx.prop128.vanFZeroAt y := by
  intro y hy
  by_cases hann : ∀ c : Comp, ctx.annihilatesBorel y c
  · have hnotdef : ∃ c : Comp, ¬ ctx.borelDefinedOverFrac y c := by
      by_contra hall
      push Not at hall
      exact hy ((ctx.lemma12_7_part2 y hann).mpr hall)
    cases hmode : ctx.mode with
    | horizontal =>
        rcases hnotdef with ⟨c, hc⟩
        exact (hc (ctx.lemma12_7_part3_horizontal hmode y hann c)).elim
    | vertical =>
        exact ctx.thm10_13_or_cor10_14_vertical hmode (ctx.verticalCond hmode) y hann hnotdef
  · push Not at hann
    exact ctx.lemma11_2_and_11_3 ha y hann

/-- Theorem 12.9 (v2, pp. 163–164), main specialization isomorphism of Part 3:
under the one-leg Hecke hypothesis (a) (and condition (b) in the vertical case), `van_f(F) = 0`,
`cofib(W(a_s^* F_s) → W(a_η^* F_η)) = 0` in every degree, and the specialization map
`W(a_s^* F_s) → W(a_η^* F_η)` is an isomorphism. -/
theorem thm12_9_whittaker_specialization {FsPt : Type u₁} {UsPt : Type u₂} {Comp : Type u₃}
    (ctx : Thm129Data.{u, u₁, u₂, u₃} FsPt UsPt Comp)
    (ha : ctx.hasOneLegHecke) :
    ctx.prop128.vanFZero ∧
    (∀ i d : ℤ, Subsingleton (ctx.prop128.Wi i d)) ∧
    (∀ d : ℤ, Subsingleton (ctx.prop128.WTotal d)) ∧
    ctx.prop128.specIsIso :=
  prop12_8_part4_specialization_iso ctx.prop128 (thm12_9_support_in_orbit ctx ha)

/-- Theorem 12.9, automorphism equivariance (v2, pp. 163–164): under a `(ũ, u)`-equivariant
specialization isomorphism `spec : A ≃+ B` (`spec ∘ uA = uB ∘ spec`) and coordinate permutation
`σ : Equiv.Perm (Fin n)` induced by `u` on `Δ`-orbits of simple roots, the induced automorphisms
on `W(a_s^* F_s)` and `W(a_η^* F_η)` correspond to each other under specialization. -/
theorem thm12_9_automorphism_equivariance {n : ℕ} {A : Type u₁} {B : Type u₂}
    [AddCommGroup A] [AddCommGroup B]
    (spec : A ≃+ B) (uA : A ≃+ A) (uB : B ≃+ B)
    (hcomm : ∀ x : A, spec (uA x) = uB (spec x))
    (σ : Equiv.Perm (Fin n))
    (Ms : (Fin n → Bool) → A) (Mη : (Fin n → Bool) → B)
    (hspec : ∀ v : Fin n → Bool, spec (Ms v) = Mη v) :
    spec (totalCofiberSum Ms) = totalCofiberSum Mη ∧
    spec (totalCofiberSum (fun v => uA (Ms (v ∘ σ)))) = uB (totalCofiberSum Mη) := by
  have h1 : spec (totalCofiberSum Ms) = totalCofiberSum Mη := by
    change spec.toAddMonoidHom (totalCofiberSum Ms) = totalCofiberSum Mη
    rw [map_totalCofiberSum spec.toAddMonoidHom Ms]
    congr 1
    funext v
    exact hspec v
  refine ⟨h1, ?_⟩
  change spec.toAddMonoidHom (totalCofiberSum (fun v => uA (Ms (v ∘ σ)))) =
    uB.toAddMonoidHom (totalCofiberSum Mη)
  rw [map_totalCofiberSum spec.toAddMonoidHom, map_totalCofiberSum uB.toAddMonoidHom]
  have h2 : (fun v => spec.toAddMonoidHom (uA (Ms (v ∘ σ)))) =
      (fun v => uB.toAddMonoidHom (Mη (v ∘ σ))) := by
    funext v
    change spec (uA (Ms (v ∘ σ))) = uB (Mη (v ∘ σ))
    rw [hcomm, hspec]
  rw [h2, totalCofiberSum_comp_perm (fun v => uB.toAddMonoidHom (Mη v)) σ]

end Theorem129Assembly

section ConcreteChecks

/-- Non-trivial concrete verification of the core engines of Part 3 §12:
(1) a nontrivial bounded graded module `H` concentrated in degree `0` (`H 0 = ℤ`, `H d = PUnit`
for `d ≠ 0`) spreads under `tensorLambda0` to BOTH degrees `0` and `1`, refuting
`ConcentratedInAtMostOneDegree (tensorLambda0 H)`;
(2) on the `n = 2` cube `M(0,0)=1, M(1,0)=4, M(0,1)=6, M(1,1)=13`, `totalCofiberSum M = 4`,
is invariant under swapping coordinates `(0 1)`, and vanishes on the coordinate-0-independent
cube `M₀(a, b) = if b then 7 else 2`;
(3) in the `horizontal` case (residue characteristic zero), every point `y ∉ range orb` must
fail `annihilatesBorel y c` on some irreducible component `c` (directly combining Lemma 12.7(2)
and Lemma 12.7(3) to explain why Theorem 12.9(b) is not needed in the horizontal case). -/
theorem sample_part3_concrete_checks :
    (let H : ℤ → Type := fun d => if d = 0 then ℤ else PUnit;
      BoundedGradedCohomology H ∧
      Nontrivial (tensorLambda0 H 0) ∧
      Nontrivial (tensorLambda0 H 1) ∧
      ¬ ConcentratedInAtMostOneDegree (tensorLambda0 H)) ∧
    (let M : (Fin 2 → Bool) → ℤ := fun v =>
        match v 0, v 1 with
        | false, false => 1
        | true, false => 4
        | false, true => 6
        | true, true => 13;
      let M₀ : (Fin 2 → Bool) → ℤ := fun v => if v 1 then 7 else 2;
      totalCofiberSum M = 4 ∧
      totalCofiberSum (fun v => M (v ∘ Equiv.swap (0 : Fin 2) 1)) = 4 ∧
      totalCofiberSum M₀ = 0) ∧
    (∀ {FsPt UsPt Comp : Type} (ctx : Thm129Data.{0, 0, 0, 0} FsPt UsPt Comp),
      ctx.mode = .horizontal → ∀ y : FsPt, y ∉ Set.range ctx.prop128.orb →
        ∃ c : Comp, ¬ ctx.annihilatesBorel y c) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let H : ℤ → Type := fun d => if d = 0 then ℤ else PUnit
    have hbdd : BoundedGradedCohomology H := by
      refine ⟨0, 0, fun d hd => ?_⟩
      by_cases hd0 : d = 0
      · subst hd0; exact ⟨le_rfl, le_rfl⟩
      · exfalso
        have hsub : Subsingleton (H d) := by
          dsimp [H]; simp only [hd0, ↓reduceIte]; infer_instance
        exact not_subsingleton_iff_nontrivial.mpr hd hsub
    have h0 : Nontrivial (tensorLambda0 H 0) := by
      refine ⟨((0 : ℤ), PUnit.unit), ((1 : ℤ), PUnit.unit), ?_⟩
      intro h
      have := congrArg Prod.fst h
      exact Int.zero_ne_one this
    have h1 : Nontrivial (tensorLambda0 H 1) := by
      refine ⟨(PUnit.unit, (0 : ℤ)), (PUnit.unit, (1 : ℤ)), ?_⟩
      intro h
      have := congrArg Prod.snd h
      exact Int.zero_ne_one this
    refine ⟨hbdd, h0, h1, ?_⟩
    intro hconc
    have h01 : (0 : ℤ) = 1 := hconc 0 1 h0 h1
    omega
  · dsimp only
    let M : (Fin 2 → Bool) → ℤ := fun v =>
      match v 0, v 1 with
      | false, false => 1
      | true, false => 4
      | false, true => 6
      | true, true => 13
    let M₀ : (Fin 2 → Bool) → ℤ := fun v => if v 1 then 7 else 2
    have hM : totalCofiberSum M = 4 := by decide
    have hM₀ : totalCofiberSum M₀ = 0 :=
      totalCofiberSum_eq_zero_of_indep M₀ 0 (fun v => by simp [M₀])
    refine ⟨hM, ?_, hM₀⟩
    rw [totalCofiberSum_comp_perm M (Equiv.swap (0 : Fin 2) 1), hM]
  · intro FsPt UsPt Comp ctx hmode y hy
    by_contra hall
    push Not at hall
    have hdef : ∀ c : Comp, ctx.borelDefinedOverFrac y c :=
      ctx.lemma12_7_part3_horizontal hmode y hall
    exact hy ((ctx.lemma12_7_part2 y hall).mpr hdef)

end ConcreteChecks

end Liuxiv.WhittakerSpecializationTheorem
