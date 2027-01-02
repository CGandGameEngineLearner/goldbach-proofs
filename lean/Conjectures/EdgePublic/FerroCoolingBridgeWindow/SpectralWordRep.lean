import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralBoxGeom

/-
Complex word-space representation, highest-weight top-vector embedding of
arbitrary S_X-irreps, VPerm membership, and partition-stabilizer endomorphism
dimension bounds for FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

/-! ### Complex word-space unitary representation -/

/-- Unitary permutation representation of `Perm X` on `Word X N = (X → Fin N)`. -/
def wordRep (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N) :
    URep (Equiv.Perm X) :=
  let e : Fin (Fintype.card (FerroPermCmp.Word X N)) ≃ FerroPermCmp.Word X N :=
    (Fintype.equivFin (FerroPermCmp.Word X N)).symm
  have hpos : 0 < Fintype.card (FerroPermCmp.Word X N) := by
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact Fintype.card_pos
  { dim := Fintype.card (FerroPermCmp.Word X N)
    dim_pos := hpos
    mat := fun σ => Matrix.of fun i j => if e j = e i ∘ ⇑σ then (1 : ℂ) else 0
    map_one := by
      ext i j
      simp only [Matrix.of_apply, Equiv.Perm.coe_one, Function.comp_id, Matrix.one_apply,
        e.injective.eq_iff, eq_comm]
    map_mul := fun σ₁ σ₂ => by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (e.symm (e i ∘ ⇑σ₁))]
      · simp only [e.apply_symm_apply, ite_true, one_mul]
        have hcomp : (e i ∘ ⇑σ₁) ∘ ⇑σ₂ = e i ∘ ⇑(σ₁ * σ₂) := by ext x; rfl
        rw [hcomp]
      · intro k _ hk
        have hne : e k ≠ e i ∘ ⇑σ₁ := fun h => hk (e.injective (by rw [h, e.apply_symm_apply]))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    unitary := fun σ => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e.symm (e i ∘ ⇑σ⁻¹))]
      · have h1 : e (e.symm (e i ∘ ⇑σ⁻¹)) ∘ ⇑σ = e i := by
          rw [e.apply_symm_apply]; funext x; simp [Function.comp_apply]
        rw [h1, if_pos rfl, star_one, one_mul]
        have hiff : (e j = e i) ↔ i = j := by
          rw [e.injective.eq_iff, eq_comm]
        rw [if_congr hiff rfl rfl]
      · intro k _ hk
        have hne : e i ≠ e k ∘ ⇑σ := fun h => hk (e.injective (by
          rw [e.apply_symm_apply, h]; funext x; simp [Function.comp_apply]))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h }

/-- Canonical equivalence between `Fin (wordRep X N hN).dim` and `Word X N`. -/
def wordEquiv (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N) :
    Fin (wordRep X N hN).dim ≃ FerroPermCmp.Word X N :=
  (Fintype.equivFin (FerroPermCmp.Word X N)).symm

lemma wordRep_mat_apply {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N)
    (σ : Equiv.Perm X) (i j : Fin (wordRep X N hN).dim) :
    (wordRep X N hN).mat σ i j =
      if wordEquiv X N hN j = wordEquiv X N hN i ∘ ⇑σ then (1 : ℂ) else 0 := rfl

lemma wordRep_actLin_apply {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N)
    (σ : Equiv.Perm X) (u : EuclideanSpace ℂ (Fin (wordRep X N hN).dim))
    (i : Fin (wordRep X N hN).dim) :
    ((wordRep X N hN).actLin σ u).ofLp i =
      u.ofLp ((wordEquiv X N hN).symm (wordEquiv X N hN i ∘ ⇑σ)) := by
  change ((wordRep X N hN).mat σ *ᵥ u.ofLp) i = _
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((wordEquiv X N hN).symm (wordEquiv X N hN i ∘ ⇑σ))]
  · rw [wordRep_mat_apply]; simp [(wordEquiv X N hN).apply_symm_apply]
  · intro j _ hj
    rw [wordRep_mat_apply]
    have hne : wordEquiv X N hN j ≠ wordEquiv X N hN i ∘ ⇑σ := fun h =>
      hj ((wordEquiv X N hN).injective (by rw [h, (wordEquiv X N hN).apply_symm_apply]))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Real part of a complex word-space vector as a real `ESpace (Word X N)` vector. -/
def reWordVec {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℂ (Fin (wordRep X N hN).dim)) :
    FerroPermCmp.ESpace (FerroPermCmp.Word X N) :=
  FerroPermCmp.toE fun w => (u.ofLp ((wordEquiv X N hN).symm w)).re

/-- Imaginary part of a complex word-space vector as a real `ESpace (Word X N)` vector. -/
def imWordVec {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℂ (Fin (wordRep X N hN).dim)) :
    FerroPermCmp.ESpace (FerroPermCmp.Word X N) :=
  FerroPermCmp.toE fun w => (u.ofLp ((wordEquiv X N hN).symm w)).im

lemma norm_sq_eq_re_add_im {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (u : EuclideanSpace ℂ (Fin (wordRep X N hN).dim)) :
    ‖u‖ ^ 2 = ‖reWordVec hN u‖ ^ 2 + ‖imWordVec hN u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv (wordEquiv X N hN) _ _ fun i => ?_
  simp only [reWordVec, imWordVec, FerroPermCmp.toE, WithLp.ofLp_toLp,
    (wordEquiv X N hN).symm_apply_apply, Real.norm_eq_abs, sq_abs]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma wordRep_graphLapAlg_quad_eq_re_add_im {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    {N : ℕ} (hN : 1 ≤ N) (edge : ι → X × X)
    (u : EuclideanSpace ℂ (Fin (wordRep X N hN).dim)) :
    (star u.ofLp ⬝ᵥ (URep.evalAlg (wordRep X N hN) (graphLapAlg edge) *ᵥ u.ofLp)).re =
      (∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X N) (edge e).1 (edge e).2
          (reWordVec hN u).ofLp) +
      (∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X N) (edge e).1 (edge e).2
          (imWordVec hN u).ofLp) := by
  rw [evalAlg_graphLapAlg_quad, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold FerroPermCmp.hForm FerroPermCmp.wordAction
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Fintype.sum_equiv (wordEquiv X N hN) _ _ fun i => ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply, wordRep_actLin_apply, reWordVec, imWordVec,
    FerroPermCmp.toE, WithLp.ofLp_toLp, (wordEquiv X N hN).symm_apply_apply, Equiv.swap_inv]
  set z₁ : ℂ := u.ofLp ((wordEquiv X N hN).symm (wordEquiv X N hN i ∘ ⇑(Equiv.swap (edge e).1 (edge e).2)))
  set z₂ : ℂ := u.ofLp i
  have hfn : (fun x : X => wordEquiv X N hN i (Equiv.swap (edge e).1 (edge e).2 x)) =
      wordEquiv X N hN i ∘ ⇑(Equiv.swap (edge e).1 (edge e).2) := rfl
  rw [hfn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-! ### Complex raising operator and color-swap matrices -/

/-- Matrix of the raising operator `T_{a,b}` on `wordRep X N hN`. -/
def T_opMat (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N) (a b : Fin N) :
    Matrix (Fin (wordRep X N hN).dim) (Fin (wordRep X N hN).dim) ℂ :=
  Matrix.of fun i j =>
    (((Finset.univ.filter fun x : X =>
      wordEquiv X N hN i x = a ∧ wordEquiv X N hN j = Function.update (wordEquiv X N hN i) x b).card : ℕ) : ℂ)

lemma T_opMat_mulVec_apply {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (hN : 1 ≤ N)
    (a b : Fin N) (u : Fin (wordRep X N hN).dim → ℂ) (i : Fin (wordRep X N hN).dim) :
    (T_opMat X N hN a b *ᵥ u) i =
      ∑ x : X, if wordEquiv X N hN i x = a then
        u ((wordEquiv X N hN).symm (Function.update (wordEquiv X N hN i) x b)) else 0 := by
  simp only [T_opMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hcard : ∀ j : Fin (wordRep X N hN).dim,
      (((Finset.univ.filter fun x : X =>
        wordEquiv X N hN i x = a ∧ wordEquiv X N hN j = Function.update (wordEquiv X N hN i) x b).card : ℕ) : ℂ) =
      ∑ x : X, if wordEquiv X N hN i x = a ∧ wordEquiv X N hN j = Function.update (wordEquiv X N hN i) x b then (1 : ℂ) else 0 := fun j => by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  simp_rw [hcard, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : wordEquiv X N hN i x = a
  · simp only [hx, true_and, ite_true]
    rw [Finset.sum_eq_single ((wordEquiv X N hN).symm (Function.update (wordEquiv X N hN i) x b))]
    · simp [(wordEquiv X N hN).apply_symm_apply]
    · intro j _ hj
      have hne : wordEquiv X N hN j ≠ Function.update (wordEquiv X N hN i) x b := fun h =>
        hj ((wordEquiv X N hN).injective (by rw [h, (wordEquiv X N hN).apply_symm_apply]))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hx]

lemma T_opMat_comm_wordRep {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N)
    (a b : Fin N) (σ : Equiv.Perm X) :
    T_opMat X N hN a b * (wordRep X N hN).mat σ = (wordRep X N hN).mat σ * T_opMat X N hN a b := by
  ext i j
  have hL : (T_opMat X N hN a b * (wordRep X N hN).mat σ) i j =
      (T_opMat X N hN a b *ᵥ ((wordRep X N hN).mat σ *ᵥ Pi.single j 1)) i := by
    rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hR : ((wordRep X N hN).mat σ * T_opMat X N hN a b) i j =
      ((wordRep X N hN).mat σ *ᵥ (T_opMat X N hN a b *ᵥ Pi.single j 1)) i := by
    rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hL, hR, T_opMat_mulVec_apply]
  have hstep1 : ∀ k, ((wordRep X N hN).mat σ *ᵥ Pi.single j (1 : ℂ)) k =
      if wordEquiv X N hN j = wordEquiv X N hN k ∘ ⇑σ then (1 : ℂ) else 0 := fun k => by
    simp [Matrix.mulVec_single, wordRep_mat_apply]
  simp_rw [hstep1, (wordEquiv X N hN).apply_symm_apply]
  have hR2 : ((wordRep X N hN).mat σ *ᵥ (T_opMat X N hN a b *ᵥ Pi.single j 1)) i =
      (T_opMat X N hN a b *ᵥ Pi.single j 1) ((wordEquiv X N hN).symm (wordEquiv X N hN i ∘ ⇑σ)) :=
    wordRep_actLin_apply N hN σ (WithLp.toLp 2 (T_opMat X N hN a b *ᵥ Pi.single j 1)) i
  rw [hR2, T_opMat_mulVec_apply]
  simp_rw [(wordEquiv X N hN).apply_symm_apply]
  symm
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  simp only [Function.comp_apply]
  by_cases hx : wordEquiv X N hN i (σ x) = a
  · simp only [hx, ite_true, Pi.single_apply]
    have hupd : Function.update (wordEquiv X N hN i ∘ ⇑σ) x b =
        Function.update (wordEquiv X N hN i) (σ x) b ∘ ⇑σ := by
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · have hne : σ y ≠ σ x := fun h => hy (σ.injective h)
        simp [Function.update_of_ne hy, Function.update_of_ne hne]
    rw [hupd]
    have hiff : (wordEquiv X N hN).symm (Function.update (wordEquiv X N hN i) (σ x) b ∘ ⇑σ) = j ↔
        wordEquiv X N hN j = Function.update (wordEquiv X N hN i) (σ x) b ∘ ⇑σ := by
      constructor <;> intro h
      · rw [← h, (wordEquiv X N hN).apply_symm_apply]
      · exact (wordEquiv X N hN).injective (by rw [(wordEquiv X N hN).apply_symm_apply, h])
    simp [hiff]
  · simp [hx]

/-- Color-swap permutation matrix on `wordRep X N hN`: `(S_{a,b} u)(w) = u((swap a b) ∘ w)`. -/
def colorSwapMat (X : Type*) [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N) (a b : Fin N) :
    Matrix (Fin (wordRep X N hN).dim) (Fin (wordRep X N hN).dim) ℂ :=
  Matrix.of fun i j => if wordEquiv X N hN j = ⇑(Equiv.swap a b) ∘ wordEquiv X N hN i then (1 : ℂ) else 0

lemma colorSwapMat_mul_self {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N)
    (a b : Fin N) :
    colorSwapMat X N hN a b * colorSwapMat X N hN a b = 1 := by
  ext i j
  simp only [colorSwapMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ((wordEquiv X N hN).symm (⇑(Equiv.swap a b) ∘ wordEquiv X N hN i))]
  · simp only [(wordEquiv X N hN).apply_symm_apply, ite_true, one_mul]
    have hcomp : ⇑(Equiv.swap a b) ∘ (⇑(Equiv.swap a b) ∘ wordEquiv X N hN i) = wordEquiv X N hN i := by
      ext x; simp [Function.comp_apply]
    simp only [hcomp, (wordEquiv X N hN).injective.eq_iff, eq_comm]
  · intro k _ hk
    have hne : wordEquiv X N hN k ≠ ⇑(Equiv.swap a b) ∘ wordEquiv X N hN i := fun h =>
      hk ((wordEquiv X N hN).injective (by rw [h, (wordEquiv X N hN).apply_symm_apply]))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma colorSwapMat_comm_wordRep {X : Type*} [Fintype X] [DecidableEq X] (N : ℕ) (hN : 1 ≤ N)
    (a b : Fin N) (σ : Equiv.Perm X) :
    colorSwapMat X N hN a b * (wordRep X N hN).mat σ = (wordRep X N hN).mat σ * colorSwapMat X N hN a b := by
  ext i j
  simp only [colorSwapMat, Matrix.mul_apply, Matrix.of_apply, wordRep_mat_apply]
  rw [Finset.sum_eq_single ((wordEquiv X N hN).symm (⇑(Equiv.swap a b) ∘ wordEquiv X N hN i)),
    Finset.sum_eq_single ((wordEquiv X N hN).symm (wordEquiv X N hN i ∘ ⇑σ))]
  · simp only [(wordEquiv X N hN).apply_symm_apply, ite_true, one_mul, mul_one]; rfl
  · intro k _ hk
    have hne : wordEquiv X N hN k ≠ wordEquiv X N hN i ∘ ⇑σ := fun h =>
      hk ((wordEquiv X N hN).injective (by rw [h, (wordEquiv X N hN).apply_symm_apply]))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hne : wordEquiv X N hN k ≠ ⇑(Equiv.swap a b) ∘ wordEquiv X N hN i := fun h =>
      hk ((wordEquiv X N hN).injective (by rw [h, (wordEquiv X N hN).apply_symm_apply]))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Highest-weight top-vector embedding of any `Perm X`-irrep -/

private def wtScore {N : ℕ} (g : Fin N → Fin (N + 1)) : ℕ :=
  ∑ c : Fin N, (g c).1 * (N + 1) ^ (N - 1 - c.1)

private lemma score_lt_swap {N : ℕ} (f : Fin N → Fin (N + 1)) {a b : Fin N}
    (hab : a < b) (hval : (f a).1 < (f b).1) :
    wtScore f < wtScore (f ∘ ⇑(Equiv.swap a b)) := by
  let f' : Fin N → Fin (N + 1) := f ∘ ⇑(Equiv.swap a b)
  have hab_ne : a ≠ b := ne_of_lt hab
  have hpair : ({a, b} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
  have hsplit : ∀ g : Fin N → Fin (N + 1),
      wtScore g = (g a).1 * (N + 1) ^ (N - 1 - a.1) + (g b).1 * (N + 1) ^ (N - 1 - b.1) +
        ∑ c ∈ Finset.univ \ {a, b}, (g c).1 * (N + 1) ^ (N - 1 - c.1) := fun g => by
    unfold wtScore
    rw [← Finset.sum_sdiff hpair, Finset.sum_pair hab_ne, add_comm]
  rw [hsplit f, hsplit f']
  have hrest : ∑ c ∈ Finset.univ \ {a, b}, (f c).1 * (N + 1) ^ (N - 1 - c.1) =
      ∑ c ∈ Finset.univ \ {a, b}, (f' c).1 * (N + 1) ^ (N - 1 - c.1) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hnot : c ≠ a ∧ c ≠ b := by simpa [Finset.mem_sdiff] using hc
    simp [f', Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
  rw [hrest]
  have hfa' : (f' a).1 = (f b).1 := by simp [f']
  have hfb' : (f' b).1 = (f a).1 := by simp [f']
  rw [hfa', hfb']
  have hpow_lt : (N + 1) ^ (N - 1 - b.1) < (N + 1) ^ (N - 1 - a.1) :=
    Nat.pow_lt_pow_right (by omega) (by have := a.2; have := b.2; omega)
  have hdiff : (f a).1 < (f b).1 := hval
  nlinarith

private lemma score_lt_raise {N : ℕ} (f : Fin N → Fin (N + 1)) {a b : Fin N}
    (hab : a < b) (hfa : (f a).1 + 1 < N + 1) (hfb : 1 ≤ (f b).1) :
    wtScore f < wtScore (fun c =>
      if c = a then ⟨(f a).1 + 1, hfa⟩ else if c = b then ⟨(f b).1 - 1, by have := (f b).2; omega⟩ else f c) := by
  let f' : Fin N → Fin (N + 1) := fun c =>
    if c = a then ⟨(f a).1 + 1, hfa⟩ else if c = b then ⟨(f b).1 - 1, by have := (f b).2; omega⟩ else f c
  change wtScore f < wtScore f'
  have hab_ne : a ≠ b := ne_of_lt hab
  have hpair : ({a, b} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
  have hsplit : ∀ g : Fin N → Fin (N + 1),
      wtScore g = (g a).1 * (N + 1) ^ (N - 1 - a.1) + (g b).1 * (N + 1) ^ (N - 1 - b.1) +
        ∑ c ∈ Finset.univ \ {a, b}, (g c).1 * (N + 1) ^ (N - 1 - c.1) := fun g => by
    unfold wtScore
    rw [← Finset.sum_sdiff hpair, Finset.sum_pair hab_ne, add_comm]
  rw [hsplit f, hsplit f']
  have hrest : ∑ c ∈ Finset.univ \ {a, b}, (f c).1 * (N + 1) ^ (N - 1 - c.1) =
      ∑ c ∈ Finset.univ \ {a, b}, (f' c).1 * (N + 1) ^ (N - 1 - c.1) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    have hnot : c ≠ a ∧ c ≠ b := by simpa [Finset.mem_sdiff] using hc
    simp [f', hnot.1, hnot.2]
  rw [hrest]
  have hfa' : (f' a).1 = (f a).1 + 1 := by simp [f']
  have hfb' : (f' b).1 = (f b).1 - 1 := by simp [f', Ne.symm hab_ne]
  rw [hfa', hfb']
  have hpow_lt : (N + 1) ^ (N - 1 - b.1) < (N + 1) ^ (N - 1 - a.1) :=
    Nat.pow_lt_pow_right (by omega) (by have := a.2; have := b.2; omega)
  have hsub : ((f b).1 - 1) * (N + 1) ^ (N - 1 - b.1) + (N + 1) ^ (N - 1 - b.1) =
      (f b).1 * (N + 1) ^ (N - 1 - b.1) := by
    cases hb : (f b).1 with
    | zero => omega
    | succ k => simp [Nat.add_one_mul]
  nlinarith

/-- Every irreducible `URep (Perm X)` embeds isometrically into `WeightSpace_ℂ X n nu`
as complex top vectors for some antitone weight `nu : Fin n → ℕ` with `∑ a, nu a = n`. -/
theorem exists_irrep_topVec_embed {X : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card X = n)
    {ρ : URep (Equiv.Perm X)} (hirr : URep.IsIrred ρ) :
    ∃ (nu : Fin n → ℕ) (Φ : Matrix (Fin (wordRep X n hn).dim) (Fin ρ.dim) ℂ),
      (∑ a : Fin n, nu a = n) ∧
      Antitone nu ∧
      Φᴴ * Φ = 1 ∧
      (∀ σ : Equiv.Perm X, (wordRep X n hn).mat σ * Φ = Φ * ρ.mat σ) ∧
      (∀ (i : Fin (wordRep X n hn).dim) (c : Fin ρ.dim),
        FerroPermCmp.colorCount (wordEquiv X n hn i) ≠ nu → Φ i c = 0) ∧
      (∀ a b : Fin n, a < b → T_opMat X n hn a b * Φ = 0) := by
  let eW := wordEquiv X n hn
  let Good : Finset (Fin n → Fin (n + 1)) :=
    Finset.univ.filter fun f =>
      ∃ T : Matrix (Fin (wordRep X n hn).dim) (Fin ρ.dim) ℂ,
        T ≠ 0 ∧
        (∀ σ : Equiv.Perm X, (wordRep X n hn).mat σ * T = T * ρ.mat σ) ∧
        (∀ (i : Fin (wordRep X n hn).dim) (c : Fin ρ.dim),
          FerroPermCmp.colorCount (eW i) ≠ (fun a => (f a).1) → T i c = 0)
  have hGood_ne : Good.Nonempty := by
    let eX : X ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let i0 : Fin ρ.dim := ⟨0, ρ.dim_pos⟩
    let f1 : Fin n → Fin (n + 1) := fun _ => ⟨1, by omega⟩
    let T0 : Matrix (Fin (wordRep X n hn).dim) (Fin ρ.dim) ℂ :=
      Matrix.of fun i c =>
        if h : ∃ π : Equiv.Perm X, eW i = ⇑eX ∘ ⇑π then ρ.mat (Classical.choose h) i0 c else 0
    have hbij_cc : ∀ π : Equiv.Perm X, FerroPermCmp.colorCount (⇑eX ∘ ⇑π) = fun _ => 1 := by
      intro π; funext a; unfold FerroPermCmp.colorCount
      simp only [Function.comp_apply]
      have hfilt : Finset.univ.filter (fun x : X => eX (π x) = a) = {π⁻¹ (eX.symm a)} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor <;> intro h
        · rw [← h, eX.symm_apply_apply]; simp
        · rw [h]; simp
      rw [hfilt, Finset.card_singleton]
    have hT0_eval : ∀ (π : Equiv.Perm X) (c : Fin ρ.dim),
        T0 (eW.symm (⇑eX ∘ ⇑π)) c = ρ.mat π i0 c := by
      intro π c
      have hex : ∃ τ : Equiv.Perm X, eW (eW.symm (⇑eX ∘ ⇑π)) = ⇑eX ∘ ⇑τ :=
        ⟨π, by rw [eW.apply_symm_apply]⟩
      simp only [T0, Matrix.of_apply, hex, ↓reduceDIte]
      have hspec : ⇑eX ∘ ⇑π = ⇑eX ∘ ⇑(Classical.choose hex) :=
        (eW.apply_symm_apply _).symm.trans (Classical.choose_spec hex)
      have heq : Classical.choose hex = π := by
        ext x; exact eX.injective (congr_fun hspec.symm x)
      rw [heq]
    refine ⟨f1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T0, ?_, ?_, ?_⟩⟩
    · intro h0
      have h1 := congrArg (fun M => M (eW.symm (⇑eX ∘ ⇑(1 : Equiv.Perm X))) i0) h0
      rw [hT0_eval 1 i0, ρ.map_one, Matrix.one_apply_eq, Matrix.zero_apply] at h1
      exact one_ne_zero h1
    · intro σ
      ext i c
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : ∑ k : Fin (wordRep X n hn).dim, (wordRep X n hn).mat σ i k * T0 k c =
          T0 (eW.symm (eW i ∘ ⇑σ)) c := by
        rw [Finset.sum_eq_single (eW.symm (eW i ∘ ⇑σ))]
        · rw [wordRep_mat_apply]; simp [eW]
        · intro k _ hk
          rw [wordRep_mat_apply]
          have hne : eW k ≠ eW i ∘ ⇑σ := fun h => hk (eW.injective (by rw [h, eW.apply_symm_apply]))
          simp [eW, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL]
      by_cases hex : ∃ π : Equiv.Perm X, eW i = ⇑eX ∘ ⇑π
      · obtain ⟨π, hπ⟩ := hex
        have hT_i : ∀ c', T0 i c' = ρ.mat π i0 c' := fun c' => by
          have hi : i = eW.symm (⇑eX ∘ ⇑π) := eW.injective (by rw [eW.apply_symm_apply, hπ])
          rw [hi]; exact hT0_eval π c'
        have hcomp' : eW i ∘ ⇑σ = ⇑eX ∘ ⇑(π * σ) := by
          rw [hπ]; funext x; simp [Function.comp_apply, Equiv.Perm.mul_apply]
        rw [hcomp', hT0_eval (π * σ) c, ρ.map_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c' _ => by rw [hT_i c']
      · have hnot : ¬ ∃ τ : Equiv.Perm X, eW (eW.symm (eW i ∘ ⇑σ)) = ⇑eX ∘ ⇑τ := by
          rintro ⟨τ, hτ⟩; rw [eW.apply_symm_apply] at hτ
          refine hex ⟨τ * σ⁻¹, ?_⟩
          funext x
          have h1 := congr_fun hτ (σ⁻¹ x)
          simpa [Function.comp_apply, Equiv.Perm.mul_apply] using h1
        have hT_lhs : T0 (eW.symm (eW i ∘ ⇑σ)) c = 0 := by simp only [T0, Matrix.of_apply, hnot, ↓reduceDIte]
        have hT_rhs : ∀ c', T0 i c' = 0 := fun c' => by simp only [T0, Matrix.of_apply, hex, ↓reduceDIte]
        rw [hT_lhs]
        symm
        exact Finset.sum_eq_zero fun c' _ => by rw [hT_rhs c', zero_mul]
    · intro i c hcc
      by_cases hex : ∃ π : Equiv.Perm X, eW i = ⇑eX ∘ ⇑π
      · obtain ⟨π, hπ⟩ := hex
        exfalso; apply hcc; rw [hπ, hbij_cc π]
      · simp only [T0, Matrix.of_apply, hex, ↓reduceDIte]
  obtain ⟨f_max, hf_mem, hf_max⟩ := Finset.exists_max_image Good wtScore hGood_ne
  obtain ⟨T, hT_ne, hT_int, hT_wt⟩ := (Finset.mem_filter.mp hf_mem).2
  let nu : Fin n → ℕ := fun a => (f_max a).1
  have hsum_nu : ∑ a : Fin n, nu a = n := by
    have hex : ∃ i c, T i c ≠ 0 := by
      by_contra h; push Not at h; exact hT_ne (by ext i c; exact h i c)
    obtain ⟨i, c, hic⟩ := hex
    have hcc : FerroPermCmp.colorCount (eW i) = nu := by by_contra h; exact hic (hT_wt i c h)
    have h1 := FerroPermCmp.sum_colorCount (eW i)
    rwa [hcc, hcard] at h1
  -- Rescale `T` to an isometry `Φ` using Schur's lemma
  have hTT_comm : ∀ σ : Equiv.Perm X, (Tᴴ * T) * ρ.mat σ = ρ.mat σ * (Tᴴ * T) := by
    intro σ
    have hTstar : Tᴴ * (wordRep X n hn).mat σ = ρ.mat σ * Tᴴ := by
      have h1 := congrArg Matrix.conjTranspose (hT_int σ⁻¹)
      simp only [Matrix.conjTranspose_mul, (wordRep X n hn).mat_inv, ρ.mat_inv,
        Matrix.conjTranspose_conjTranspose] at h1
      exact h1
    rw [Matrix.mul_assoc, ← hT_int σ, ← Matrix.mul_assoc, hTstar, Matrix.mul_assoc]
  obtain ⟨c0, hc0⟩ := URep.schur_end hirr (Tᴴ * T) hTT_comm
  have hhs_pos : 0 < hsNormSq T :=
    lt_of_le_of_ne (hsNormSq_nonneg T) (fun h => hT_ne ((hsNormSq_eq_zero_iff T).mp h.symm))
  have hd_pos : (0 : ℝ) < (ρ.dim : ℝ) := by exact_mod_cast ρ.dim_pos
  let r : ℝ := Real.sqrt (hsNormSq T / (ρ.dim : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hhs_pos hd_pos)
  have hc0_eq : c0 = ((r ^ 2 : ℝ) : ℂ) := by
    have htr1 : (Tᴴ * T).trace = (hsNormSq T : ℂ) := hsNormSq_eq_trace_conjTranspose_mul T
    have htr2 : (Tᴴ * T).trace = c0 * (ρ.dim : ℂ) := by rw [hc0]; simp
    have h1 : c0 = (hsNormSq T : ℂ) / (ρ.dim : ℂ) := by
      rw [← htr1, htr2, mul_div_cancel_right₀ _ (by exact_mod_cast hd_pos.ne')]
    rw [h1, Real.sq_sqrt (div_pos hhs_pos hd_pos).le, Complex.ofReal_div, Complex.ofReal_natCast]
  let Φ : Matrix (Fin (wordRep X n hn).dim) (Fin ρ.dim) ℂ := ((r⁻¹ : ℝ) : ℂ) • T
  have hΦ_orth : Φᴴ * Φ = 1 := by
    simp only [Φ, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, hc0, hc0_eq]
    have hmul : ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)) = 1 := by
      norm_cast; field_simp [hr_pos.ne']
    rw [hmul, one_smul]
  have hΦ_int : ∀ σ : Equiv.Perm X, (wordRep X n hn).mat σ * Φ = Φ * ρ.mat σ := fun σ => by
    simp only [Φ, Matrix.mul_smul, Matrix.smul_mul, hT_int σ]
  have hΦ_wt : ∀ (i : Fin (wordRep X n hn).dim) (c : Fin ρ.dim),
      FerroPermCmp.colorCount (eW i) ≠ nu → Φ i c = 0 := fun i c hcc => by
    simp [Φ, hT_wt i c hcc]
  -- Prove `Antitone nu` by color-swap maximality
  have hanti : Antitone nu := by
    intro a b hab
    by_cases heq : a = b
    · subst heq; exact le_rfl
    have hlt : a < b := lt_of_le_of_ne hab heq
    by_contra hgt
    push Not at hgt
    let f' : Fin n → Fin (n + 1) := f_max ∘ ⇑(Equiv.swap a b)
    let T' : Matrix (Fin (wordRep X n hn).dim) (Fin ρ.dim) ℂ := colorSwapMat X n hn a b * Φ
    have hT'_ne : T' ≠ 0 := by
      intro h0
      have h1 : Φ = 0 := by
        calc Φ = 1 * Φ := (Matrix.one_mul _).symm
          _ = (colorSwapMat X n hn a b * colorSwapMat X n hn a b) * Φ := by rw [colorSwapMat_mul_self]
          _ = colorSwapMat X n hn a b * T' := Matrix.mul_assoc _ _ _
          _ = 0 := by rw [h0, Matrix.mul_zero]
      have h2 := hΦ_orth; rw [h1, Matrix.mul_zero] at h2
      have h3 := congrArg (fun M : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ => M ⟨0, ρ.dim_pos⟩ ⟨0, ρ.dim_pos⟩) h2
      simp at h3
    have hT'_int : ∀ σ : Equiv.Perm X, (wordRep X n hn).mat σ * T' = T' * ρ.mat σ := fun σ => by
      dsimp only [T']
      rw [← Matrix.mul_assoc, ← colorSwapMat_comm_wordRep n hn a b σ, Matrix.mul_assoc,
        hΦ_int σ, ← Matrix.mul_assoc]
    have hT'_wt : ∀ (i : Fin (wordRep X n hn).dim) (c : Fin ρ.dim),
        FerroPermCmp.colorCount (eW i) ≠ (fun d => (f' d).1) → T' i c = 0 := by
      intro i c hcc
      dsimp only [T', colorSwapMat]
      rw [Matrix.mul_apply, Finset.sum_eq_single (eW.symm (⇑(Equiv.swap a b) ∘ eW i))]
      · simp only [Matrix.of_apply, eW, (wordEquiv X n hn).apply_symm_apply, ite_true, one_mul]
        apply hΦ_wt
        intro heq_cc
        apply hcc
        funext d
        have hd := congr_fun heq_cc (Equiv.swap a b d)
        have hcc_swap : FerroPermCmp.colorCount (⇑(Equiv.swap a b) ∘ eW i) (Equiv.swap a b d) =
            FerroPermCmp.colorCount (eW i) d := by
          unfold FerroPermCmp.colorCount; congr 1; ext x; simp [Function.comp_apply]
        rw [eW.apply_symm_apply, hcc_swap] at hd
        exact hd
      · intro k _ hk
        have hne : eW k ≠ ⇑(Equiv.swap a b) ∘ eW i := fun h => hk (eW.injective (by rw [h, eW.apply_symm_apply]))
        simp [eW, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hf'_mem : f' ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, T', hT'_ne, hT'_int, hT'_wt⟩
    have hle_sc := hf_max f' hf'_mem
    have hlt_sc : wtScore f_max < wtScore f' := score_lt_swap f_max hlt hgt
    omega
  -- Prove `T_opMat a b * Φ = 0` for all `a < b` by raising maximality
  have htop : ∀ a b : Fin n, a < b → T_opMat X n hn a b * Φ = 0 := by
    intro a b hab
    by_contra hne0
    let T' := T_opMat X n hn a b * Φ
    have hfb_pos : 1 ≤ (f_max b).1 := by
      have hex : ∃ i c, T' i c ≠ 0 := by
        by_contra h; push Not at h; exact hne0 (by ext i c; exact h i c)
      obtain ⟨i, c, hic⟩ := hex
      have hmul : T' i c = (T_opMat X n hn a b *ᵥ (fun k => Φ k c)) i := rfl
      rw [hmul, T_opMat_mulVec_apply] at hic
      have hex_x : ∃ x : X, eW i x = a ∧ Φ (eW.symm (Function.update (eW i) x b)) c ≠ 0 := by
        by_contra hall; push Not at hall
        apply hic; refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx
        · exact hall x hx
        · rfl
      obtain ⟨x, _, hΦx⟩ := hex_x
      have hcc : FerroPermCmp.colorCount (Function.update (eW i) x b) = nu := by
        by_contra hne; exact hΦx (hΦ_wt _ c (by rwa [eW.apply_symm_apply]))
      have hpos : 0 < FerroPermCmp.colorCount (Function.update (eW i) x b) b :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp⟩⟩
      have := congr_fun hcc b
      change _ = (f_max b).1 at this
      omega
    have hfa_lt : (f_max a).1 + 1 < n + 1 := by
      have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hpair := Finset.sum_le_sum_of_subset (f := nu) hsub
      rw [Finset.sum_pair (ne_of_lt hab), hsum_nu] at hpair
      change (f_max a).1 + (f_max b).1 ≤ n at hpair
      omega
    let f' : Fin n → Fin (n + 1) := fun d =>
      if d = a then ⟨(f_max a).1 + 1, hfa_lt⟩
      else if d = b then ⟨(f_max b).1 - 1, by have := (f_max b).2; omega⟩
      else f_max d
    have hT'_int : ∀ σ : Equiv.Perm X, (wordRep X n hn).mat σ * T' = T' * ρ.mat σ := fun σ => by
      dsimp only [T']
      rw [← Matrix.mul_assoc, ← T_opMat_comm_wordRep n hn a b σ, Matrix.mul_assoc,
        hΦ_int σ, ← Matrix.mul_assoc]
    have hT'_wt : ∀ (i : Fin (wordRep X n hn).dim) (c : Fin ρ.dim),
        FerroPermCmp.colorCount (eW i) ≠ (fun d => (f' d).1) → T' i c = 0 := by
      intro i c hcc
      change (T_opMat X n hn a b *ᵥ (fun k => Φ k c)) i = 0
      rw [T_opMat_mulVec_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · change eW i x = a at hx
        apply hΦ_wt
        rw [eW.apply_symm_apply]
        intro hupd
        apply hcc
        funext d
        have hrel : ∀ d : Fin n, FerroPermCmp.colorCount (Function.update (eW i) x b) d =
            if d = b then FerroPermCmp.colorCount (eW i) b + 1
            else if d = a then FerroPermCmp.colorCount (eW i) a - 1
            else FerroPermCmp.colorCount (eW i) d := by
          intro d; unfold FerroPermCmp.colorCount
          have hne_ab : a ≠ b := ne_of_lt hab
          by_cases hdb : d = b
          · subst hdb
            have hne_x : eW i x ≠ d := by rw [hx]; exact hne_ab
            simp only [ite_true]
            have hfilt : Finset.univ.filter (fun y : X => Function.update (eW i) x d y = d) =
                insert x (Finset.univ.filter fun y : X => eW i y = d) := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hyx : y = x
              · subst hyx; simp
              · simp [hyx]
            rw [hfilt, Finset.card_insert_of_notMem (by simp [hne_x])]
          · by_cases hda : d = a
            · subst hda
              simp only [hdb, ite_false, ite_true]
              have hfilt : Finset.univ.filter (fun y : X => Function.update (eW i) x b y = d) =
                  (Finset.univ.filter fun y : X => eW i y = d).erase x := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                by_cases hyx : y = x
                · subst hyx; simp [Ne.symm hdb]
                · simp [hyx]
              rw [hfilt, Finset.card_erase_of_mem (by simp [hx])]
            · simp only [hdb, hda, ite_false]
              congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hyx : y = x
              · subst hyx; simp [Ne.symm hdb, hx, Ne.symm hda]
              · simp [Function.update_of_ne hyx]
        have hd_eq := congr_fun hupd d
        rw [hrel d] at hd_eq
        have hne_ab : a ≠ b := ne_of_lt hab
        have hpos_a : 1 ≤ FerroPermCmp.colorCount (eW i) a :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        by_cases hda : d = a
        · subst hda
          have h1 : FerroPermCmp.colorCount (eW i) d - 1 = nu d := by
            simpa [hne_ab] using hd_eq
          have h2 : (f' d).1 = (f_max d).1 + 1 := by simp [f']
          rw [h2]; change _ = (f_max d).1 at h1; omega
        · by_cases hdb : d = b
          · subst hdb
            have h1 : FerroPermCmp.colorCount (eW i) d + 1 = nu d := by
              simpa using hd_eq
            have h2 : (f' d).1 = (f_max d).1 - 1 := by simp [f', hda]
            rw [h2]; change _ = (f_max d).1 at h1; omega
          · have h1 : FerroPermCmp.colorCount (eW i) d = nu d := by
              simpa [hda, hdb] using hd_eq
            have h2 : (f' d).1 = (f_max d).1 := by simp [f', hda, hdb]
            rw [h2]; exact h1
      · rfl
    have hf'_mem : f' ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, T', hne0, hT'_int, hT'_wt⟩
    have hle_sc := hf_max f' hf'_mem
    have hlt_sc : wtScore f_max < wtScore f' := score_lt_raise f_max hab hfa_lt hfb_pos
    omega
  exact ⟨nu, Φ, hsum_nu, hanti, hΦ_orth, hΦ_int, hΦ_wt, htop⟩

/-! ### Corollaries: real top-vector extraction, VPerm membership, and End_J(ρ) bound -/

/-- From a complex `Φ`-embedding and low-energy condition `0 < eigCount H_ρ thresh`,
extract a nonzero real `FerroPermCmp.IsTopVec X n w nu` with energy `≤ thresh * ‖w‖^2`. -/
lemma irrep_lowEnergy_exists_real_topVec {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι]
    {n : ℕ} (hn : 1 ≤ n) (edge : ι → X × X)
    {ρ : URep (Equiv.Perm X)} {nu : Fin n → ℕ}
    (Φ : Matrix (Fin (wordRep X n hn).dim) (Fin ρ.dim) ℂ)
    (hΦ_orth : Φᴴ * Φ = 1)
    (hΦ_int : ∀ σ : Equiv.Perm X, (wordRep X n hn).mat σ * Φ = Φ * ρ.mat σ)
    (hΦ_wt : ∀ (i : Fin (wordRep X n hn).dim) (c : Fin ρ.dim),
      FerroPermCmp.colorCount (wordEquiv X n hn i) ≠ nu → Φ i c = 0)
    (hΦ_top : ∀ a b : Fin n, a < b → T_opMat X n hn a b * Φ = 0)
    {thresh : ℝ}
    (hpos : 0 < eigCount (URep.evalAlg_isHermitian ρ (graphLapAlg_symm edge)) thresh) :
    ∃ w : FerroPermCmp.ESpace (FerroPermCmp.Word X n),
      w ≠ 0 ∧ FerroPermCmp.IsTopVec X n w nu ∧
      (∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X n) (edge e).1 (edge e).2 w.ofLp) ≤
        thresh * ‖w‖ ^ 2 := by
  obtain ⟨v, hv_ne, hv_le⟩ := (eigCount_pos_iff_exists_vec _ thresh).mp hpos
  let u : EuclideanSpace ℂ (Fin (wordRep X n hn).dim) := WithLp.toLp 2 (Φ *ᵥ v.ofLp)
  have hu_norm : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
    have hnorm : ∀ {d : ℕ} (x : EuclideanSpace ℂ (Fin d)), ‖x‖ ^ 2 = (star x.ofLp ⬝ᵥ x.ofLp).re := by
      intro d x
      have h1 : inner ℂ x x = star x.ofLp ⬝ᵥ x.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [← h1, inner_self_eq_norm_sq_to_K]
      change ‖x‖ ^ 2 = ((‖x‖ : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm u, hnorm v]
    change (star (Φ *ᵥ v.ofLp) ⬝ᵥ (Φ *ᵥ v.ofLp)).re = _
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hΦ_orth, Matrix.vecMul_one]
  have hu_quad : (star u.ofLp ⬝ᵥ (URep.evalAlg (wordRep X n hn) (graphLapAlg edge) *ᵥ u.ofLp)).re =
      (star v.ofLp ⬝ᵥ (URep.evalAlg ρ (graphLapAlg edge) *ᵥ v.ofLp)).re := by
    congr 1
    change star (Φ *ᵥ v.ofLp) ⬝ᵥ (URep.evalAlg (wordRep X n hn) (graphLapAlg edge) *ᵥ (Φ *ᵥ v.ofLp)) = _
    have hint : URep.evalAlg (wordRep X n hn) (graphLapAlg edge) * Φ = Φ * URep.evalAlg ρ (graphLapAlg edge) := by
      unfold URep.evalAlg
      rw [Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by rw [Matrix.smul_mul, Matrix.mul_smul, hΦ_int σ]
    rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, hint, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hΦ_orth, Matrix.vecMul_one]
  have hu_wt : ∀ i : Fin (wordRep X n hn).dim,
      FerroPermCmp.colorCount (wordEquiv X n hn i) ≠ nu → u.ofLp i = 0 := fun i hcc => by
    change ∑ c : Fin ρ.dim, Φ i c * v.ofLp c = 0
    exact Finset.sum_eq_zero fun c _ => by rw [hΦ_wt i c hcc, zero_mul]
  have hu_top : ∀ a b : Fin n, a < b → T_opMat X n hn a b *ᵥ u.ofLp = 0 := fun a b hab => by
    change T_opMat X n hn a b *ᵥ (Φ *ᵥ v.ofLp) = 0
    rw [Matrix.mulVec_mulVec, hΦ_top a b hab, Matrix.zero_mulVec]
  let wR := reWordVec hn u
  let wI := imWordVec hn u
  have hwR_top : FerroPermCmp.IsTopVec X n wR nu := by
    refine ⟨fun w hw => ?_, fun a b hab => ?_⟩
    · simp only [wR, reWordVec, FerroPermCmp.toE, WithLp.ofLp_toLp]
      rw [hu_wt _ (by rwa [(wordEquiv X n hn).apply_symm_apply]), Complex.zero_re]
    · ext w
      rw [FerroPermCmp.T_op_apply]
      have h0 := congrArg (fun f : Fin (wordRep X n hn).dim → ℂ => (f ((wordEquiv X n hn).symm w)).re)
        (hu_top a b hab)
      rw [T_opMat_mulVec_apply, (wordEquiv X n hn).apply_symm_apply] at h0
      simp only [Complex.re_sum, Pi.zero_apply, Complex.zero_re] at h0
      change _ = (0 : ℝ)
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp [wR, reWordVec, FerroPermCmp.toE]
  have hwI_top : FerroPermCmp.IsTopVec X n wI nu := by
    refine ⟨fun w hw => ?_, fun a b hab => ?_⟩
    · simp only [wI, imWordVec, FerroPermCmp.toE, WithLp.ofLp_toLp]
      rw [hu_wt _ (by rwa [(wordEquiv X n hn).apply_symm_apply]), Complex.zero_im]
    · ext w
      rw [FerroPermCmp.T_op_apply]
      have h0 := congrArg (fun f : Fin (wordRep X n hn).dim → ℂ => (f ((wordEquiv X n hn).symm w)).im)
        (hu_top a b hab)
      rw [T_opMat_mulVec_apply, (wordEquiv X n hn).apply_symm_apply] at h0
      simp only [Complex.im_sum, Pi.zero_apply, Complex.zero_im] at h0
      change _ = (0 : ℝ)
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp [wI, imWordVec, FerroPermCmp.toE]
  have hsum_le :
      (∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X n) (edge e).1 (edge e).2 wR.ofLp) +
      (∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X n) (edge e).1 (edge e).2 wI.ofLp) ≤
      thresh * (‖wR‖ ^ 2 + ‖wI‖ ^ 2) := by
    rw [← wordRep_graphLapAlg_quad_eq_re_add_im hn edge u, ← norm_sq_eq_re_add_im hn u,
      hu_quad, hu_norm]
    exact hv_le
  have hne_both : wR ≠ 0 ∨ wI ≠ 0 := by
    by_contra hall; push Not at hall
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have h0 : ‖u‖ ^ 2 = ‖wR‖ ^ 2 + ‖wI‖ ^ 2 := norm_sq_eq_re_add_im hn u
    rw [hu_norm, hall.1, hall.2, norm_zero, zero_pow (by norm_num), add_zero] at h0
    linarith
  by_cases h1 : wR ≠ 0 ∧ (∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X n) (edge e).1 (edge e).2 wR.ofLp) ≤ thresh * ‖wR‖ ^ 2
  · exact ⟨wR, h1.1, hwR_top, h1.2⟩
  · refine ⟨wI, ?_, hwI_top, ?_⟩
    · by_contra hI0
      have hR_ne : wR ≠ 0 := hne_both.resolve_right (not_not.mpr hI0)
      have hI_E : ∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X n) (edge e).1 (edge e).2 wI.ofLp = 0 := by
        rw [hI0]; refine Finset.sum_eq_zero fun _ _ => ?_
        unfold FerroPermCmp.hForm; simp
      rw [hI_E, hI0, norm_zero, zero_pow (by norm_num), add_zero, add_zero] at hsum_le
      exact h1 ⟨hR_ne, hsum_le⟩
    · by_cases hR0 : wR = 0
      · have hR_E : ∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X n) (edge e).1 (edge e).2 wR.ofLp = 0 := by
          rw [hR0]; refine Finset.sum_eq_zero fun _ _ => ?_
          unfold FerroPermCmp.hForm; simp
        rw [hR_E, hR0, norm_zero, zero_pow (by norm_num), zero_add, zero_add] at hsum_le
        exact hsum_le
      · have hR_gt : thresh * ‖wR‖ ^ 2 <
            ∑ e : ι, FerroPermCmp.hForm (FerroPermCmp.wordAction X n) (edge e).1 (edge e).2 wR.ofLp := by
          by_contra hle; push Not at hle; exact h1 ⟨hR0, hle⟩
        linarith

/-- Any matrix entry real part of an irrep embedded in `WeightSpace_ℂ (X l) (V l) nu`
belongs to `VPerm l k` whenever `V l - nu 0 ≤ k`. -/
theorem irrep_matEntry_re_mem_VPerm {l k : ℕ}
    {ρ : URep (Equiv.Perm (X l))} {nu : Fin (V l) → ℕ}
    (Φ : Matrix (Fin (wordRep (X l) (V l) (V_pos l)).dim) (Fin ρ.dim) ℂ)
    (hΦ_orth : Φᴴ * Φ = 1)
    (hΦ_int : ∀ σ : Equiv.Perm (X l), (wordRep (X l) (V l) (V_pos l)).mat σ * Φ = Φ * ρ.mat σ)
    (hΦ_wt : ∀ (i : Fin (wordRep (X l) (V l) (V_pos l)).dim) (c : Fin ρ.dim),
      FerroPermCmp.colorCount (wordEquiv (X l) (V l) (V_pos l) i) ≠ nu → Φ i c = 0)
    (hdeg : V l - nu ⟨0, V_pos l⟩ ≤ k)
    (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    (fun π : Equiv.Perm (X l) => (URep.matEntry ρ A π).re) ∈ VPerm l k := by
  let eW := wordEquiv (X l) (V l) (V_pos l)
  let M : Matrix (Fin (wordRep (X l) (V l) (V_pos l)).dim) (Fin (wordRep (X l) (V l) (V_pos l)).dim) ℂ :=
    ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) • (Φ * A * Φᴴ)
  have hexpand : ∀ π : Equiv.Perm (X l),
      (URep.matEntry ρ A π).re =
        ∑ i : Fin (wordRep (X l) (V l) (V_pos l)).dim,
        ∑ j : Fin (wordRep (X l) (V l) (V_pos l)).dim,
          (M i j).re * (if eW j = eW i ∘ ⇑π then (1 : ℝ) else 0) := by
    intro π
    have htr : URep.matEntry ρ A π = (M * (wordRep (X l) (V l) (V_pos l)).mat π⁻¹).trace := by
      unfold URep.matEntry
      have hρinv : (ρ.mat π)ᴴ = Φᴴ * (wordRep (X l) (V l) (V_pos l)).mat π⁻¹ * Φ := by
        rw [← ρ.mat_inv, ← Matrix.one_mul (ρ.mat π⁻¹), ← hΦ_orth, Matrix.mul_assoc,
          ← hΦ_int π⁻¹, ← Matrix.mul_assoc]
      have hcy : (A * (Φᴴ * (wordRep (X l) (V l) (V_pos l)).mat π⁻¹ * Φ)).trace =
          (Φ * A * Φᴴ * (wordRep (X l) (V l) (V_pos l)).mat π⁻¹).trace := by
        calc (A * (Φᴴ * (wordRep (X l) (V l) (V_pos l)).mat π⁻¹ * Φ)).trace
            = ((A * (Φᴴ * (wordRep (X l) (V l) (V_pos l)).mat π⁻¹)) * Φ).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Φ * (A * (Φᴴ * (wordRep (X l) (V l) (V_pos l)).mat π⁻¹))).trace :=
                Matrix.trace_mul_comm _ _
          _ = (Φ * A * Φᴴ * (wordRep (X l) (V l) (V_pos l)).mat π⁻¹).trace := by
                simp only [Matrix.mul_assoc]
      rw [hρinv, hcy]
      simp only [M, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [wordRep_mat_apply]
    have hiff : (eW i = eW j ∘ ⇑π⁻¹) ↔ (eW j = eW i ∘ ⇑π) := by
      constructor <;> intro h <;> funext x
      · have hx := congr_fun h (π x); simpa [Function.comp_apply] using hx.symm
      · have hx := congr_fun h (π⁻¹ x); simpa [Function.comp_apply] using hx.symm
    change (M i j * if eW i = eW j ∘ ⇑π⁻¹ then (1 : ℂ) else 0).re =
      (M i j).re * if eW j = eW i ∘ ⇑π then (1 : ℝ) else 0
    by_cases h : eW j = eW i ∘ ⇑π
    · have h' : eW i = eW j ∘ ⇑π⁻¹ := hiff.mpr h
      rw [if_pos h', if_pos h, mul_one, mul_one]
    · have h' : eW i ≠ eW j ∘ ⇑π⁻¹ := fun h1 => h (hiff.mp h1)
      rw [if_neg h', if_neg h, mul_zero, Complex.zero_re, mul_zero]
  have hfun_eq : (fun π : Equiv.Perm (X l) => (URep.matEntry ρ A π).re) =
      ∑ i : Fin (wordRep (X l) (V l) (V_pos l)).dim,
      ∑ j : Fin (wordRep (X l) (V l) (V_pos l)).dim,
        (M i j).re • (fun π : Equiv.Perm (X l) => if eW j = eW i ∘ ⇑π then (1 : ℝ) else 0) := by
    funext π; rw [hexpand π]; simp [Finset.sum_apply]
  rw [hfun_eq]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  by_cases hcc : FerroPermCmp.colorCount (eW i) = nu ∧ FerroPermCmp.colorCount (eW j) = nu
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    let z0 : Fin (V l) := ⟨0, V_pos l⟩
    let S : Finset (X l) := Finset.univ.filter fun y : X l => eW j y ≠ z0
    have hScard : S.card ≤ k := by
      have hcompl : S.card + FerroPermCmp.colorCount (eW j) z0 = V l := by
        unfold FerroPermCmp.colorCount
        have hdisj : Disjoint S (Finset.univ.filter fun y : X l => eW j y = z0) :=
          Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
        have hunion : S ∪ (Finset.univ.filter fun y : X l => eW j y = z0) = Finset.univ := by
          ext y; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_X l]
      have hnu0 : FerroPermCmp.colorCount (eW j) z0 = nu ⟨0, V_pos l⟩ := congr_fun hcc.2 z0
      omega
    refine ⟨S, hScard, fun π₁ π₂ hagree => ?_⟩
    have himp : ∀ (τ₁ τ₂ : Equiv.Perm (X l)), (∀ y ∈ S, τ₁ y = τ₂ y) →
        eW j = eW i ∘ ⇑τ₁ → eW j = eW i ∘ ⇑τ₂ := by
      intro τ₁ τ₂ hag heq1
      let T : Finset (X l) := Finset.univ.filter fun x : X l => eW i x ≠ z0
      have hTcard : T.card = S.card := by
        have h1 : T.card + FerroPermCmp.colorCount (eW i) z0 = V l := by
          unfold FerroPermCmp.colorCount
          have hdisj : Disjoint T (Finset.univ.filter fun y : X l => eW i y = z0) :=
            Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
          have hunion : T ∪ (Finset.univ.filter fun y : X l => eW i y = z0) = Finset.univ := by
            ext y; simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_X l]
        have h2 : S.card + FerroPermCmp.colorCount (eW j) z0 = V l := by
          unfold FerroPermCmp.colorCount
          have hdisj : Disjoint S (Finset.univ.filter fun y : X l => eW j y = z0) :=
            Finset.disjoint_filter.mpr fun _ _ hne heq => hne heq
          have hunion : S ∪ (Finset.univ.filter fun y : X l => eW j y = z0) = Finset.univ := by
            ext y; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_X l]
        have hci : FerroPermCmp.colorCount (eW i) z0 = nu z0 := congr_fun hcc.1 z0
        have hcj : FerroPermCmp.colorCount (eW j) z0 = nu z0 := congr_fun hcc.2 z0
        omega
      have himg_sub : S.image (⇑τ₁) ⊆ T := by
        intro x hx
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hx
        have hy_ne : eW j y ≠ z0 := (Finset.mem_filter.mp hyS).2
        have heq_y : eW i (τ₁ y) = eW j y := (congr_fun heq1 y).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq_y]; exact hy_ne⟩
      have himg_eq : S.image (⇑τ₁) = T :=
        Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injective S τ₁.injective, hTcard])
      have himg_eq2 : S.image (⇑τ₂) = T := by
        rw [← himg_eq]
        exact Finset.image_congr fun y hy => (hag y hy).symm
      funext y
      by_cases hyS : y ∈ S
      · simp only [Function.comp_apply, ← hag y hyS]
        exact congr_fun heq1 y
      · have hy0 : eW j y = z0 := by
          by_contra hne; exact hyS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        have hnotT : τ₂ y ∉ T := by
          rw [← himg_eq2, Finset.mem_image]
          rintro ⟨y', hy'S, hy'eq⟩
          exact hyS ((τ₂.injective hy'eq) ▸ hy'S)
        have hi0 : eW i (τ₂ y) = z0 := by
          by_contra hne; exact hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp only [Function.comp_apply, hy0, hi0]
    have hiff : eW j = eW i ∘ ⇑π₁ ↔ eW j = eW i ∘ ⇑π₂ :=
      ⟨himp π₁ π₂ hagree, himp π₂ π₁ (fun y hy => (hagree y hy).symm)⟩
    simp [hiff]
  · have hM0 : M i j = 0 := by
      simp only [M, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hzero : ∑ b : Fin ρ.dim, (∑ a : Fin ρ.dim, Φ i a * A a b) * star (Φ j b) = 0 := by
        by_cases h1 : FerroPermCmp.colorCount (eW i) = nu
        · have h2 : FerroPermCmp.colorCount (eW j) ≠ nu := fun h2 => hcc ⟨h1, h2⟩
          refine Finset.sum_eq_zero fun b _ => by rw [hΦ_wt j b h2, star_zero, mul_zero]
        · refine Finset.sum_eq_zero fun b _ => ?_
          have hinner : ∑ a : Fin ρ.dim, Φ i a * A a b = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [hΦ_wt i a h1, zero_mul]
          rw [hinner, zero_mul]
      rw [hzero, mul_zero]
    rw [hM0, Complex.zero_re, zero_smul]
    exact Submodule.zero_mem _

/-! ### Partition subgroup and `End_J(ρ)` dimension bound -/

/-- Subgroup of `Perm X` preserving every block of a partition `P : X → Fin q`. -/
def partSubgroup {X : Type*} {q : ℕ} (P : X → Fin q) : Subgroup (Equiv.Perm X) where
  carrier := {σ | ∀ x : X, P (σ x) = P x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {_ b} h1 h2 x => (h1 (b x)).trans (h2 x)
  inv_mem' := fun {σ} h x => by
    have := h (σ⁻¹ x); simpa using this.symm

/-- Dimension of `End_{partSubgroup P}(ρ)` is bounded by `(tabSet P nu).card` whenever
`ρ` embeds isometrically into `WeightSpace_ℂ X n nu`. -/
theorem finrank_end_partSubgroup_le_tabCard {X : Type*} [Fintype X] [DecidableEq X]
    {q n : ℕ} (hn : 1 ≤ n) (P : X → Fin q)
    {ρ : URep (Equiv.Perm X)} {nu : Fin n → ℕ}
    (Φ : Matrix (Fin (wordRep X n hn).dim) (Fin ρ.dim) ℂ)
    (hΦ_orth : Φᴴ * Φ = 1)
    (hΦ_int : ∀ σ : Equiv.Perm X, (wordRep X n hn).mat σ * Φ = Φ * ρ.mat σ)
    (hΦ_wt : ∀ (i : Fin (wordRep X n hn).dim) (c : Fin ρ.dim),
      FerroPermCmp.colorCount (wordEquiv X n hn i) ≠ nu → Φ i c = 0) :
    Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) ≤ (tabSet P nu).card := by
  let eW := wordEquiv X n hn
  let J := partSubgroup P
  have htab_perm : ∀ (w₁ w₂ w₁' w₂' : FerroPermCmp.Word X n),
      wordTab P w₁ w₂ = wordTab P w₁' w₂' →
      ∃ σ : J, w₁' = w₁ ∘ ⇑σ.1 ∧ w₂' = w₂ ∘ ⇑σ.1 := by
    intro w₁ w₂ w₁' w₂' htab
    have heqv : ∀ u : Fin q × Fin n × Fin n,
        {x : X // P x = u.1 ∧ w₁' x = u.2.1 ∧ w₂' x = u.2.2} ≃
        {x : X // P x = u.1 ∧ w₁ x = u.2.1 ∧ w₂ x = u.2.2} := fun u =>
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact (congr_fun htab u).symm)
    let f : X → X := fun x => (heqv (P x, w₁' x, w₂' x) ⟨x, rfl, rfl, rfl⟩).1
    let g : X → X := fun y => ((heqv (P y, w₁ y, w₂ y)).symm ⟨y, rfl, rfl, rfl⟩).1
    have hf_spec : ∀ x : X, P (f x) = P x ∧ w₁ (f x) = w₁' x ∧ w₂ (f x) = w₂' x :=
      fun x => (heqv (P x, w₁' x, w₂' x) ⟨x, rfl, rfl, rfl⟩).2
    have hg_spec : ∀ y : X, P (g y) = P y ∧ w₁' (g y) = w₁ y ∧ w₂' (g y) = w₂ y :=
      fun y => ((heqv (P y, w₁ y, w₂ y)).symm ⟨y, rfl, rfl, rfl⟩).2
    have hfg : ∀ x : X, g (f x) = x := by
      intro x
      have hsp := hf_spec x
      let u : Fin q × Fin n × Fin n := (P x, w₁' x, w₂' x)
      have hu : (P (f x), w₁ (f x), w₂ (f x)) = u := Prod.ext hsp.1 (Prod.ext hsp.2.1 hsp.2.2)
      have hcast : ∀ (u₁ u₂ : Fin q × Fin n × Fin n) (he : u₁ = u₂)
          (p : {y : X // P y = u₁.1 ∧ w₁ y = u₁.2.1 ∧ w₂ y = u₁.2.2}),
          ((heqv u₁).symm p).1 = ((heqv u₂).symm ⟨p.1, he ▸ p.2⟩).1 := by
        rintro u₁ _ rfl p; rfl
      change ((heqv (P (f x), w₁ (f x), w₂ (f x))).symm ⟨f x, rfl, rfl, rfl⟩).1 = x
      rw [hcast _ u hu]
      exact congr_arg Subtype.val ((heqv u).symm_apply_apply ⟨x, rfl, rfl, rfl⟩)
    have hgf : ∀ y : X, f (g y) = y := by
      intro y
      have hsp := hg_spec y
      let u : Fin q × Fin n × Fin n := (P y, w₁ y, w₂ y)
      have hu : (P (g y), w₁' (g y), w₂' (g y)) = u := Prod.ext hsp.1 (Prod.ext hsp.2.1 hsp.2.2)
      have hcast : ∀ (u₁ u₂ : Fin q × Fin n × Fin n) (he : u₁ = u₂)
          (p : {x : X // P x = u₁.1 ∧ w₁' x = u₁.2.1 ∧ w₂' x = u₁.2.2}),
          (heqv u₁ p).1 = (heqv u₂ ⟨p.1, he ▸ p.2⟩).1 := by
        rintro u₁ _ rfl p; rfl
      change (heqv (P (g y), w₁' (g y), w₂' (g y)) ⟨g y, rfl, rfl, rfl⟩).1 = y
      rw [hcast _ u hu]
      exact congr_arg Subtype.val ((heqv u).apply_symm_apply ⟨y, rfl, rfl, rfl⟩)
    let σ : Equiv.Perm X := ⟨f, g, hfg, hgf⟩
    refine ⟨⟨σ, fun x => (hf_spec x).1⟩, funext fun x => (hf_spec x).2.1.symm,
      funext fun x => (hf_spec x).2.2.symm⟩
  -- Representative pair of words for each `t ∈ tabSet P nu`
  have hrep_ex : ∀ t : {t // t ∈ tabSet P nu},
      ∃ p : FerroPermCmp.Word X n × FerroPermCmp.Word X n,
        FerroPermCmp.colorCount p.1 = nu ∧ FerroPermCmp.colorCount p.2 = nu ∧
        wordTab P p.1 p.2 = t.1 := by
    intro ⟨t, ht⟩
    obtain ⟨p, hp, hpt⟩ := Finset.mem_image.mp ht
    exact ⟨p, (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2, hpt⟩
  let rep : {t // t ∈ tabSet P nu} → FerroPermCmp.Word X n × FerroPermCmp.Word X n :=
    fun t => Classical.choose (hrep_ex t)
  have hrep_spec : ∀ t : {t // t ∈ tabSet P nu},
      FerroPermCmp.colorCount (rep t).1 = nu ∧ FerroPermCmp.colorCount (rep t).2 = nu ∧
      wordTab P (rep t).1 (rep t).2 = t.1 :=
    fun t => Classical.choose_spec (hrep_ex t)
  -- Define injective linear map `ψ : End_J(ρ) → ({t // t ∈ tabSet P nu} → ℂ)`
  let ψ : URep.EndRep (ρ.restrict J) →ₗ[ℂ] ({t // t ∈ tabSet P nu} → ℂ) :=
    { toFun := fun T t => (Φ * T.1 * Φᴴ) (eW.symm (rep t).1) (eW.symm (rep t).2)
      map_add' := fun T₁ T₂ => funext fun t => by
        simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c T => funext fun t => by
        simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro ⟨T, hT⟩ hψ0
    apply Subtype.ext
    change T = 0
    let M : Matrix (Fin (wordRep X n hn).dim) (Fin (wordRep X n hn).dim) ℂ := Φ * T * Φᴴ
    have hM_comm : ∀ σ : J, (wordRep X n hn).mat σ.1 * M = M * (wordRep X n hn).mat σ.1 := by
      intro σ
      have hstar : Φᴴ * (wordRep X n hn).mat σ.1 = ρ.mat σ.1 * Φᴴ := by
        have h1 := congrArg Matrix.conjTranspose (hΦ_int σ.1⁻¹)
        simp only [Matrix.conjTranspose_mul, (wordRep X n hn).mat_inv, ρ.mat_inv,
          Matrix.conjTranspose_conjTranspose] at h1
        exact h1
      calc (wordRep X n hn).mat σ.1 * (Φ * T * Φᴴ)
          = ((wordRep X n hn).mat σ.1 * Φ) * T * Φᴴ := by simp only [Matrix.mul_assoc]
        _ = Φ * (ρ.mat σ.1 * T) * Φᴴ := by rw [hΦ_int σ.1]; simp only [Matrix.mul_assoc]
        _ = Φ * (T * ρ.mat σ.1) * Φᴴ := by rw [← hT σ]
        _ = Φ * T * (ρ.mat σ.1 * Φᴴ) := by simp only [Matrix.mul_assoc]
        _ = (Φ * T * Φᴴ) * (wordRep X n hn).mat σ.1 := by rw [← hstar]; simp only [Matrix.mul_assoc]
    have hM_inv : ∀ (σ : J) (w₁ w₂ : FerroPermCmp.Word X n),
        M (eW.symm (w₁ ∘ ⇑σ.1)) (eW.symm (w₂ ∘ ⇑σ.1)) = M (eW.symm w₁) (eW.symm w₂) := by
      intro σ w₁ w₂
      have h1 := congrArg (fun N => N (eW.symm w₁) (eW.symm (w₂ ∘ ⇑σ.1))) (hM_comm σ)
      have hL : ((wordRep X n hn).mat σ.1 * M) (eW.symm w₁) (eW.symm (w₂ ∘ ⇑σ.1)) =
          M (eW.symm (w₁ ∘ ⇑σ.1)) (eW.symm (w₂ ∘ ⇑σ.1)) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (eW.symm (w₁ ∘ ⇑σ.1))]
        · rw [wordRep_mat_apply]; simp [eW]
        · intro k _ hk
          rw [wordRep_mat_apply]
          have hne : eW k ≠ w₁ ∘ ⇑σ.1 := fun h => hk (eW.injective (by rw [h, eW.apply_symm_apply]))
          simp [eW, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : (M * (wordRep X n hn).mat σ.1) (eW.symm w₁) (eW.symm (w₂ ∘ ⇑σ.1)) =
          M (eW.symm w₁) (eW.symm w₂) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (eW.symm w₂)]
        · rw [wordRep_mat_apply]; simp [eW]
        · intro k _ hk
          rw [wordRep_mat_apply]
          have hne : w₂ ∘ ⇑σ.1 ≠ eW k ∘ ⇑σ.1 := fun h => hk (eW.injective (by
            rw [eW.apply_symm_apply]; funext x
            have hx := congr_fun h (σ.1⁻¹ x); simpa [Function.comp_apply] using hx.symm))
          simp [eW, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at h1; exact h1
    have hM0 : M = 0 := by
      ext i j
      by_cases hcc : FerroPermCmp.colorCount (eW i) = nu ∧ FerroPermCmp.colorCount (eW j) = nu
      · have ht_mem : wordTab P (eW i) (eW j) ∈ tabSet P nu := by
          unfold tabSet
          rw [Finset.mem_image]
          refine ⟨(eW i, eW j), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcc
        let t : {t // t ∈ tabSet P nu} := ⟨wordTab P (eW i) (eW j), ht_mem⟩
        obtain ⟨σ, hσ1, hσ2⟩ := htab_perm (rep t).1 (rep t).2 (eW i) (eW j) (hrep_spec t).2.2
        have hi : i = eW.symm ((rep t).1 ∘ ⇑σ.1) := eW.injective (by rw [eW.apply_symm_apply, hσ1])
        have hj : j = eW.symm ((rep t).2 ∘ ⇑σ.1) := eW.injective (by rw [eW.apply_symm_apply, hσ2])
        rw [hi, hj, hM_inv σ (rep t).1 (rep t).2]
        exact congr_fun hψ0 t
      · simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply]
        by_cases h1 : FerroPermCmp.colorCount (eW i) = nu
        · have h2 : FerroPermCmp.colorCount (eW j) ≠ nu := fun h2 => hcc ⟨h1, h2⟩
          exact Finset.sum_eq_zero fun b _ => by rw [hΦ_wt j b h2, star_zero, mul_zero]
        · refine Finset.sum_eq_zero fun b _ => ?_
          have hin : ∑ a : Fin ρ.dim, Φ i a * T a b = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [hΦ_wt i a h1, zero_mul]
          rw [hin, zero_mul]
    calc T = 1 * T * 1 := by simp
      _ = (Φᴴ * Φ) * T * (Φᴴ * Φ) := by rw [hΦ_orth]
      _ = Φᴴ * M * Φ := by simp only [M, Matrix.mul_assoc]
      _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
  have hle := LinearMap.finrank_le_finrank_of_injective hψ_inj
  simpa [Fintype.card_coe] using hle

/-- Combined `(Fn2)` bound for any irrep of `Perm (BoxPt s0 s1 s2)` with an eigenvalue `≤ s / r^2`. -/
theorem irrep_openBox_lowEnergy_end_bound {s0 s1 s2 q : ℕ}
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hq : 1 ≤ q)
    (P : FerroPermCmp.BoxPt s0 s1 s2 → Fin q)
    {ρ : URep (Equiv.Perm (FerroPermCmp.BoxPt s0 s1 s2))} (hirr : URep.IsIrred ρ)
    {s : ℝ} (hs : 0 ≤ s)
    (hpos : 0 < eigCount (URep.evalAlg_isHermitian ρ (openBoxLapAlg_symm s0 s1 s2))
      (s / ((boxSide s0 s1 s2 : ℝ) ^ 2))) :
    (Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) : ℝ) ≤
      Real.exp ((20 * (q : ℝ) + 768 * (Real.log (2402 * (q : ℝ)) + 1)) *
        (1 + s) ^ ((3 : ℝ) / 4) * Real.log (2 + s)) := by
  let N := s0 * s1 * s2
  have hN1 : 1 ≤ N := Nat.mul_pos (Nat.mul_pos hs0 hs1) hs2
  have hcard : Fintype.card (FerroPermCmp.BoxPt s0 s1 s2) = N := by
    simp [FerroPermCmp.BoxPt, N, mul_assoc]
  obtain ⟨nu, Φ, _, hanti, hΦ_orth, hΦ_int, hΦ_wt, hΦ_top⟩ :=
    exists_irrep_topVec_embed hN1 hcard hirr
  obtain ⟨w, hw_ne, hw_top, hw_E⟩ :=
    irrep_lowEnergy_exists_real_topVec hN1 (boxEdgeEnds (s0 := s0) (s1 := s1) (s2 := s2))
      Φ hΦ_orth hΦ_int hΦ_wt hΦ_top hpos
  have hgw : GoodWeight s nu :=
    openBox_topVec_goodWeight hs0 hs1 hs2 hw_top hw_ne hanti hs hw_E
  have hfin : Module.finrank ℂ (URep.EndRep (ρ.restrict (partSubgroup P))) ≤ (tabSet P nu).card :=
    finrank_end_partSubgroup_le_tabCard hN1 P Φ hΦ_orth hΦ_int hΦ_wt
  exact le_trans (by exact_mod_cast hfin) (fn2_tabCard_bound hq hN1 hcard P hs hgw)

end FerroBridge
