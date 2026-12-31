import Mathlib
import Conjectures.EdgePublic.FerroThermalTraceUniformBound.ClebschGordan

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped Classical BigOperators
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-! ### Exact definitions matching the target statement -/

noncomputable def ferroFix {l : ℕ} (p : ℕ) (σ : Equiv.Perm (ferroX l)) : ℝ :=
  (((Finset.univ.powersetCard p).filter (fun A : Finset (ferroX l) => A.image σ = A)).card : ℝ)

noncomputable def ferroW (l : ℕ) (t : ℝ) (p : ℕ) : ℝ :=
  ferroBg l t (ferroFix p) - (if p = 0 then 0 else ferroBg l t (ferroFix (p - 1)))

noncomputable def ferroQ (l : ℕ) (β : ℝ) : ℝ :=
  (ferroV l : ℝ) * β ^ (-(3 : ℝ) / 2)

noncomputable def ferroF (l : ℕ) (b t : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (ferroV l / 2 + 1), Real.exp (-b * (p : ℝ)) * ferroW l t p

/-! ### Spin-sector & highest-weight subspaces on any finite site set `B` -/

section SubspaceTrace

variable {α : Type*} [DecidableEq α]

/-- Number of down-spins (`false`) in a spin configuration `η : B → Bool`. -/
def downCount (B : Finset α) (η : B → Bool) : ℕ :=
  (Finset.univ.filter fun x : B => η x = false).card

/-- Sector subspace `H_p(B)`: vectors supported on `{η | downCount B η = p}`. -/
def secSub (B : Finset α) (p : ℕ) : Submodule ℝ (EuclideanSpace ℝ (B → Bool)) :=
  { carrier := {v | ∀ η : B → Bool, downCount B η ≠ p → v.ofLp η = 0}, add_mem' := fun ha hb η hη => by simp [ha η hη, hb η hη], zero_mem' := fun _ _ => rfl, smul_mem' := fun c _ ha η hη => by simp [ha η hη] }

/-- Highest-weight subspace `K_p(B) = H_p(B) ∩ ker (sPlus B)`. -/
noncomputable def hwSub (B : Finset α) (p : ℕ) : Submodule ℝ (EuclideanSpace ℝ (B → Bool)) where
  carrier := {v | v ∈ secSub B p ∧ sPlus B v.ofLp = 0}; add_mem' {a b} ha hb := ⟨(secSub B p).add_mem ha.1 hb.1, by
    have h1 : sPlus B a.ofLp = 0 := ha.2
    have h2 : sPlus B b.ofLp = 0 := hb.2
    change sPlus B (a.ofLp + b.ofLp) = 0
    rw [sPlus_add, h1, h2, add_zero]⟩
  zero_mem' := ⟨(secSub B p).zero_mem, sPlus_zero B⟩
  smul_mem' c {a} ha := ⟨(secSub B p).smul_mem c ha.1, by
    have h1 : sPlus B a.ofLp = 0 := ha.2
    change sPlus B (c • a.ofLp) = 0
    rw [sPlus_smul, h1, smul_zero]⟩

/-- Full highest-weight subspace `K(B) = ker (sPlus B)`. -/
noncomputable def hwAllSub (B : Finset α) : Submodule ℝ (EuclideanSpace ℝ (B → Bool)) where
  carrier := {v | sPlus B v.ofLp = 0}; add_mem' {a b} ha hb := by
    have h1 : sPlus B a.ofLp = 0 := ha
    have h2 : sPlus B b.ofLp = 0 := hb
    change sPlus B (a.ofLp + b.ofLp) = 0
    rw [sPlus_add, h1, h2, add_zero]
  zero_mem' := sPlus_zero B
  smul_mem' c {a} ha := by
    have h1 : sPlus B a.ofLp = 0 := ha
    change sPlus B (c • a.ofLp) = 0
    rw [sPlus_smul, h1, smul_zero]

/-- Helper: build an `OrthonormalBasis` from an orthonormal family of full cardinality. -/
noncomputable def mkONB {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (v : ι → E) (hv : Orthonormal ℝ v) (hc : Fintype.card ι = Module.finrank ℝ E) :
    OrthonormalBasis ι ℝ E :=
  OrthonormalBasis.mk hv (by
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = Module.finrank ℝ E := by
      rw [finrank_span_eq_card hv.linearIndependent, hc]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge)

lemma mkONB_apply {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (v : ι → E) (hv : Orthonormal ℝ v) (hc : Fintype.card ι = Module.finrank ℝ E) (i : ι) :
    mkONB v hv hc i = v i := by
  simp [mkONB]

/-- Helper: standard basis vector `e_x` in `EuclideanSpace ℝ n`. -/
noncomputable def singleVec {n : Type*} [Fintype n] [DecidableEq n] (x : n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (Pi.single x (1 : ℝ))

lemma singleVec_apply {n : Type*} [Fintype n] [DecidableEq n] (x y : n) :
    (singleVec x).ofLp y = if y = x then 1 else 0 := by
  simp [singleVec]

lemma norm_singleVec {n : Type*} [Fintype n] [DecidableEq n] (x : n) : ‖singleVec x‖ = 1 := by
  have hsq : ‖singleVec x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [singleVec_apply]
  nlinarith [norm_nonneg (singleVec x)]

lemma downCount_comp_swap (B : Finset α) (η : B → Bool) (x y : B) :
    downCount B (η ∘ Equiv.swap x y) = downCount B η := by
  unfold downCount
  refine Finset.card_bij (fun z _ => Equiv.swap x y z) ?_ ?_ ?_
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hz ⊢; exact hz
  · intro z₁ _ z₂ _ h; exact (Equiv.swap x y).injective h
  · intro w hw; refine ⟨Equiv.swap x y w, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hw ⊢; simpa using hw

lemma downCount_update_false (B : Finset α) (η : B → Bool) (x : B) (hx : η x = true) :
    downCount B (Function.update η x false) = downCount B η + 1 := by
  unfold downCount
  have hnot : x ∉ Finset.univ.filter fun y : B => η y = false := by simp [hx]
  have heq : (Finset.univ.filter fun y : B => Function.update η x false y = false) =
      insert x (Finset.univ.filter fun y : B => η y = false) := by
    ext y; by_cases h : y = x
    · subst h; simp
    · simp [h]
  rw [heq, Finset.card_insert_of_notMem hnot]

lemma downCount_update_true (B : Finset α) (η : B → Bool) (x : B) (hx : η x = false) :
    downCount B (Function.update η x true) + 1 = downCount B η := by
  unfold downCount
  have hmem : x ∈ Finset.univ.filter fun y : B => η y = false := by simp [hx]
  have heq : (Finset.univ.filter fun y : B => Function.update η x true y = false) =
      (Finset.univ.filter fun y : B => η y = false).erase x := by
    ext y; by_cases h : y = x
    · subst h; simp
    · simp [h]
  rw [heq, Finset.card_erase_add_one hmem]

omit [DecidableEq α] in
lemma downCount_le_card (B : Finset α) (η : B → Bool) : downCount B η ≤ B.card := by
  unfold downCount
  calc (Finset.univ.filter fun x : B => η x = false).card
      ≤ (Finset.univ : Finset B).card := Finset.card_le_univ _
    _ = B.card := by simp

lemma sMinus_mem_secSub {B : Finset α} {p : ℕ} {v : EuclideanSpace ℝ (B → Bool)}
    (hv : v ∈ secSub B p) : WithLp.toLp 2 (sMinus B v.ofLp) ∈ secSub B (p + 1) := by
  intro η hη
  simp only [sMinus]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : η x = false
  · simp only [hx, ↓reduceIte]
    refine hv _ ?_
    have hc := downCount_update_true B η x hx
    omega
  · simp [hx]

lemma sPlus_mem_secSub {B : Finset α} {p : ℕ} {v : EuclideanSpace ℝ (B → Bool)}
    (hv : v ∈ secSub B (p + 1)) : WithLp.toLp 2 (sPlus B v.ofLp) ∈ secSub B p := by
  intro η hη
  simp only [sPlus]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : η x = true
  · simp only [hx, ↓reduceIte]
    refine hv _ ?_
    have hc := downCount_update_false B η x hx
    omega
  · simp [hx]

lemma sPlus_mem_secSub_zero {B : Finset α} {v : EuclideanSpace ℝ (B → Bool)}
    (hv : v ∈ secSub B 0) : sPlus B v.ofLp = 0 := by
  ext η
  simp only [sPlus, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : η x = true
  · simp only [hx, ↓reduceIte]
    refine hv _ ?_
    have hc := downCount_update_false B η x hx
    omega
  · simp [hx]

omit [DecidableEq α] in
lemma sZ_eq_on_secSub {B : Finset α} {p : ℕ} {v : EuclideanSpace ℝ (B → Bool)}
    (hv : v ∈ secSub B p) : sZ B v.ofLp = (((B.card : ℝ) / 2) - (p : ℝ)) • v.ofLp := by
  ext η
  simp only [sZ, Pi.smul_apply, smul_eq_mul]
  by_cases h : downCount B η = p
  · change (((B.card : ℝ) / 2) - (downCount B η : ℝ)) * v.ofLp η = _
    rw [h]
  · rw [hv η h, mul_zero, mul_zero]

lemma sMinus_norm_sq {B : Finset α} {p : ℕ} {v : EuclideanSpace ℝ (B → Bool)}
    (hv : v ∈ secSub B p) :
    ‖WithLp.toLp 2 (sMinus B v.ofLp)‖ ^ 2 =
      ‖WithLp.toLp 2 (sPlus B v.ofLp)‖ ^ 2 + ((B.card : ℝ) - 2 * (p : ℝ)) * ‖v‖ ^ 2 := by
  have hL : ‖WithLp.toLp 2 (sMinus B v.ofLp)‖ ^ 2 = dotProduct v.ofLp (sPlus B (sMinus B v.ofLp)) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_sPlus_eq_sMinus]
  have hR : ‖WithLp.toLp 2 (sPlus B v.ofLp)‖ ^ 2 = dotProduct v.ofLp (sMinus B (sPlus B v.ofLp)) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hsym := dotProduct_sPlus_eq_sMinus B (sPlus B v.ofLp) v.ofLp
    rw [dotProduct_comm (sMinus B _)] at hsym
    exact hsym
  have hcomm := sPlus_sMinus_comm B v.ofLp
  rw [sZ_eq_on_secSub hv, smul_smul] at hcomm
  have h1 : dotProduct v.ofLp (sPlus B (sMinus B v.ofLp) - sMinus B (sPlus B v.ofLp)) =
      ((B.card : ℝ) - 2 * (p : ℝ)) * ‖v‖ ^ 2 := by
    rw [hcomm, dotProduct_smul, smul_eq_mul, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]; ring
  rw [dotProduct_sub] at h1
  linarith

/-- Swap permutation matrix on `B → Bool`. -/
noncomputable def permMatB (B : Finset α) (σ : Equiv.Perm B) : Matrix (B → Bool) (B → Bool) ℝ :=
  fun η ζ => if η = ζ ∘ σ then 1 else 0

lemma permMatB_mulVec (B : Finset α) (σ : Equiv.Perm B) (f : (B → Bool) → ℝ) (η : B → Bool) :
    (permMatB B σ).mulVec f η = f (η ∘ σ.symm) := by
  simp only [Matrix.mulVec, dotProduct, permMatB]
  rw [Finset.sum_eq_single (η ∘ σ.symm)]
  · have hc : (η ∘ σ.symm) ∘ σ = η := by ext z; simp
    simp [hc]
  · intro ζ _ hne
    have hneq : η ≠ ζ ∘ σ := by intro h; apply hne; ext z; rw [h]; simp
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatB_isHermitian_swap (B : Finset α) (x y : B) :
    (permMatB B (Equiv.swap x y)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext η ζ
  simp only [Matrix.transpose_apply, permMatB]
  have hiff : ζ = η ∘ Equiv.swap x y ↔ η = ζ ∘ Equiv.swap x y := by
    constructor <;> intro h <;> ext z <;> rw [h] <;> simp
  simp [hiff]

lemma permMatB_swap_comm_sPlus (B : Finset α) (x y : B) (f : (B → Bool) → ℝ) :
    sPlus B ((permMatB B (Equiv.swap x y)).mulVec f) =
      (permMatB B (Equiv.swap x y)).mulVec (sPlus B f) := by
  ext η
  simp only [sPlus, permMatB_mulVec, Equiv.symm_swap]
  let φ : B ≃ B := Equiv.swap x y
  refine (Fintype.sum_equiv φ _ _ fun z => ?_).symm
  simp only [φ, Function.comp]
  by_cases hz : η (Equiv.swap x y z) = true
  · simp only [hz, ↓reduceIte]
    have hupd : Function.update (η ∘ Equiv.swap x y) z false =
        Function.update η (Equiv.swap x y z) false ∘ Equiv.swap x y := by
      ext w
      by_cases hw : w = z
      · subst hw; simp
      · have hw' : Equiv.swap x y w ≠ Equiv.swap x y z := fun h => hw ((Equiv.swap x y).injective h)
        simp [Function.comp, hw, hw']
    rw [hupd]
  · simp [hz]

lemma permMatB_swap_comm_sMinus (B : Finset α) (x y : B) (f : (B → Bool) → ℝ) :
    sMinus B ((permMatB B (Equiv.swap x y)).mulVec f) =
      (permMatB B (Equiv.swap x y)).mulVec (sMinus B f) := by
  ext η
  simp only [sMinus, permMatB_mulVec, Equiv.symm_swap]
  let φ : B ≃ B := Equiv.swap x y
  refine (Fintype.sum_equiv φ _ _ fun z => ?_).symm
  simp only [φ, Function.comp]
  by_cases hz : η (Equiv.swap x y z) = false
  · simp only [hz, ↓reduceIte]
    have hupd : Function.update (η ∘ Equiv.swap x y) z true =
        Function.update η (Equiv.swap x y z) true ∘ Equiv.swap x y := by
      ext w
      by_cases hw : w = z
      · subst hw; simp
      · have hw' : Equiv.swap x y w ≠ Equiv.swap x y z := fun h => hw ((Equiv.swap x y).injective h)
        simp [Function.comp, hw, hw']
    rw [hupd]
  · simp [hz]

/-- Single-edge Heisenberg operator on `B → Bool`. -/
noncomputable def edgeHB (B : Finset α) (x y : B) : Matrix (B → Bool) (B → Bool) ℝ :=
  (1 / 2 : ℝ) • (1 - permMatB B (Equiv.swap x y))

/-- Graph Heisenberg Hamiltonian on `B` from a finite list/set of undirected/directed edges. -/
noncomputable def graphHB (B : Finset α) (E : Finset (B × B)) : Matrix (B → Bool) (B → Bool) ℝ :=
  ∑ e ∈ E, edgeHB B e.1 e.2

lemma edgeHB_isHermitian (B : Finset α) (x y : B) : (edgeHB B x y).IsHermitian := by
  unfold edgeHB
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_one]
  have h := permMatB_isHermitian_swap B x y
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [h]

lemma graphHB_isHermitian (B : Finset α) (E : Finset (B × B)) : (graphHB B E).IsHermitian := by
  unfold graphHB
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := edgeHB_isHermitian B e.1 e.2
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

lemma edgeHB_comm_sPlus (B : Finset α) (x y : B) (f : (B → Bool) → ℝ) :
    sPlus B ((edgeHB B x y).mulVec f) = (edgeHB B x y).mulVec (sPlus B f) := by
  unfold edgeHB
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, sPlus_smul, show (f - (permMatB B (Equiv.swap x y)).mulVec f) =
      f + (-1 : ℝ) • (permMatB B (Equiv.swap x y)).mulVec f by ext; simp [sub_eq_add_neg],
    sPlus_add, sPlus_smul, permMatB_swap_comm_sPlus]
  ext η; simp [sub_eq_add_neg]

lemma edgeHB_comm_sMinus (B : Finset α) (x y : B) (f : (B → Bool) → ℝ) :
    sMinus B ((edgeHB B x y).mulVec f) = (edgeHB B x y).mulVec (sMinus B f) := by
  unfold edgeHB
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec, sMinus_smul, show (f - (permMatB B (Equiv.swap x y)).mulVec f) =
      f + (-1 : ℝ) • (permMatB B (Equiv.swap x y)).mulVec f by ext; simp [sub_eq_add_neg],
    sMinus_add, sMinus_smul, permMatB_swap_comm_sMinus]
  ext η; simp [sub_eq_add_neg]

lemma graphHB_comm_sPlus (B : Finset α) (E : Finset (B × B)) (f : (B → Bool) → ℝ) :
    sPlus B ((graphHB B E).mulVec f) = (graphHB B E).mulVec (sPlus B f) := by
  unfold graphHB
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, sPlus_sum]
  exact Finset.sum_congr rfl fun e _ => edgeHB_comm_sPlus B e.1 e.2 f

lemma graphHB_comm_sMinus (B : Finset α) (E : Finset (B × B)) (f : (B → Bool) → ℝ) :
    sMinus B ((graphHB B E).mulVec f) = (graphHB B E).mulVec (sMinus B f) := by
  unfold graphHB
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, sMinus_sum]
  exact Finset.sum_congr rfl fun e _ => edgeHB_comm_sMinus B e.1 e.2 f

lemma graphHB_preserves_secSub (B : Finset α) (E : Finset (B × B)) (p : ℕ)
    {v : EuclideanSpace ℝ (B → Bool)} (hv : v ∈ secSub B p) :
    WithLp.toLp 2 ((graphHB B E).mulVec v.ofLp) ∈ secSub B p := by
  intro η hη
  unfold graphHB
  change ((∑ e ∈ E, edgeHB B e.1 e.2).mulVec v.ofLp) η = 0
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  unfold edgeHB
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
    permMatB_mulVec, Equiv.symm_swap, hv η hη, hv (η ∘ Equiv.swap e.1 e.2) (by rwa [downCount_comp_swap])]
  simp

lemma graphHB_preserves_hwSub (B : Finset α) (E : Finset (B × B)) (p : ℕ)
    {v : EuclideanSpace ℝ (B → Bool)} (hv : v ∈ hwSub B p) :
    WithLp.toLp 2 ((graphHB B E).mulVec v.ofLp) ∈ hwSub B p :=
  ⟨graphHB_preserves_secSub B E p hv.1, by rw [graphHB_comm_sPlus, hv.2, Matrix.mulVec_zero]⟩

lemma graphHB_preserves_hwAllSub (B : Finset α) (E : Finset (B × B))
    {v : EuclideanSpace ℝ (B → Bool)} (hv : v ∈ hwAllSub B) :
    WithLp.toLp 2 ((graphHB B E).mulVec v.ofLp) ∈ hwAllSub B := by
  change sPlus B ((graphHB B E).mulVec v.ofLp) = 0
  rw [graphHB_comm_sPlus, hv, Matrix.mulVec_zero]

lemma edgeHB_quad_eq (B : Finset α) (x y : B) (f : (B → Bool) → ℝ) :
    dotProduct f ((edgeHB B x y).mulVec f) =
      (1 / 4 : ℝ) * ∑ η : B → Bool, (f η - f (η ∘ Equiv.swap x y)) ^ 2 := by
  have hsq : ∑ η : B → Bool, f (η ∘ Equiv.swap x y) ^ 2 = ∑ η : B → Bool, f η ^ 2 := by
    let φ : (B → Bool) ≃ (B → Bool) :=
      { toFun := fun η => η ∘ Equiv.swap x y
        invFun := fun η => η ∘ Equiv.swap x y
        left_inv := fun η => by ext z; simp
        right_inv := fun η => by ext z; simp }
    exact Fintype.sum_equiv φ _ _ (fun _ => rfl)
  have hquad : dotProduct f ((edgeHB B x y).mulVec f) =
      (1 / 2 : ℝ) * ∑ η : B → Bool, (f η ^ 2 - f η * f (η ∘ Equiv.swap x y)) := by
    unfold edgeHB
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec]
    congr 1; simp only [dotProduct, Pi.sub_apply, permMatB_mulVec, Equiv.symm_swap]
    exact Finset.sum_congr rfl fun η _ => by ring
  rw [hquad]
  have hexp : ∑ η : B → Bool, (f η - f (η ∘ Equiv.swap x y)) ^ 2 =
      (∑ η, f η ^ 2) + (∑ η, f (η ∘ Equiv.swap x y) ^ 2) - 2 * ∑ η, f η * f (η ∘ Equiv.swap x y) := by
    have : ∀ η, (f η - f (η ∘ Equiv.swap x y)) ^ 2 =
        f η ^ 2 + f (η ∘ Equiv.swap x y) ^ 2 - 2 * (f η * f (η ∘ Equiv.swap x y)) := fun _ => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hsq, Finset.sum_sub_distrib]; ring

lemma edgeHB_quad_nonneg (B : Finset α) (x y : B) (f : (B → Bool) → ℝ) :
    0 ≤ dotProduct f ((edgeHB B x y).mulVec f) := by
  rw [edgeHB_quad_eq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma graphHB_quad_nonneg (B : Finset α) (E : Finset (B × B)) (f : (B → Bool) → ℝ) :
    0 ≤ dotProduct f ((graphHB B E).mulVec f) := by
  unfold graphHB; rw [Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_nonneg fun e _ => edgeHB_quad_nonneg B e.1 e.2 f

lemma dotProduct_casimirB_eq_edgeHB (B : Finset α) (f : (B → Bool) → ℝ) :
    dotProduct f (casimirB B f) =
      (1 / 2 : ℝ) * ∑ x : B, ∑ y : B, dotProduct f ((edgeHB B x y).mulVec f) := by
  have hterm : ∀ x y : B,
      ∑ η : B → Bool, f η * (f η - f (η ∘ Equiv.swap x y)) =
      2 * dotProduct f ((edgeHB B x y).mulVec f) := by
    intro x y
    rw [edgeHB_quad_eq]
    have hsq : ∑ η : B → Bool, f (η ∘ Equiv.swap x y) ^ 2 = ∑ η : B → Bool, f η ^ 2 := by
      let φ : (B → Bool) ≃ (B → Bool) :=
        { toFun := fun η => η ∘ Equiv.swap x y
          invFun := fun η => η ∘ Equiv.swap x y
          left_inv := fun η => by ext z; simp
          right_inv := fun η => by ext z; simp }
      exact Fintype.sum_equiv φ _ _ (fun _ => rfl)
    have h1 : ∑ η : B → Bool, (f η - f (η ∘ Equiv.swap x y)) ^ 2 =
        2 * ∑ η : B → Bool, f η * (f η - f (η ∘ Equiv.swap x y)) := by
      have hA : ∀ η, (f η - f (η ∘ Equiv.swap x y)) ^ 2 =
          f η ^ 2 + f (η ∘ Equiv.swap x y) ^ 2 - 2 * (f η * f (η ∘ Equiv.swap x y)) := fun _ => by ring
      have hB : ∀ η, f η * (f η - f (η ∘ Equiv.swap x y)) =
          f η ^ 2 - f η * f (η ∘ Equiv.swap x y) := fun _ => by ring
      simp_rw [hA, hB, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]; ring
    rw [h1]; ring
  calc dotProduct f (casimirB B f)
      = (1 / 4 : ℝ) * ∑ x : B, ∑ y : B, ∑ η : B → Bool, f η * (f η - f (η ∘ Equiv.swap x y)) := by
          unfold dotProduct casimirB
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun η _ => by ring
    _ = (1 / 4 : ℝ) * ∑ x : B, ∑ y : B, 2 * dotProduct f ((edgeHB B x y).mulVec f) := by
          congr 1; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
    _ = (1 / 2 : ℝ) * ∑ x : B, ∑ y : B, dotProduct f ((edgeHB B x y).mulVec f) := by
          simp only [← Finset.mul_sum]; ring

lemma casimirB_lower_on_hwSub {B : Finset α} {p : ℕ} (hp : 2 * p ≤ B.card)
    {v : EuclideanSpace ℝ (B → Bool)} (hv : v ∈ hwSub B p) :
    ((1 / 2 : ℝ) * (p : ℝ) * ((B.card : ℝ) + 1 - (p : ℝ))) * ‖v‖ ^ 2 ≤
      dotProduct v.ofLp (casimirB B v.ofLp) := by
  have hcas := casimirB_eq_spin_ops B v.ofLp
  have hPM : dotProduct v.ofLp (sPlus B (sMinus B v.ofLp)) = ((B.card : ℝ) - 2 * (p : ℝ)) * ‖v‖ ^ 2 := by
    have hns := sMinus_norm_sq hv.1
    rw [hv.2] at hns
    have h0 : ‖WithLp.toLp 2 (0 : (B → Bool) → ℝ)‖ ^ 2 = 0 := by simp
    rw [h0, zero_add] at hns
    rw [← hns, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]; exact dotProduct_sPlus_eq_sMinus B v.ofLp (sMinus B v.ofLp)
  have hMP : dotProduct v.ofLp (sMinus B (sPlus B v.ofLp)) = 0 := by
    rw [hv.2, sMinus_zero, dotProduct_zero]
  have hZZ : dotProduct v.ofLp (sZ B (sZ B v.ofLp)) = (((B.card : ℝ) / 2) - (p : ℝ)) ^ 2 * ‖v‖ ^ 2 := by
    rw [sZ_eq_on_secSub hv.1, sZ_smul, sZ_eq_on_secSub hv.1, smul_smul, dotProduct_smul, smul_eq_mul,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, sq]
  rw [hcas, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_add, hPM, hMP, hZZ]
  have hvdot : dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  rw [hvdot]
  simp only [smul_eq_mul, add_zero]
  apply le_of_eq; ring

/-- Linear map on a subspace `U` induced by an invariant matrix `H`. -/
noncomputable def restrictMat {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U) : U →ₗ[ℝ] U where
  toFun v := ⟨WithLp.toLp 2 (H.mulVec v.1.ofLp), hinv v.1 v.2⟩
  map_add' u v := Subtype.ext (by ext η; simp [Matrix.mulVec_add])
  map_smul' c v := Subtype.ext (by ext η; simp [Matrix.mulVec_smul])

lemma restrictMat_isSymmetric {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U) :
    (restrictMat H U hinv).IsSymmetric := by
  intro u v
  change inner ℝ (WithLp.toLp 2 (H.mulVec u.1.ofLp)) v.1 = inner ℝ u.1 (WithLp.toLp 2 (H.mulVec v.1.ofLp))
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  have hT : H.transpose = H := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  calc dotProduct v.1.ofLp (H.mulVec u.1.ofLp)
      = ∑ i, ∑ j, v.1.ofLp i * (H i j * u.1.ofLp j) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ j, ∑ i, u.1.ofLp j * (H j i * v.1.ofLp i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          have hij : H i j = H j i := by simpa [Matrix.transpose_apply] using congr_fun (congr_fun hT j) i
          rw [hij]; ring
    _ = dotProduct (H.mulVec v.1.ofLp) u.1.ofLp := by
          rw [dotProduct_comm]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Power action of `restrictMat H U hinv` agrees with `H ^ k`. -/
private lemma restrictMat_pow_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U) (k : ℕ) (u : U) :
    (((restrictMat H U hinv) ^ k) u).1.ofLp = (H ^ k).mulVec u.1.ofLp := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', ← Matrix.mulVec_mulVec]
    change H.mulVec (((restrictMat H U hinv) ^ k) u).1.ofLp = _
    rw [ih]

/-- Eigenbasis diagonalization of the quadratic form `⟨v, H v⟩` on `U`. -/
private lemma restrictMat_quad_eq_sum_eig {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U) (v : U) :
    let hT := restrictMat_isSymmetric hH U hinv
    dotProduct v.1.ofLp (H.mulVec v.1.ofLp) =
      ∑ i : Fin (Module.finrank ℝ U),
        hT.eigenvalues rfl i * (inner ℝ (hT.eigenvectorBasis rfl i) v) ^ 2 := by
  intro hT
  let T := restrictMat H U hinv
  let e := hT.eigenvectorBasis rfl
  let ev := hT.eigenvalues rfl
  have hTv : dotProduct v.1.ofLp (H.mulVec v.1.ofLp) = inner ℝ v (T v) := by
    change dotProduct v.1.ofLp (T v).1.ofLp = inner ℝ v.1 (T v).1
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]; exact dotProduct_comm _ _
  rw [hTv]
  have hrep : T v = ∑ i, (ev i * inner ℝ (e i) v) • e i := by
    conv_lhs => rw [(e.sum_repr' v).symm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT.apply_eigenvectorBasis, smul_smul, mul_comm]; rfl
  rw [hrep, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc inner ℝ v ((ev i * inner ℝ (e i) v) • e i)
      = (ev i * inner ℝ (e i) v) * inner ℝ v (e i) := real_inner_smul_right v (e i) _
    _ = hT.eigenvalues rfl i * inner ℝ (hT.eigenvectorBasis rfl i) v ^ 2 := by
        rw [real_inner_comm v (e i)]; dsimp [ev, e]; ring

/-- Thermal trace `Tr_U(exp(-t H))` on an `H`-invariant subspace `U`. -/
noncomputable def subTrace {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U) (t : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ U),
    Real.exp (-t * (restrictMat_isSymmetric hH U hinv).eigenvalues rfl i)

lemma subTrace_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U) (t : ℝ) :
    0 ≤ subTrace H hH U hinv t :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- Congruence of `subTrace` under equality of invariant submodules. -/
private lemma subTrace_congr_sub {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ n)}
    (h : U₁ = U₂)
    (hi1 : ∀ v ∈ U₁, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₁)
    (hi2 : ∀ v ∈ U₂, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₂) (t : ℝ) :
    subTrace H hH U₁ hi1 t = subTrace H hH U₂ hi2 t := by
  subst h; rfl

/-- Basis-independent trace of `H ^ k` on an `H`-invariant subspace `U` equals `∑ i, (ev i)^k`. -/
private lemma basis_pow_sum_eq_eig_pow_sum {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U)
    (b : OrthonormalBasis ι ℝ U) (k : ℕ) :
    ∑ α : ι, dotProduct (b α).1.ofLp ((H ^ k).mulVec (b α).1.ofLp) =
      ∑ i : Fin (Module.finrank ℝ U), ((restrictMat_isSymmetric hH U hinv).eigenvalues rfl i) ^ k := by
  let T := restrictMat H U hinv
  have hT := restrictMat_isSymmetric hH U hinv
  let e : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U := hT.eigenvectorBasis rfl
  let ev : Fin (Module.finrank ℝ U) → ℝ := hT.eigenvalues rfl
  have hTpow : ∀ (u : U), ((T ^ k) u).1.ofLp = (H ^ k).mulVec u.1.ofLp := restrictMat_pow_mulVec H U hinv k
  have hTeig : ∀ m i, (T ^ m) (e i) = (ev i) ^ m • e i := fun m i => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hT.apply_eigenvectorBasis, smul_smul]
      change (ev i ^ m * ev i) • e i = (ev i ^ (m + 1)) • e i
      rw [pow_succ]
  have hinner_eq : ∀ α : ι, dotProduct (b α).1.ofLp ((H ^ k).mulVec (b α).1.ofLp) =
      inner ℝ (b α) ((T ^ k) (b α)) := fun α => by
    rw [← hTpow (b α)]
    change dotProduct (b α).1.ofLp ((T ^ k) (b α)).1.ofLp = inner ℝ (b α).1 ((T ^ k) (b α)).1
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]; exact dotProduct_comm _ _
  calc ∑ α : ι, dotProduct (b α).1.ofLp ((H ^ k).mulVec (b α).1.ofLp)
      = ∑ α : ι, inner ℝ (b α) ((T ^ k) (b α)) := Finset.sum_congr rfl fun α _ => hinner_eq α
    _ = ∑ α : ι, ∑ i, (ev i) ^ k * (inner ℝ (e i) (b α)) ^ 2 := by
          refine Finset.sum_congr rfl fun α _ => ?_
          have hrep : (T ^ k) (b α) = ∑ i, (inner ℝ (e i) (b α) * ev i ^ k) • e i := by
            conv_lhs => rw [(e.sum_repr' (b α)).symm]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, hTeig k i, smul_smul]
          rw [hrep, inner_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : inner ℝ (b α) ((inner ℝ (e i) (b α) * ev i ^ k) • e i) =
              (inner ℝ (e i) (b α) * ev i ^ k) * inner ℝ (b α) (e i) := by
            change inner ℝ (b α).1 ((inner ℝ (e i) (b α) * ev i ^ k) • (e i).1) = _
            exact real_inner_smul_right (b α).1 (e i).1 _
          rw [h1, real_inner_comm (b α) (e i)]; ring
    _ = ∑ i, (ev i) ^ k * ∑ α : ι, (inner ℝ (e i) (b α)) ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i, (ev i) ^ k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 := b.sum_sq_norm_inner_right (e i)
          have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
          simp only [hnorm, one_pow, Real.norm_eq_abs, sq_abs] at h1
          have hsym : ∑ α : ι, (inner ℝ (e i) (b α)) ^ 2 = ∑ α : ι, (inner ℝ (b α) (e i)) ^ 2 :=
            Finset.sum_congr rfl fun α _ => by rw [real_inner_comm]
          rw [hsym, h1, mul_one]

/-- Basis-independent formula: `subTrace H U t` equals `∑_{n} (-t)^n/n! * ∑_{α ∈ b} ⟨b α, H^n b α⟩`
for ANY orthonormal basis `b` of `U`! -/
lemma subTrace_eq_tsum_basis {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U)
    (b : OrthonormalBasis ι ℝ U) (t : ℝ) :
    subTrace H hH U hinv t =
      ∑' k : ℕ, (-t) ^ k / (k.factorial : ℝ) *
        ∑ α : ι, dotProduct (b α).1.ofLp ((H ^ k).mulVec (b α).1.ofLp) := by
  let ev : Fin (Module.finrank ℝ U) → ℝ := (restrictMat_isSymmetric hH U hinv).eigenvalues rfl
  have hpow_tr : ∀ k : ℕ, ∑ α : ι, dotProduct (b α).1.ofLp ((H ^ k).mulVec (b α).1.ofLp) =
      ∑ i : Fin (Module.finrank ℝ U), (ev i) ^ k :=
    basis_pow_sum_eq_eig_pow_sum H hH U hinv b
  unfold subTrace
  have hterm : ∀ k : ℕ, (-t) ^ k / (k.factorial : ℝ) *
      ∑ α : ι, dotProduct (b α).1.ofLp ((H ^ k).mulVec (b α).1.ofLp) =
      ∑ i : Fin (Module.finrank ℝ U), (-t * ev i) ^ k / (k.factorial : ℝ) := by
    intro k; rw [hpow_tr k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun i _ => Real.summable_pow_div_factorial _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Weyl monotonicity on a subspace: if `∑ α, lam α * ⟨b α, v⟩^2 ≤ ⟨v, H v⟩` for all `v ∈ U`,
then `subTrace H hH U hinv t ≤ ∑ α, exp(-t * lam α)`. -/
theorem subTrace_le_of_basis_lb {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U)
    (b : OrthonormalBasis ι ℝ U) (lam : ι → ℝ)
    (hle : ∀ v : U, ∑ α : ι, lam α * (inner ℝ (b α) v) ^ 2 ≤ dotProduct v.1.ofLp (H.mulVec v.1.ofLp))
    {t : ℝ} (ht : 0 ≤ t) :
    subTrace H hH U hinv t ≤ ∑ α : ι, Real.exp (-t * lam α) := by
  let T := restrictMat H U hinv
  have hT := restrictMat_isSymmetric hH U hinv
  set N := Module.finrank ℝ U
  have hcard_eq : Fintype.card ι = N := (Module.finrank_eq_card_basis b.toBasis).symm
  let φι : Fin N ≃ ι := (Fintype.equivFinOfCardEq hcard_eq).symm
  let μ0 : Fin N → ℝ := hT.eigenvalues rfl
  let ν0 : Fin N → ℝ := lam ∘ φι
  let pH : Equiv.Perm (Fin N) := Tuple.sort μ0
  let pB : Equiv.Perm (Fin N) := Tuple.sort ν0
  let μ : Fin N → ℝ := μ0 ∘ pH
  let ν : Fin N → ℝ := ν0 ∘ pB
  have hμ_mono : Monotone μ := Tuple.monotone_sort μ0
  have hν_mono : Monotone ν := Tuple.monotone_sort ν0
  let e := hT.eigenvectorBasis rfl
  have hpt : ∀ k : Fin N, ν k ≤ μ k := by
    intro k
    let uVec : Fin (k.val + 1) → U := fun j => e (pH ⟨j.val, by omega⟩)
    let wVec : Fin (N - k.val) → U := fun j => b (φι (pB ⟨k.val + j.val, by omega⟩))
    set Us : Submodule ℝ U := Submodule.span ℝ (Set.range uVec)
    set Ws : Submodule ℝ U := Submodule.span ℝ (Set.range wVec)
    have hu_li : LinearIndependent ℝ uVec :=
      e.orthonormal.linearIndependent.comp (fun j : Fin (k.val + 1) => pH ⟨j.val, by omega⟩) fun j₁ j₂ h =>
        Fin.ext (by simpa using congr_arg Fin.val (pH.injective h))
    have hw_li : LinearIndependent ℝ wVec :=
      b.orthonormal.linearIndependent.comp (fun j : Fin (N - k.val) => φι (pB ⟨k.val + j.val, by omega⟩)) fun j₁ j₂ h => by
        have h1 : (⟨k.val + j₁.val, by omega⟩ : Fin N) = ⟨k.val + j₂.val, by omega⟩ := pB.injective (φι.injective h)
        have h2 : k.val + j₁.val = k.val + j₂.val := congr_arg Fin.val h1
        exact Fin.ext (by omega)
    have hdim_inf : 0 < Module.finrank ℝ (Us ⊓ Ws : Submodule ℝ U) := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq Us Ws
      have hdimU : Module.finrank ℝ Us = k.val + 1 := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
      have hdimW : Module.finrank ℝ Ws = N - k.val := by rw [finrank_span_eq_card hw_li, Fintype.card_fin]
      have hsup : Module.finrank ℝ (Us ⊔ Ws : Submodule ℝ U) ≤ N := Submodule.finrank_le _
      omega
    have hbot : (Us ⊓ Ws : Submodule ℝ U) ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim_inf; omega
    obtain ⟨v, ⟨hvU, hvW⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hH_le : dotProduct v.1.ofLp (H.mulVec v.1.ofLp) ≤ μ k * ‖v‖ ^ 2 := by
      have hv_exp : v = ∑ j : Fin N, inner ℝ (e (pH j)) v • e (pH j) := by
        have h1 := (e.sum_repr' v).symm
        rw [← Fintype.sum_equiv pH _ _ (fun _ => rfl)] at h1; exact h1
      have hcoeff0 : ∀ j : Fin N, k < j → inner ℝ (e (pH j)) v = 0 := by
        intro j hkj
        refine Submodule.span_induction (p := fun x _ => inner ℝ (e (pH j)) x = 0) ?_ ?_ ?_ ?_ hvU
        · rintro _ ⟨r, rfl⟩
          exact e.orthonormal.2 fun heq => by
            have h1 : j = ⟨r.val, by omega⟩ := pH.injective heq
            have h2 : j.val = r.val := congr_arg Fin.val h1
            have := r.isLt; have := hkj; omega
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      have hdot : dotProduct v.1.ofLp (H.mulVec v.1.ofLp) =
          ∑ j : Fin N, μ j * (inner ℝ (e (pH j)) v) ^ 2 := by
        have hTv : dotProduct v.1.ofLp (H.mulVec v.1.ofLp) = inner ℝ v (T v) := by
          change dotProduct v.1.ofLp (T v).1.ofLp = inner ℝ v.1 (T v).1
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
        rw [hTv]
        conv_lhs => rw [hv_exp]
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hT.apply_eigenvectorBasis, smul_smul, inner_smul_right]
        have hsym : inner ℝ (∑ j' : Fin N, inner ℝ (e (pH j')) v • e (pH j')) (e (pH j)) =
            inner ℝ (e (pH j)) v := by
          rw [← hv_exp, real_inner_comm]
        change (inner ℝ (e (pH j)) v * μ j) * inner ℝ _ (e (pH j)) = μ j * (inner ℝ (e (pH j)) v) ^ 2
        rw [hsym]; ring
      have hnorm : ‖v‖ ^ 2 = ∑ j : Fin N, (inner ℝ (e (pH j)) v) ^ 2 := by
        have h1 := e.sum_sq_norm_inner_right v
        rw [← Fintype.sum_equiv pH _ _ (fun _ => rfl)] at h1
        simpa only [Real.norm_eq_abs, sq_abs] using h1.symm
      rw [hdot, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hjk : j ≤ k
      · exact mul_le_mul_of_nonneg_right (hμ_mono hjk) (sq_nonneg _)
      · rw [hcoeff0 j (lt_of_not_ge hjk)]; simp
    have hB_ge : ν k * ‖v‖ ^ 2 ≤ ∑ α : ι, lam α * (inner ℝ (b α) v) ^ 2 := by
      have hcoeff0 : ∀ j : Fin N, j < k → inner ℝ (b (φι (pB j))) v = 0 := by
        intro j hjk
        refine Submodule.span_induction (p := fun x _ => inner ℝ (b (φι (pB j))) x = 0) ?_ ?_ ?_ ?_ hvW
        · rintro _ ⟨r, rfl⟩
          exact b.orthonormal.2 fun heq => by
            have h1 : j = ⟨k.val + r.val, by omega⟩ := pB.injective (φι.injective heq)
            have h2 : j.val = k.val + r.val := congr_arg Fin.val h1
            have := hjk; omega
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      have hnorm : ‖v‖ ^ 2 = ∑ j : Fin N, (inner ℝ (b (φι (pB j))) v) ^ 2 := by
        have h1 := b.sum_sq_norm_inner_right v
        rw [← Fintype.sum_equiv (pB.trans φι) _ _ (fun _ => rfl)] at h1
        simpa only [Real.norm_eq_abs, sq_abs, Equiv.trans_apply] using h1.symm
      rw [← Fintype.sum_equiv (pB.trans φι) _ _ (fun _ => rfl), hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Equiv.trans_apply]
      by_cases hkj : k ≤ j
      · exact mul_le_mul_of_nonneg_right (hν_mono hkj) (sq_nonneg _)
      · rw [hcoeff0 j (lt_of_not_ge hkj)]; simp
    exact le_of_mul_le_mul_right (hB_ge.trans ((hle v).trans hH_le)) hv_norm_pos
  unfold subTrace
  rw [← Fintype.sum_equiv pH _ _ (fun _ => rfl),
      ← Fintype.sum_equiv (pB.trans φι) _ _ (fun _ => rfl)]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := hpt k
  have hk' : lam (φι (pB k)) ≤ hT.eigenvalues rfl (pH k) := hk
  exact Real.exp_le_exp.mpr (by
    change -t * hT.eigenvalues rfl (pH k) ≤ -t * lam (φι (pB k))
    linarith only [mul_le_mul_of_nonpos_left hk' (neg_nonpos.mpr ht)])

/-- Peierls-Bogoliubov lower bound on a subspace: for any orthonormal family `u : Fin r → U`,
`∑ j, exp(-t * ⟨u j, H u j⟩) ≤ subTrace H hH U hinv t` for `t ≥ 0`. -/
theorem sum_exp_quad_le_subTrace {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U)
    {r : ℕ} (u : Fin r → U) (hu : Orthonormal ℝ u) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j : Fin r, Real.exp (-t * dotProduct (u j).1.ofLp (H.mulVec (u j).1.ofLp)) ≤
      subTrace H hH U hinv t := by
  let T := restrictMat H U hinv
  have hT := restrictMat_isSymmetric hH U hinv
  let e := hT.eigenvectorBasis rfl
  let ev := hT.eigenvalues rfl
  have hpt : ∀ j : Fin r,
      Real.exp (-t * dotProduct (u j).1.ofLp (H.mulVec (u j).1.ofLp)) ≤
        ∑ i : Fin (Module.finrank ℝ U), (inner ℝ (e i) (u j)) ^ 2 * Real.exp (-t * ev i) := by
    intro j
    have hnorm : ∑ i, (inner ℝ (e i) (u j)) ^ 2 = 1 := by
      have h1 := e.sum_sq_norm_inner_right (u j)
      rw [hu.1 j, one_pow] at h1
      simpa only [Real.norm_eq_abs, sq_abs] using h1
    have hdot : dotProduct (u j).1.ofLp (H.mulVec (u j).1.ofLp) =
        ∑ i, (inner ℝ (e i) (u j)) ^ 2 * ev i := by
      have hq := restrictMat_quad_eq_sum_eig hH U hinv (u j)
      exact hq.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    rw [hdot, Finset.mul_sum]
    have hconv := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := fun i => (inner ℝ (e i) (u j)) ^ 2) (p := fun i => -t * ev i)
      (fun _ _ => sq_nonneg _) hnorm (fun _ _ => Set.mem_univ _)
    have heq_l : ∑ i, -t * ((inner ℝ (e i) (u j)) ^ 2 * ev i) =
        ∑ i, (inner ℝ (e i) (u j)) ^ 2 • (-t * ev i) :=
      Finset.sum_congr rfl fun i _ => by simp only [smul_eq_mul]; ring
    rw [heq_l]
    exact hconv.trans_eq (Finset.sum_congr rfl fun i _ => by simp only [smul_eq_mul])
  calc ∑ j : Fin r, Real.exp (-t * dotProduct (u j).1.ofLp (H.mulVec (u j).1.ofLp))
      ≤ ∑ j : Fin r, ∑ i : Fin (Module.finrank ℝ U), (inner ℝ (e i) (u j)) ^ 2 * Real.exp (-t * ev i) :=
          Finset.sum_le_sum fun j _ => hpt j
    _ = ∑ i : Fin (Module.finrank ℝ U), (∑ j : Fin r, (inner ℝ (e i) (u j)) ^ 2) * Real.exp (-t * ev i) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ i : Fin (Module.finrank ℝ U), 1 * Real.exp (-t * ev i) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          -- Bessel's inequality for orthonormal family `u`
          have h1 := hu.sum_inner_products_le (s := Finset.univ) (e i)
          rw [e.orthonormal.1 i, one_pow] at h1
          have heq : ∑ j : Fin r, (inner ℝ (e i) (u j)) ^ 2 = ∑ j : Fin r, ‖inner ℝ (u j) (e i)‖ ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
          linarith only [h1, heq]
    _ = subTrace H hH U hinv t := by simp [subTrace, ev]

/-- Monotonicity of `subTrace`: if `H₁ ≤ H₂` as quadratic forms on `U`, then `subTrace H₂ ≤ subTrace H₁`. -/
lemma subTrace_anti_of_quad_le {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℝ} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian)
    (U : Submodule ℝ (EuclideanSpace ℝ n))
    (hi1 : ∀ v ∈ U, WithLp.toLp 2 (H₁.mulVec v.ofLp) ∈ U)
    (hi2 : ∀ v ∈ U, WithLp.toLp 2 (H₂.mulVec v.ofLp) ∈ U)
    (hq : ∀ v : U, dotProduct v.1.ofLp (H₁.mulVec v.1.ofLp) ≤ dotProduct v.1.ofLp (H₂.mulVec v.1.ofLp))
    {t : ℝ} (ht : 0 ≤ t) :
    subTrace H₂ h2 U hi2 t ≤ subTrace H₁ h1 U hi1 t := by
  let T1 := restrictMat H₁ U hi1
  have hT1 := restrictMat_isSymmetric h1 U hi1
  let b := hT1.eigenvectorBasis rfl
  let lam := hT1.eigenvalues rfl
  refine (subTrace_le_of_basis_lb h2 U hi2 b lam ?_ ht).trans_eq rfl
  intro v
  exact (restrictMat_quad_eq_sum_eig h1 U hi1 v).symm.le.trans (hq v)

/-- `subTrace` decomposes additively over orthogonal invariant submodules `U = U₁ ⊔ U₂`. -/
lemma subTrace_sup_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ n))
    (horth : ∀ u ∈ U₁, ∀ w ∈ U₂, inner ℝ u w = 0)
    (hi1 : ∀ v ∈ U₁, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₁)
    (hi2 : ∀ v ∈ U₂, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₂)
    (hi12 : ∀ v ∈ U₁ ⊔ U₂, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₁ ⊔ U₂)
    (t : ℝ) :
    subTrace H hH (U₁ ⊔ U₂) hi12 t = subTrace H hH U₁ hi1 t + subTrace H hH U₂ hi2 t := by
  let b1 := (restrictMat_isSymmetric hH U₁ hi1).eigenvectorBasis rfl
  let b2 := (restrictMat_isSymmetric hH U₂ hi2).eigenvectorBasis rfl
  let ev1 := (restrictMat_isSymmetric hH U₁ hi1).eigenvalues rfl
  let ev2 := (restrictMat_isSymmetric hH U₂ hi2).eigenvalues rfl
  have hdisj : U₁ ⊓ U₂ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v ⟨h1, h2⟩
    have := horth v h1 v h2; exact inner_self_eq_zero.mp this
  let vec : (Fin (Module.finrank ℝ U₁) ⊕ Fin (Module.finrank ℝ U₂)) → (U₁ ⊔ U₂ : Submodule ℝ _) :=
    Sum.elim (fun i => ⟨(b1 i).1, Submodule.mem_sup_left (b1 i).2⟩)
             (fun j => ⟨(b2 j).1, Submodule.mem_sup_right (b2 j).2⟩)
  have hvec_orth : Orthonormal ℝ vec := by
    constructor
    · rintro (i | j)
      · exact b1.orthonormal.1 i
      · exact b2.orthonormal.1 j
    · rintro (i₁ | j₁) (i₂ | j₂) hne
      · exact b1.orthonormal.2 fun h => hne (congr_arg Sum.inl h)
      · exact horth (b1 i₁).1 (b1 i₁).2 (b2 j₂).1 (b2 j₂).2
      · rw [real_inner_comm]; exact horth (b1 i₂).1 (b1 i₂).2 (b2 j₁).1 (b2 j₁).2
      · exact b2.orthonormal.2 fun h => hne (congr_arg Sum.inr h)
  have hcard : Fintype.card (Fin (Module.finrank ℝ U₁) ⊕ Fin (Module.finrank ℝ U₂)) =
      Module.finrank ℝ (U₁ ⊔ U₂ : Submodule ℝ _) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    rw [hdisj, finrank_bot, add_zero] at hadd
    simp [hadd]
  let b12 : OrthonormalBasis _ ℝ (U₁ ⊔ U₂ : Submodule ℝ _) := mkONB vec hvec_orth hcard
  have h12_apply : ∀ idx, b12 idx = vec idx := fun idx => mkONB_apply vec hvec_orth hcard idx
  rw [subTrace_eq_tsum_basis H hH (U₁ ⊔ U₂) hi12 b12 t,
      subTrace_eq_tsum_basis H hH U₁ hi1 b1 t,
      subTrace_eq_tsum_basis H hH U₂ hi2 b2 t]
  have hsum_k : ∀ k : ℕ,
      ∑ idx, dotProduct (b12 idx).1.ofLp ((H ^ k).mulVec (b12 idx).1.ofLp) =
      (∑ i, dotProduct (b1 i).1.ofLp ((H ^ k).mulVec (b1 i).1.ofLp)) +
      (∑ j, dotProduct (b2 j).1.ofLp ((H ^ k).mulVec (b2 j).1.ofLp)) := by
    intro k; simp_rw [h12_apply]; rw [Fintype.sum_sum_type]; rfl
  have hsumm : ∀ (U : Submodule ℝ (EuclideanSpace ℝ n))
      (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U),
      Summable (fun k : ℕ => (-t) ^ k / (k.factorial : ℝ) *
        ∑ i : Fin (Module.finrank ℝ U),
          dotProduct (((restrictMat_isSymmetric hH U hinv).eigenvectorBasis rfl i).1.ofLp)
            ((H ^ k).mulVec (((restrictMat_isSymmetric hH U hinv).eigenvectorBasis rfl i).1.ofLp))) := by
    intro U hinv
    let T := restrictMat H U hinv
    have hT := restrictMat_isSymmetric hH U hinv
    let e := hT.eigenvectorBasis rfl
    let ev := hT.eigenvalues rfl
    have hTpow : ∀ k (u : U), ((T ^ k) u).1.ofLp = (H ^ k).mulVec u.1.ofLp :=
      restrictMat_pow_mulVec H U hinv
    have hTeig : ∀ k i, (T ^ k) (e i) = (ev i) ^ k • e i := by
      intro k i; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hT.apply_eigenvectorBasis, smul_smul]
        change (ev i ^ k * ev i) • e i = (ev i ^ (k + 1)) • e i
        rw [pow_succ]
    have heq : ∀ k, (-t) ^ k / (k.factorial : ℝ) *
        ∑ i, dotProduct (e i).1.ofLp ((H ^ k).mulVec (e i).1.ofLp) =
        ∑ i, (-t * ev i) ^ k / (k.factorial : ℝ) := by
      intro k
      have hs : ∑ i, dotProduct (e i).1.ofLp ((H ^ k).mulVec (e i).1.ofLp) = ∑ i, (ev i) ^ k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hTpow k (e i), hTeig k i]
        change dotProduct (e i).1.ofLp ((ev i) ^ k • (e i).1.ofLp) = _
        have h1 : dotProduct (e i).1.ofLp (e i).1.ofLp = 1 := by
          have hn := e.orthonormal.1 i
          have hsq : ‖(e i).1‖ ^ 2 = 1 := by change ‖e i‖ ^ 2 = 1; rw [hn, one_pow]
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
          simpa using hsq
        rw [dotProduct_smul, smul_eq_mul, h1, mul_one]
      rw [hs, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    exact (summable_sum fun i _ => Real.summable_pow_div_factorial (-t * ev i)).congr fun k => (heq k).symm
  have hsum_add := (hsumm U₁ hi1).tsum_add (hsumm U₂ hi2)
  rw [← hsum_add]
  exact tsum_congr fun k => by rw [hsum_k k, mul_add]

/-- Relation `subTrace (graphHB B E) (secSub B (p + 1)) t = subTrace (graphHB B E) (hwSub B (p + 1)) t +
subTrace (graphHB B E) (secSub B p) t` for `2 * p < B.card`! -/
theorem subTrace_secSub_succ (B : Finset α) (E : Finset (B × B)) {p : ℕ} (hp : 2 * p < B.card) (t : ℝ) :
    subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B (p + 1)) (fun _ hv => graphHB_preserves_secSub B E (p + 1) hv) t =
    subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B (p + 1)) (fun _ hv => graphHB_preserves_hwSub B E (p + 1) hv) t +
    subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv) t := by
  set H := graphHB B E
  have hH := graphHB_isHermitian B E
  let Sm : EuclideanSpace ℝ (B → Bool) →ₗ[ℝ] EuclideanSpace ℝ (B → Bool) :=
    { toFun := fun v => WithLp.toLp 2 (sMinus B v.ofLp)
      map_add' := fun u v => by ext η; simp [sMinus_add]
      map_smul' := fun c v => by ext η; simp [sMinus_smul] }
  let U₁ := hwSub B (p + 1)
  let U₂ := (secSub B p).map Sm
  have hU₁_le : U₁ ≤ secSub B (p + 1) := fun _ hv => hv.1
  have hU₂_le : U₂ ≤ secSub B (p + 1) := by
    rintro _ ⟨v, hv, rfl⟩; exact sMinus_mem_secSub hv
  have horth : ∀ u ∈ U₁, ∀ w ∈ U₂, inner ℝ u w = 0 := by
    rintro u hu _ ⟨v, _, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    have hsym := dotProduct_sPlus_eq_sMinus B v.ofLp u.ofLp
    change dotProduct (sMinus B v.ofLp) u.ofLp = 0
    rw [← hsym, hu.2, dotProduct_zero]
  have hsup : U₁ ⊔ U₂ = secSub B (p + 1) := by
    refine le_antisymm (sup_le hU₁_le hU₂_le) fun w hw => ?_
    -- Orthogonal decomposition inside `secSub B (p + 1)`
    have hfin : U₂.HasOrthogonalProjection := inferInstance
    let w₂ : EuclideanSpace ℝ (B → Bool) := (Submodule.orthogonalProjection U₂ w).1
    let w₁ : EuclideanSpace ℝ (B → Bool) := w - w₂
    have hw₂_mem : w₂ ∈ U₂ := (Submodule.orthogonalProjection U₂ w).2
    have hw₁_sec : w₁ ∈ secSub B (p + 1) := (secSub B (p + 1)).sub_mem hw (hU₂_le hw₂_mem)
    have hw₁_ker : sPlus B w₁.ofLp = 0 := by
      have hsp_mem : WithLp.toLp 2 (sPlus B w₁.ofLp) ∈ secSub B p := sPlus_mem_secSub hw₁_sec
      have hinner0 : inner ℝ w₁ (Sm (WithLp.toLp 2 (sPlus B w₁.ofLp))) = 0 := by
        have hor := Submodule.sub_starProjection_mem_orthogonal (K := U₂) w
        have hmem : Sm (WithLp.toLp 2 (sPlus B w₁.ofLp)) ∈ U₂ := ⟨_, hsp_mem, rfl⟩
        rw [real_inner_comm]
        exact hor _ hmem
      have hnorm0 : ‖WithLp.toLp 2 (sPlus B w₁.ofLp)‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial]
        rw [dotProduct_sPlus_eq_sMinus]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner0
        simp only [star_trivial] at hinner0
        exact hinner0
      have hz : WithLp.toLp 2 (sPlus B w₁.ofLp) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (WithLp.toLp 2 (sPlus B w₁.ofLp))])
      exact congr_arg WithLp.ofLp hz
    have : w = w₁ + w₂ := by simp [w₁]
    rw [this]; exact Submodule.add_mem_sup ⟨hw₁_sec, hw₁_ker⟩ hw₂_mem
  have hi2 : ∀ v ∈ U₂, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₂ := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨WithLp.toLp 2 (H.mulVec v.ofLp), graphHB_preserves_secSub B E p hv, ?_⟩
    ext η; change sMinus B (H.mulVec v.ofLp) η = H.mulVec (sMinus B v.ofLp) η
    exact congr_fun (graphHB_comm_sMinus B E v.ofLp) η
  have hi12 : ∀ v ∈ U₁ ⊔ U₂, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U₁ ⊔ U₂ := by
    rw [hsup]; exact fun _ hv => graphHB_preserves_secSub B E (p + 1) hv
  have htr_eq : subTrace H hH (secSub B (p + 1)) (fun _ hv => graphHB_preserves_secSub B E (p + 1) hv) t =
      subTrace H hH (U₁ ⊔ U₂) hi12 t := by
    have : secSub B (p + 1) = U₁ ⊔ U₂ := hsup.symm
    congr! 1
  rw [htr_eq, subTrace_sup_of_orthogonal hH U₁ U₂ horth (fun _ hv => graphHB_preserves_hwSub B E (p + 1) hv) hi2 hi12 t]
  congr 1
  have hSm_inj : ∀ v ∈ secSub B p, Sm v = 0 → v = 0 := by
    intro v hv h0
    have hns := sMinus_norm_sq hv
    change ‖Sm v‖ ^ 2 = _ at hns
    rw [h0, norm_zero, zero_pow (by norm_num)] at hns
    have hpos : (0 : ℝ) < (B.card : ℝ) - 2 * (p : ℝ) := by
      have : (2 * p : ℝ) < (B.card : ℝ) := by exact_mod_cast hp
      linarith
    have hvn : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖WithLp.toLp 2 (sPlus B v.ofLp)‖, sq_nonneg ‖v‖]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  let hSm_equiv : secSub B p ≃ₗ[ℝ] U₂ :=
    LinearEquiv.ofBijective
      { toFun := fun v => ⟨Sm v.1, ⟨v.1, v.2, rfl⟩⟩
        map_add' := fun u v => Subtype.ext (map_add Sm u.1 v.1)
        map_smul' := fun c v => Subtype.ext (map_smul Sm c v.1) }
      ⟨fun u v h => Subtype.ext (sub_eq_zero.mp (hSm_inj (u.1 - v.1) ((secSub B p).sub_mem u.2 v.2)
          (by rw [map_sub, sub_eq_zero]; exact congr_arg Subtype.val h))),
       fun ⟨_, v, hv, rfl⟩ => ⟨⟨v, hv⟩, rfl⟩⟩
  have hconj : ∀ k : ℕ, (restrictMat H U₂ hi2) ^ k =
      hSm_equiv.toLinearMap.comp (((restrictMat H (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv)) ^ k).comp hSm_equiv.symm.toLinearMap) := by
    intro k; induction k with
    | zero => ext x; simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ih]
      ext x
      simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hcomm1 : ∀ y : secSub B p, (restrictMat H U₂ hi2) (hSm_equiv y) = hSm_equiv ((restrictMat H (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv)) y) := by
        intro y; apply Subtype.ext; ext η
        have hc := congr_fun (graphHB_comm_sMinus B E y.1.ofLp) η
        exact hc.symm
      rw [hcomm1]
  have htrace_eq : ∀ k : ℕ,
      LinearMap.trace ℝ U₂ ((restrictMat H U₂ hi2) ^ k) =
      LinearMap.trace ℝ (secSub B p) ((restrictMat H (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv)) ^ k) := by
    intro k; rw [hconj k]
    exact LinearMap.trace_conj' _ hSm_equiv
  have hsubTr_eq_trace : ∀ (U : Submodule ℝ (EuclideanSpace ℝ (B → Bool)))
      (hinv : ∀ v ∈ U, WithLp.toLp 2 (H.mulVec v.ofLp) ∈ U),
      subTrace H hH U hinv t =
        ∑' k : ℕ, (-t) ^ k / (k.factorial : ℝ) * LinearMap.trace ℝ U ((restrictMat H U hinv) ^ k) := by
    intro U hinv
    let T := restrictMat H U hinv
    have hT := restrictMat_isSymmetric hH U hinv
    let eb := hT.eigenvectorBasis rfl
    rw [subTrace_eq_tsum_basis H hH U hinv eb t]
    refine tsum_congr fun k => ?_; congr 1
    rw [LinearMap.trace_eq_matrix_trace ℝ eb.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTpow : ∀ m : ℕ, ((T ^ m) (eb i)).1.ofLp = (H ^ m).mulVec (eb i).1.ofLp := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', ← Matrix.mulVec_mulVec]; change H.mulVec _ = _; rw [ih]
    rw [← hTpow k, Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hrep : (eb.toBasis.repr ((T ^ k) (eb.toBasis i))) i = inner ℝ (eb i) ((T ^ k) (eb i)) := by
      have hsum : (T ^ k) (eb.toBasis i) = ∑ j, (eb.toBasis.repr ((T ^ k) (eb.toBasis i))) j • eb j :=
        (eb.toBasis.sum_repr ((T ^ k) (eb.toBasis i))).symm
      calc (eb.toBasis.repr ((T ^ k) (eb.toBasis i))) i
          = (eb.toBasis.repr ((T ^ k) (eb.toBasis i))) i * 1 := (mul_one _).symm
        _ = ∑ j, (eb.toBasis.repr ((T ^ k) (eb.toBasis i))) j * inner ℝ (eb i) (eb j) := by
              rw [Finset.sum_eq_single i]
              · rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow]
              · intro j _ hji; rw [eb.orthonormal.2 hji.symm, mul_zero]
              · intro h; exact absurd (Finset.mem_univ i) h
        _ = inner ℝ (eb i) (∑ j, (eb.toBasis.repr ((T ^ k) (eb.toBasis i))) j • eb j) := by
              rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => (real_inner_smul_right _ _ _).symm
        _ = inner ℝ (eb i) ((T ^ k) (eb i)) := by rw [← hsum]; rfl
    rw [hrep]
    change dotProduct (eb i).1.ofLp ((T ^ k) (eb i)).1.ofLp = inner ℝ (eb i).1 ((T ^ k) (eb i)).1
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]; exact dotProduct_comm _ _
  rw [hsubTr_eq_trace U₂ hi2, hsubTr_eq_trace (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv)]
  exact tsum_congr fun k => by rw [htrace_eq k]

/-- Spin-flip symmetry: `subTrace (graphHB B E) (secSub B (B.card - p)) t = subTrace (graphHB B E) (secSub B p) t`. -/
lemma subTrace_secSub_flip (B : Finset α) (E : Finset (B × B)) {p : ℕ} (hp : p ≤ B.card) (t : ℝ) :
    subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B (B.card - p)) (fun _ hv => graphHB_preserves_secSub B E (B.card - p) hv) t =
    subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv) t := by
  set H := graphHB B E
  have hH := graphHB_isHermitian B E
  let flip : (B → Bool) ≃ (B → Bool) :=
    { toFun := fun η x => !η x
      invFun := fun η x => !η x
      left_inv := fun η => by ext x; simp
      right_inv := fun η => by ext x; simp }
  have hdown_flip : ∀ η : B → Bool, downCount B (flip η) = B.card - downCount B η := by
    intro η
    have hadd : downCount B (flip η) + downCount B η = B.card := by
      unfold downCount
      have heq : (Finset.univ.filter fun x : B => flip η x = false) =
          (Finset.univ.filter fun x : B => ¬ η x = false) := by ext x; simp [flip]
      rw [heq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
    have hle := downCount_le_card B η
    omega
  let e_lin : EuclideanSpace ℝ (B → Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (B → Bool) :=
    { toFun := fun v => WithLp.toLp 2 (fun η => v.ofLp (flip η))
      invFun := fun v => WithLp.toLp 2 (fun η => v.ofLp (flip η))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by ext η; simp [flip]
      right_inv := fun v => by ext η; simp [flip]
      norm_map' := fun v => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        exact Fintype.sum_equiv flip _ _ fun _ => rfl }
  have hmap_sub : ∀ v : EuclideanSpace ℝ (B → Bool), v ∈ secSub B p ↔ e_lin v ∈ secSub B (B.card - p) := by
    intro v; constructor
    · intro hv η hη; change v.ofLp (flip η) = 0; refine hv _ ?_
      rw [hdown_flip]; have := downCount_le_card B η; omega
    · intro hv η hη; have h := hv (flip η) (by rw [hdown_flip]; have := downCount_le_card B η; omega)
      change v.ofLp (flip (flip η)) = 0 at h; simpa [flip] using h
  have hcomm : ∀ v : EuclideanSpace ℝ (B → Bool), e_lin (WithLp.toLp 2 (H.mulVec v.ofLp)) =
      WithLp.toLp 2 (H.mulVec (e_lin v).ofLp) := by
    intro v; ext η
    unfold H graphHB
    rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
    change (∑ e ∈ E, (edgeHB B e.1 e.2).mulVec v.ofLp) (flip η) =
      (∑ e ∈ E, (edgeHB B e.1 e.2).mulVec (e_lin v).ofLp) η
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold edgeHB
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
      permMatB_mulVec, Equiv.symm_swap]
    have hc : flip η ∘ Equiv.swap e.1 e.2 = flip (η ∘ Equiv.swap e.1 e.2) := rfl
    rw [hc]; rfl
  let b_p := (restrictMat_isSymmetric hH (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv)).eigenvectorBasis rfl
  let vec : Fin (Module.finrank ℝ (secSub B p)) → secSub B (B.card - p) :=
    fun i => ⟨e_lin (b_p i).1, (hmap_sub (b_p i).1).mp (b_p i).2⟩
  have hvec_orth : Orthonormal ℝ vec := by
    constructor
    · intro i; change ‖e_lin (b_p i).1‖ = 1; rw [e_lin.norm_map]; exact b_p.orthonormal.1 i
    · intro i j hij; change inner ℝ (e_lin (b_p i).1) (e_lin (b_p j).1) = 0
      rw [e_lin.inner_map_map]; exact b_p.orthonormal.2 hij
  have hcard : Fintype.card (Fin (Module.finrank ℝ (secSub B p))) =
      Module.finrank ℝ (secSub B (B.card - p)) := by
    rw [Fintype.card_fin]
    exact LinearEquiv.finrank_eq
      { toFun := fun v => ⟨e_lin v.1, (hmap_sub v.1).mp v.2⟩
        invFun := fun v => ⟨e_lin.symm v.1, (hmap_sub (e_lin.symm v.1)).mpr (by simpa using v.2)⟩
        map_add' := fun u v => Subtype.ext (e_lin.map_add u.1 v.1)
        map_smul' := fun c v => Subtype.ext (e_lin.map_smul c v.1)
        left_inv := fun v => Subtype.ext (e_lin.symm_apply_apply v.1)
        right_inv := fun v => Subtype.ext (e_lin.apply_symm_apply v.1) }
  let b_q := mkONB vec hvec_orth hcard
  rw [subTrace_eq_tsum_basis H hH (secSub B (B.card - p)) _ b_q t,
      subTrace_eq_tsum_basis H hH (secSub B p) _ b_p t]
  have hpow_comm : ∀ k (v : EuclideanSpace ℝ (B → Bool)),
      e_lin (WithLp.toLp 2 ((H ^ k).mulVec v.ofLp)) = WithLp.toLp 2 ((H ^ k).mulVec (e_lin v).ofLp) := by
    intro k v; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      change e_lin (WithLp.toLp 2 (H.mulVec ((H ^ k).mulVec v.ofLp))) = _
      rw [hcomm, ih, ← Matrix.mulVec_mulVec]
  refine tsum_congr fun k => ?_; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbi : (b_q i).1 = e_lin (b_p i).1 := by simp [b_q, vec, mkONB_apply]
  rw [hbi]
  have hiso := e_lin.inner_map_map (b_p i).1 (WithLp.toLp 2 ((H ^ k).mulVec (b_p i).1.ofLp))
  rw [hpow_comm k (b_p i).1] at hiso
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hiso
  simp only [star_trivial] at hiso
  rw [dotProduct_comm (e_lin (b_p i).1).ofLp, hiso, dotProduct_comm]

/-- Full trace of `exp(-t graphHB B E)` splits as `∑_{p ≤ |B|} subTrace (secSub B p)`. -/
lemma fullTrace_graphHB_eq_sum_secSub (B : Finset α) (E : Finset (B × B)) (t : ℝ) :
    ∑ i : B → Bool, Real.exp (-t * (graphHB_isHermitian B E).eigenvalues i) =
    ∑ p ∈ Finset.range (B.card + 1),
      subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv) t := by
  set H := graphHB B E
  have hH := graphHB_isHermitian B E
  have hL : ∑ i : B → Bool, Real.exp (-t * hH.eigenvalues i) =
      ∑' k : ℕ, (-t) ^ k / (k.factorial : ℝ) * Matrix.trace (H ^ k) := by
    have hpow : ∀ k : ℕ, Matrix.trace (H ^ k) = ∑ i : B → Bool, (hH.eigenvalues i) ^ k := by
      intro k
      set U := hH.eigenvectorUnitary.1
      set Uinv := (star hH.eigenvectorUnitary).1
      have hUU : Uinv * U = 1 := by simp [U, Uinv]
      have hUU' : U * Uinv = 1 := by simp [U, Uinv]
      have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uinv := by
        simpa [U, Uinv, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hH.spectral_theorem
      have hp : H ^ k = U * Matrix.diagonal (fun i => (hH.eigenvalues i) ^ k) * Uinv := by
        induction k with
        | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUU']
        | succ k ih =>
          rw [pow_succ, ih, hspec]
          calc U * Matrix.diagonal (fun i => (hH.eigenvalues i) ^ k) * Uinv *
                  (U * Matrix.diagonal hH.eigenvalues * Uinv)
              = U * Matrix.diagonal (fun i => (hH.eigenvalues i) ^ k) * (Uinv * U) *
                  Matrix.diagonal hH.eigenvalues * Uinv := by simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i) ^ k) *
                  Matrix.diagonal hH.eigenvalues) * Uinv := by
                  rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun i => (hH.eigenvalues i) ^ (k + 1)) * Uinv := by
                  rw [Matrix.diagonal_mul_diagonal]
                  have hfeq : (fun i => (hH.eigenvalues i) ^ k * hH.eigenvalues i) =
                      fun i => (hH.eigenvalues i) ^ (k + 1) := funext fun i => (pow_succ _ k).symm
                  rw [hfeq]
      rw [hp, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    have hterm : ∀ k : ℕ, (-t) ^ k / (k.factorial : ℝ) * Matrix.trace (H ^ k) =
        ∑ i : B → Bool, (-t * hH.eigenvalues i) ^ k / (k.factorial : ℝ) := by
      intro k; rw [hpow k, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun i _ => Real.summable_pow_div_factorial _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  let stdB (p : ℕ) : OrthonormalBasis {η : B → Bool // downCount B η = p} ℝ (secSub B p) :=
    let v : {η : B → Bool // downCount B η = p} → secSub B p :=
      fun η => ⟨singleVec η.1, fun ζ hζ => by
        have hne : ζ ≠ η.1 := fun h => hζ (h ▸ η.2)
        simp [singleVec_apply, hne]⟩
    have hv : Orthonormal ℝ v := by
      constructor
      · intro η; change ‖singleVec η.1‖ = 1; exact norm_singleVec η.1
      · intro η₁ η₂ hne
        change inner ℝ (singleVec η₁.1) (singleVec η₂.1) = 0
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, singleVec_apply, show η₁.1 ≠ η₂.1 from fun h => hne (Subtype.ext h)]
    have hc : Fintype.card {η : B → Bool // downCount B η = p} = Module.finrank ℝ (secSub B p) := by
      have hli := hv.linearIndependent
      have hle : Fintype.card {η : B → Bool // downCount B η = p} ≤ Module.finrank ℝ (secSub B p) :=
        hli.fintype_card_le_finrank
      have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        intro u _
        have hsum : u = ∑ η : {η : B → Bool // downCount B η = p}, u.1.ofLp η.1 • v η := by
          apply Subtype.ext; ext ζ
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, singleVec_apply]
          by_cases hζ : downCount B ζ = p
          · rw [Finset.sum_eq_single ⟨ζ, hζ⟩]
            · simp
            · intro η _ hne; have : ζ ≠ η.1 := fun h => hne (Subtype.ext h.symm); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [u.2 ζ hζ]
            symm; refine Finset.sum_eq_zero fun η _ => ?_
            have : ζ ≠ η.1 := fun h => hζ (h ▸ η.2); simp [this]
        rw [hsum]
        exact Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨η, rfl⟩)
      have hge : Module.finrank ℝ (secSub B p) ≤ Fintype.card {η : B → Bool // downCount B η = p} := by
        have h1 : Module.finrank ℝ (⊤ : Submodule ℝ (secSub B p)) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) :=
          Submodule.finrank_mono hsp
        rw [finrank_top] at h1
        have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ Fintype.card {η : B → Bool // downCount B η = p} :=
          (finrank_span_le_card (Set.range v)).trans (by
            have htf := Set.toFinset_range v
            calc (Set.range v).toFinset.card = (Finset.univ.image v).card := by rw [htf]
              _ ≤ Finset.univ.card := Finset.card_image_le
              _ = Fintype.card {η : B → Bool // downCount B η = p} := Finset.card_univ)
        exact h1.trans h2
      omega
    mkONB v hv hc
  have hR_term : ∀ k : ℕ, Matrix.trace (H ^ k) =
      ∑ p ∈ Finset.range (B.card + 1),
        ∑ η : {η : B → Bool // downCount B η = p},
          dotProduct (stdB p η).1.ofLp ((H ^ k).mulVec (stdB p η).1.ofLp) := by
    intro k
    have hdiag : ∀ p η, dotProduct (stdB p η).1.ofLp ((H ^ k).mulVec (stdB p η).1.ofLp) = (H ^ k) η.1 η.1 := by
      intro p η
      have h1 : (stdB p η).1 = singleVec η.1 := by
        dsimp only [stdB]; exact congr_arg Subtype.val (mkONB_apply _ _ _ η)
      rw [h1]; simp [dotProduct, Matrix.mulVec, singleVec_apply]
    simp_rw [hdiag]
    rw [Matrix.trace]
    change ∑ η : B → Bool, (H ^ k) η η = _
    have hfib : ∑ η : B → Bool, (H ^ k) η η =
        ∑ p ∈ Finset.range (B.card + 1), ∑ η ∈ Finset.univ.filter (fun η => downCount B η = p), (H ^ k) η η := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext η; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
        exact ⟨downCount B η, by have := downCount_le_card B η; omega, rfl⟩
      · intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro η h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    rw [hfib]
    exact Finset.sum_congr rfl fun p _ =>
      (Finset.sum_subtype (Finset.univ.filter fun η => downCount B η = p) (fun _ => by simp) (fun η => (H ^ k) η η))
  have hsumm_p : ∀ p ∈ Finset.range (B.card + 1),
      Summable (fun k : ℕ => (-t) ^ k / (k.factorial : ℝ) *
        ∑ η : {η : B → Bool // downCount B η = p},
          dotProduct (stdB p η).1.ofLp ((H ^ k).mulVec (stdB p η).1.ofLp)) := by
    intro p _
    let ev := (restrictMat_isSymmetric hH (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv)).eigenvalues rfl
    exact (summable_sum fun i _ => Real.summable_pow_div_factorial (-t * ev i)).congr fun k => by
      rw [basis_pow_sum_eq_eig_pow_sum H hH (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv) (stdB p) k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  rw [hL]
  calc ∑' k : ℕ, (-t) ^ k / (k.factorial : ℝ) * Matrix.trace (H ^ k)
      = ∑' k : ℕ, ∑ p ∈ Finset.range (B.card + 1),
          (-t) ^ k / (k.factorial : ℝ) * ∑ η : {η : B → Bool // downCount B η = p},
            dotProduct (stdB p η).1.ofLp ((H ^ k).mulVec (stdB p η).1.ofLp) := by
          refine tsum_congr fun k => by rw [hR_term k, Finset.mul_sum]
    _ = ∑ p ∈ Finset.range (B.card + 1),
          ∑' k : ℕ, (-t) ^ k / (k.factorial : ℝ) * ∑ η : {η : B → Bool // downCount B η = p},
            dotProduct (stdB p η).1.ofLp ((H ^ k).mulVec (stdB p η).1.ofLp) :=
          Summable.tsum_finsetSum hsumm_p
    _ = _ := Finset.sum_congr rfl fun p _ => (subTrace_eq_tsum_basis H hH (secSub B p) _ (stdB p) t).symm

/-- Sector trace expansion in terms of highest-weight traces `W_q`:
for `p ≤ |B|`, `subTrace (secSub B p) t = ∑_{q=0}^{min p (|B|-p)} subTrace (hwSub B q) t`. -/
lemma subTrace_secSub_eq_sum_hwSub (B : Finset α) (E : Finset (B × B)) {p : ℕ} (hp : p ≤ B.card) (t : ℝ) :
    subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv) t =
    ∑ q ∈ Finset.range (min p (B.card - p) + 1),
      subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t := by
  have hle_half : ∀ r : ℕ, 2 * r ≤ B.card →
      subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B r) (fun _ hv => graphHB_preserves_secSub B E r hv) t =
      ∑ q ∈ Finset.range (r + 1),
        subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t := by
    intro r; induction r with
    | zero =>
      intro _; simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      have heq : hwSub B 0 = secSub B 0 := by
        ext v; exact ⟨fun hv => hv.1, fun hv => ⟨hv, sPlus_mem_secSub_zero hv⟩⟩
      exact subTrace_congr_sub (graphHB_isHermitian B E) heq.symm _ _ t
    | succ r ih =>
      intro hr
      rw [subTrace_secSub_succ B E (by omega) t, ih (by omega), Finset.sum_range_succ (n := r + 1), add_comm]
  by_cases hph : 2 * p ≤ B.card
  · rw [show min p (B.card - p) = p by omega]; exact hle_half p hph
  · rw [show min p (B.card - p) = B.card - p by omega, ← subTrace_secSub_flip B E hp t]
    exact hle_half (B.card - p) (by omega)

/-- Full trace expansion: `Z_B(t) = ∑_{q=0}^{|B|/2} (|B| - 2q + 1) * W_B(t, q)`. -/
theorem fullTrace_graphHB_eq_sum_hwSub (B : Finset α) (E : Finset (B × B)) (t : ℝ) :
    ∑ i : B → Bool, Real.exp (-t * (graphHB_isHermitian B E).eigenvalues i) =
    ∑ q ∈ Finset.range (B.card / 2 + 1),
      ((B.card : ℝ) - 2 * (q : ℝ) + 1) *
        subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t := by
  rw [fullTrace_graphHB_eq_sum_secSub]
  calc ∑ p ∈ Finset.range (B.card + 1),
          subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv) t
      = ∑ p ∈ Finset.range (B.card + 1), ∑ q ∈ Finset.range (B.card / 2 + 1),
          if q ≤ min p (B.card - p) then
            subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t
          else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hple : p ≤ B.card := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
          rw [subTrace_secSub_eq_sum_hwSub B E hple t, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext q; simp only [Finset.mem_range, Finset.mem_filter]; omega
    _ = ∑ q ∈ Finset.range (B.card / 2 + 1),
          ((Finset.range (B.card + 1)).filter (fun p => q ≤ min p (B.card - p))).card *
            subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqle : q ≤ B.card / 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
          have hfilt : (Finset.range (B.card + 1)).filter (fun p => q ≤ min p (B.card - p)) =
              Finset.Ico q (B.card - q + 1) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
          rw [hfilt, Nat.card_Ico]; congr 1
          have hcast : ((B.card - q + 1 - q : ℕ) : ℝ) = (B.card : ℝ) - 2 * (q : ℝ) + 1 := by
            have h1 : 2 * q ≤ B.card := by omega
            have : B.card - q + 1 - q = B.card + 1 - 2 * q := by omega
            rw [this, Nat.cast_sub (by omega)]; push_cast; ring
          exact hcast

/-- Tilted full trace bound on any graph `(B, E)`: for `b > 0`,
`∑_{p=0}^{|B|} e^{-b p} Tr_{H_p}(e^{-t H}) ≤ (1 / (1 - e^{-b})) * ∑_{q=0}^{|B|/2} e^{-b q} W_B(t, q)`. -/
theorem tiltedTrace_graphHB_le_hw (B : Finset α) (E : Finset (B × B)) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∑ p ∈ Finset.range (B.card + 1), Real.exp (-b * (p : ℝ)) *
      subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv) t ≤
    (1 / (1 - Real.exp (-b))) * ∑ q ∈ Finset.range (B.card / 2 + 1),
      Real.exp (-b * (q : ℝ)) *
        subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t := by
  calc ∑ p ∈ Finset.range (B.card + 1), Real.exp (-b * (p : ℝ)) *
          subTrace (graphHB B E) (graphHB_isHermitian B E) (secSub B p) (fun _ hv => graphHB_preserves_secSub B E p hv) t
      = ∑ p ∈ Finset.range (B.card + 1), ∑ q ∈ Finset.range (B.card / 2 + 1),
          if q ≤ min p (B.card - p) then
            Real.exp (-b * (p : ℝ)) *
              subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t
          else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hple : p ≤ B.card := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
          rw [subTrace_secSub_eq_sum_hwSub B E hple t, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext q; simp only [Finset.mem_range, Finset.mem_filter]; omega
    _ = ∑ q ∈ Finset.range (B.card / 2 + 1),
          (∑ p ∈ (Finset.range (B.card + 1)).filter (fun p => q ≤ min p (B.card - p)), Real.exp (-b * (p : ℝ))) *
            subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_filter, ← Finset.sum_mul]
    _ ≤ ∑ q ∈ Finset.range (B.card / 2 + 1),
          (1 / (1 - Real.exp (-b)) * Real.exp (-b * (q : ℝ))) *
            subTrace (graphHB B E) (graphHB_isHermitian B E) (hwSub B q) (fun _ hv => graphHB_preserves_hwSub B E q hv) t := by
          refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (subTrace_nonneg _ _ _ _ _)
          have hsub : (Finset.range (B.card + 1)).filter (fun p => q ≤ min p (B.card - p)) ⊆
              (Finset.range (B.card + 1)).image (fun r => q + r) := by
            intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp
            exact Finset.mem_image.mpr ⟨p - q, Finset.mem_range.mpr (by omega), by omega⟩
          have hsum_le : ∑ p ∈ (Finset.range (B.card + 1)).filter (fun p => q ≤ min p (B.card - p)), Real.exp (-b * (p : ℝ)) ≤
              ∑ r ∈ Finset.range (B.card + 1), Real.exp (-b * (q : ℝ)) * (Real.exp (-b)) ^ r := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le).trans ?_
            rw [Finset.sum_image (fun a _ c _ h => by omega)]
            exact le_of_eq (Finset.sum_congr rfl fun r _ => by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring)
          have hgeom := (summable_geometric_of_lt_one (Real.exp_pos (-b)).le
            (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))).sum_le_tsum (Finset.range (B.card + 1)) (fun _ _ => by positivity)
          rw [tsum_geometric_of_lt_one (Real.exp_pos (-b)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))] at hgeom
          rw [← Finset.mul_sum] at hsum_le
          refine hsum_le.trans ?_
          rw [mul_comm (1 / (1 - Real.exp (-b))), one_div]
          exact mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring

/-- Exact identity relating `ferroBg l t (ferroFix p)` to `subTrace (hamH l) (secSub univ p) t`,
and `hamH l` to `graphHB Finset.univ`. -/
lemma ferroTip_inj {l : ℕ} {e₁ e₂ : ferroE l} (h1 : e₁.1 = e₂.1) (h2 : ferroTip e₁ = ferroTip e₂) :
    e₁ = e₂ := by
  ext
  · exact congr_fun h1 _
  · by_contra hne
    have hval := congr_fun h2 e₁.2
    simp only [ferroTip, ↓reduceIte, h1] at hval
    have hval' : e₂.1 e₁.2 + 1 = e₂.1 e₁.2 + if e₁.2 = e₂.2 then 1 else 0 := hval
    have hne' : e₁.2 ≠ e₂.2 := fun h => hne (congr_arg Fin.val h)
    rw [if_neg hne', add_zero] at hval'
    have h10 : (1 : ZMod (l + 3)) = 0 := add_left_cancel (a := e₂.1 e₁.2) (by simpa using hval')
    have hv := congr_arg ZMod.val h10
    have : NeZero (l + 3) := ⟨by omega⟩
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l + 3), ZMod.val_zero] at hv
    omega

abbrev univX (l : ℕ) : Finset (ferroX l) := Finset.univ

def univEdges (l : ℕ) : Finset (univX l × univX l) :=
  Finset.univ.image fun e : ferroE l => (⟨e.1, Finset.mem_univ _⟩, ⟨ferroTip e, Finset.mem_univ _⟩)

/-- Canonical isometric equivalence between `(ferroX l → Bool)` and `(univX l → Bool)`. -/
def univEquiv (l : ℕ) :
    EuclideanSpace ℝ (ferroX l → Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (univX l → Bool) where
  toFun v := WithLp.toLp 2 (fun η => v.ofLp (fun x => η ⟨x, Finset.mem_univ x⟩))
  invFun v := WithLp.toLp 2 (fun η => v.ofLp (fun x => η x.1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    let φ : (univX l → Bool) ≃ (ferroX l → Bool) :=
      { toFun := fun η x => η ⟨x, Finset.mem_univ x⟩
        invFun := fun η x => η x.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv φ _ _ (fun _ => rfl)

lemma hamH_eq_graphHB_apply (l : ℕ) (v : EuclideanSpace ℝ (ferroX l → Bool)) :
    univEquiv l (WithLp.toLp 2 ((hamH l).mulVec v.ofLp)) =
      WithLp.toLp 2 ((graphHB (Finset.univ : Finset (ferroX l)) (univEdges l)).mulVec (univEquiv l v).ofLp) := by
  ext η
  unfold hamH graphHB univEdges
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec]
  change (∑ e : ferroE l, (edgeH e.1 (ferroTip e)).mulVec v.ofLp) (fun x => η ⟨x, Finset.mem_univ x⟩) =
    (∑ p ∈ Finset.univ.image (fun e : ferroE l => (⟨e.1, Finset.mem_univ _⟩, ⟨ferroTip e, Finset.mem_univ _⟩)),
      (edgeHB Finset.univ p.1 p.2).mulVec (univEquiv l v).ofLp) η
  rw [Finset.sum_image (fun e₁ _ e₂ _ h => ferroTip_inj
    (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h)))]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold edgeH edgeHB
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
    permMatB_mulVec, Equiv.symm_swap]
  have hpm : (permMat (Equiv.swap e.1 (ferroTip e))).mulVec v.ofLp (fun x => η ⟨x, Finset.mem_univ x⟩) =
      v.ofLp (fun x => η ⟨Equiv.swap e.1 (ferroTip e) x, Finset.mem_univ _⟩) := by
    simp only [Matrix.mulVec, dotProduct, permMat]
    set θ : ferroX l → Bool := fun x => η ⟨Equiv.swap e.1 (ferroTip e) x, Finset.mem_univ _⟩
    rw [Finset.sum_eq_single θ]
    · have hc : (fun x => η ⟨x, Finset.mem_univ x⟩) = θ ∘ Equiv.swap e.1 (ferroTip e) := by
        ext x; simp [θ]
      simp [hc]
    · intro ζ _ hne
      have hneq : (fun x => η ⟨x, Finset.mem_univ x⟩) ≠ ζ ∘ Equiv.swap e.1 (ferroTip e) := by
        intro h; apply hne; ext x
        have hx := congr_fun h (Equiv.swap e.1 (ferroTip e) x)
        simp only [Function.comp, Equiv.swap_apply_self] at hx
        exact hx.symm
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpm]
  have hsw : (fun x : ferroX l => (η ∘ Equiv.swap ⟨e.1, Finset.mem_univ _⟩ ⟨ferroTip e, Finset.mem_univ _⟩) ⟨x, Finset.mem_univ x⟩) =
      (fun x : ferroX l => η ⟨Equiv.swap e.1 (ferroTip e) x, Finset.mem_univ _⟩) := by
    ext x; simp only [Function.comp, Equiv.swap_apply_def]
    by_cases h1 : x = e.1
    · subst h1; simp
    · by_cases h2 : x = ferroTip e
      · subst h2; simp [h1]
      · have h1' : (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset (ferroX l))) ≠ ⟨e.1, Finset.mem_univ _⟩ :=
          fun h => h1 (congr_arg Subtype.val h)
        have h2' : (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset (ferroX l))) ≠ ⟨ferroTip e, Finset.mem_univ _⟩ :=
          fun h => h2 (congr_arg Subtype.val h)
        simp [h1, h2, h1', h2']
  change (1 / 2 : ℝ) * (v.ofLp _ - v.ofLp _) = (1 / 2 : ℝ) * (v.ofLp _ - v.ofLp _)
  rw [hsw]

lemma ferroFix_eq_sum_diag_permMat {l : ℕ} (p : ℕ) (σ : Equiv.Perm (ferroX l)) :
    ferroFix p σ =
      ∑ η ∈ Finset.univ.filter (fun η : ferroX l → Bool =>
        (Finset.univ.filter (fun x => η x = false)).card = p), permMat σ η η := by
  unfold ferroFix permMat
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun A _ x => decide (x ∉ A)) ?_ ?_ ?_
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and] at hA ⊢
    constructor
    · convert hA.1.2 using 2; ext x; simp
    · ext x; simp only [Function.comp, decide_eq_decide]
      constructor
      · intro hx hσ; apply hx
        have hmem : σ x ∈ A.image σ := hA.2.symm ▸ hσ
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        exact σ.injective hyx ▸ hy
      · intro hx hmem; apply hx
        rw [← hA.2]; exact Finset.mem_image_of_mem σ hmem
  · intro A₁ _ A₂ _ h
    ext x; have hx := congr_fun h x; simp only [decide_eq_decide, not_iff_not] at hx; exact hx
  · intro η hη
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
    refine ⟨Finset.univ.filter (fun x => η x = false), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hη.1]
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hstep := congr_fun hη.2 y; simp only [Function.comp] at hstep; exact hstep.symm.trans hy
      · intro hx; refine ⟨σ.symm x, ?_, by simp⟩
        have hstep := congr_fun hη.2 (σ.symm x); simp only [Function.comp, Equiv.apply_symm_apply] at hstep
        exact hstep.trans hx
    · ext x; cases hx : η x <;> simp [hx]

/-- Exact identity: `ferroBg l t (ferroFix p) = subTrace (graphHB univ univEdges) (secSub univ p) t`! -/
theorem ferroBg_fix_eq_subTrace (l : ℕ) (t : ℝ) (p : ℕ) :
    ferroBg l t (ferroFix p) =
      subTrace (graphHB (univX l) (univEdges l))
        (graphHB_isHermitian _ _) (secSub (univX l) p)
        (fun _ hv => graphHB_preserves_secSub _ _ p hv) t := by
  set U := secSub (univX l) p
  set Hu := graphHB (univX l) (univEdges l)
  have hHu := graphHB_isHermitian (univX l) (univEdges l)
  have hinv : ∀ v ∈ U, WithLp.toLp 2 (Hu.mulVec v.ofLp) ∈ U := fun _ hv => graphHB_preserves_secSub _ _ p hv
  -- Standard orthonormal basis of `U`
  let φ_idx : {η : ferroX l → Bool // (Finset.univ.filter (fun x => η x = false)).card = p} ≃
      {η : univX l → Bool // downCount (univX l) η = p} :=
    { toFun := fun η => ⟨fun x => η.1 x.1, by
        unfold downCount; convert η.2 using 1
        refine Finset.card_bij (fun x _ => x.1) (fun x hx => by simpa using hx)
          (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, Finset.mem_univ x⟩, by simpa using hx, rfl⟩)⟩
      invFun := fun η => ⟨fun x => η.1 ⟨x, Finset.mem_univ x⟩, by
        convert η.2 using 1; unfold downCount
        refine Finset.card_bij (fun x _ => ⟨x, Finset.mem_univ x⟩) (fun x hx => by simpa using hx)
          (fun _ _ _ _ h => congr_arg Subtype.val h) (fun x hx => ⟨x.1, by simpa using hx, rfl⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let vec : {η : ferroX l → Bool // (Finset.univ.filter (fun x => η x = false)).card = p} → U :=
    fun η => ⟨singleVec (φ_idx η).1, fun ζ hζ => by
      have hne : ζ ≠ (φ_idx η).1 := fun h => hζ (h ▸ (φ_idx η).2)
      simp [singleVec_apply, hne]⟩
  have hvec_orth : Orthonormal ℝ vec := by
    constructor
    · intro η; change ‖singleVec (φ_idx η).1‖ = 1; exact norm_singleVec _
    · intro η₁ η₂ hne
      change inner ℝ (singleVec (φ_idx η₁).1) (singleVec (φ_idx η₂).1) = 0
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, singleVec_apply, show (φ_idx η₁).1 ≠ (φ_idx η₂).1 from
        fun h => hne (φ_idx.injective (Subtype.ext h))]
  have hcard : Fintype.card {η : ferroX l → Bool // (Finset.univ.filter (fun x => η x = false)).card = p} =
      Module.finrank ℝ U := by
    have hle := hvec_orth.linearIndependent.fintype_card_le_finrank
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range vec) := by
      intro u _
      have hsum : u = ∑ η, u.1.ofLp (φ_idx η).1 • vec η := by
        apply Subtype.ext; ext ζ
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vec, singleVec_apply]
        by_cases hζ : downCount Finset.univ ζ = p
        · rw [Finset.sum_eq_single (φ_idx.symm ⟨ζ, hζ⟩)]
          · simp
          · intro η _ hne
            have : ζ ≠ (φ_idx η).1 := fun h => hne (by apply φ_idx.injective; exact Subtype.ext (by simp [h]))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [u.2 ζ hζ]; symm; refine Finset.sum_eq_zero fun η _ => ?_
          have : ζ ≠ (φ_idx η).1 := fun h => hζ (h ▸ (φ_idx η).2); simp [this]
      rw [hsum]; exact Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨η, rfl⟩)
    have hge : Module.finrank ℝ U ≤ Fintype.card {η : ferroX l → Bool // (Finset.univ.filter (fun x => η x = false)).card = p} := by
      have h1 := Submodule.finrank_mono hsp; rw [finrank_top] at h1
      have h2 := (finrank_span_le_card (R := ℝ) (Set.range vec)).trans (by
        have htf := Set.toFinset_range vec
        calc (Set.range vec).toFinset.card = (Finset.univ.image vec).card := by rw [htf]
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = Fintype.card {η : ferroX l → Bool // (Finset.univ.filter (fun x => η x = false)).card = p} := Finset.card_univ)
      exact h1.trans h2
    omega
  let bU : OrthonormalBasis _ ℝ U := mkONB vec hvec_orth hcard
  have hdiag_pow : ∀ k : ℕ,
      ∑ η : {η : ferroX l → Bool // (Finset.univ.filter (fun x => η x = false)).card = p},
        dotProduct (bU η).1.ofLp ((Hu ^ k).mulVec (bU η).1.ofLp) =
      ∑ η ∈ Finset.univ.filter (fun η : ferroX l → Bool =>
        (Finset.univ.filter (fun x => η x = false)).card = p), ((hamH l) ^ k) η η := by
    intro k
    have hconj : ∀ (m : ℕ) (v : EuclideanSpace ℝ (ferroX l → Bool)),
        univEquiv l (WithLp.toLp 2 (((hamH l) ^ m).mulVec v.ofLp)) =
          WithLp.toLp 2 ((Hu ^ m).mulVec (univEquiv l v).ofLp) := by
      intro m v; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, hamH_eq_graphHB_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
    rw [Finset.sum_subtype (Finset.univ.filter fun η : ferroX l → Bool =>
      (Finset.univ.filter (fun x => η x = false)).card = p)
      (p := fun η => (Finset.univ.filter (fun x => η x = false)).card = p) (fun _ => by simp)]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hbη : (bU η).1 = univEquiv l (singleVec η.1) := by
      have h1 : (bU η).1 = singleVec (φ_idx η).1 := by
        simp [bU, vec, mkONB_apply]
      rw [h1]; ext ζ; simp only [singleVec_apply]
      have hiff : ζ = (φ_idx η).1 ↔ (fun x => ζ ⟨x, Finset.mem_univ x⟩) = η.1 := by
        constructor
        · intro h; ext x; rw [h]; rfl
        · intro h; ext ⟨x, _⟩; exact congr_fun h x
      have hsingle : (univEquiv l (singleVec η.1)).ofLp ζ = if (fun x => ζ ⟨x, Finset.mem_univ x⟩) = η.1 then 1 else 0 :=
        singleVec_apply η.1 (fun x => ζ ⟨x, Finset.mem_univ x⟩)
      rw [hsingle]; simp [hiff]
    rw [hbη]
    have hiso := (univEquiv l).inner_map_map (singleVec η.1)
      (WithLp.toLp 2 (((hamH l) ^ k).mulVec (singleVec η.1).ofLp))
    rw [hconj k (singleVec η.1)] at hiso
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hiso
    simp only [star_trivial] at hiso
    rw [dotProduct_comm ((univEquiv l (singleVec η.1)).ofLp), hiso, dotProduct_comm]
    simp [dotProduct, Matrix.mulVec, singleVec_apply]
  have htr_fix : ∀ n : ℕ,
      ∑ e : Fin n → ferroE l, ferroFix p (ferroNet e) =
      ∑ η ∈ Finset.univ.filter (fun η : ferroX l → Bool =>
        (Finset.univ.filter (fun x => η x = false)).card = p), ((adjA l) ^ n) η η := by
    intro n
    simp_rw [ferroFix_eq_sum_diag_permMat]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [← sum_permMat_ferroNet, Matrix.sum_apply]
  -- Evaluate `ferroTot l t (ferroFix p)` in the eigenbasis of `restrictMat Hu U hinv`!
  let evU := (restrictMat_isSymmetric hHu U hinv).eigenvalues rfl
  have htr_pow_ham : ∀ k : ℕ,
      ∑ η ∈ Finset.univ.filter (fun η : ferroX l → Bool =>
        (Finset.univ.filter (fun x => η x = false)).card = p), ((hamH l) ^ k) η η =
      ∑ i : Fin (Module.finrank ℝ U), (evU i) ^ k :=
    fun k => (hdiag_pow k).symm.trans (basis_pow_sum_eq_eig_pow_sum Hu hHu U hinv bU k)
  -- Expand `(adjA l)^n = (3 V • 1 - 2 • hamH l)^n` via binomial theorem!
  have htr_adj_pow : ∀ n : ℕ,
      ∑ η ∈ Finset.univ.filter (fun η : ferroX l → Bool =>
        (Finset.univ.filter (fun x => η x = false)).card = p), ((adjA l) ^ n) η η =
      ∑ i : Fin (Module.finrank ℝ U), (3 * (ferroV l : ℝ) - 2 * evU i) ^ n := by
    intro n
    have hcomm : Commute ((3 * (ferroV l : ℝ)) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ)) ((-2 : ℝ) • hamH l) :=
      (Commute.one_left _).smul_left _ |>.smul_right _
    rw [adjA_eq_hamH, show (3 * (ferroV l : ℝ)) • (1 : Matrix _ _ ℝ) - (2 : ℝ) • hamH l =
        (3 * (ferroV l : ℝ)) • 1 + (-2 : ℝ) • hamH l by ext; simp [sub_eq_add_neg],
      hcomm.add_pow n]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ∑ η ∈ Finset.univ.filter (fun η : ferroX l → Bool =>
          (Finset.univ.filter (fun x => η x = false)).card = p),
          (((3 * (ferroV l : ℝ)) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ)) ^ k *
            ((-2 : ℝ) • hamH l) ^ (n - k) * (n.choose k : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ)) η η =
        ∑ i : Fin (Module.finrank ℝ U),
          ((3 * (ferroV l : ℝ)) ^ k * (-2 * evU i) ^ (n - k) * (n.choose k : ℝ)) := by
      intro k _
      have hmat : ((3 * (ferroV l : ℝ)) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ)) ^ k *
            ((-2 : ℝ) • hamH l) ^ (n - k) * (n.choose k : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ) =
          ((3 * (ferroV l : ℝ)) ^ k * (-2 : ℝ) ^ (n - k) * (n.choose k : ℝ)) • (hamH l) ^ (n - k) := by
        rw [smul_pow, one_pow, smul_pow, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        rw [show (n.choose k : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ) =
          (n.choose k : ℝ) • (1 : Matrix _ _ ℝ) by ext i j; simp [Matrix.natCast_apply, Matrix.one_apply]]
        rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]; congr 1; ring
      rw [hmat]; simp only [Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, htr_pow_ham (n - k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    calc ∑ η ∈ Finset.univ.filter (fun η : ferroX l → Bool =>
            (Finset.univ.filter (fun x => η x = false)).card = p),
            (∑ k ∈ Finset.range (n + 1),
              ((3 * (ferroV l : ℝ)) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ)) ^ k *
                ((-2 : ℝ) • hamH l) ^ (n - k) * (n.choose k : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ)) η η
        = ∑ k ∈ Finset.range (n + 1),
            ∑ η ∈ Finset.univ.filter (fun η : ferroX l → Bool =>
              (Finset.univ.filter (fun x => η x = false)).card = p),
              (((3 * (ferroV l : ℝ)) • (1 : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ)) ^ k *
                ((-2 : ℝ) • hamH l) ^ (n - k) * (n.choose k : Matrix (ferroX l → Bool) (ferroX l → Bool) ℝ)) η η := by
            simp_rw [Matrix.sum_apply]; rw [Finset.sum_comm]
      _ = ∑ k ∈ Finset.range (n + 1), ∑ i : Fin (Module.finrank ℝ U),
            ((3 * (ferroV l : ℝ)) ^ k * (-2 * evU i) ^ (n - k) * (n.choose k : ℝ)) :=
            Finset.sum_congr rfl hterm
      _ = ∑ i : Fin (Module.finrank ℝ U), (3 * (ferroV l : ℝ) + (-2 * evU i)) ^ n := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => (add_pow _ _ n).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by ring
  unfold ferroBg ferroTot subTrace
  have htot : (∑' n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → ferroE l, ferroFix p (ferroNet e)) =
      ∑ i : Fin (Module.finrank ℝ U), Real.exp ((t / 2) * (3 * (ferroV l : ℝ) - 2 * evU i)) := by
    have hterm : ∀ n : ℕ, (t / 2) ^ n / (n.factorial : ℝ) * ∑ e : Fin n → ferroE l, ferroFix p (ferroNet e) =
        ∑ i : Fin (Module.finrank ℝ U), ((t / 2) * (3 * (ferroV l : ℝ) - 2 * evU i)) ^ n / (n.factorial : ℝ) := by
      intro n; rw [htr_fix n, htr_adj_pow n, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun i _ => Real.summable_pow_div_factorial _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [htot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Real.exp_add]; congr 1; ring

/-- Exact identity: for `p ≤ ferroV l / 2`, `ferroW l t p = subTrace (hwSub univ p) t`! -/
theorem ferroW_eq_subTrace_hwSub (l : ℕ) (t : ℝ) {p : ℕ} (hp : p ≤ ferroV l / 2) :
    ferroW l t p =
      subTrace (graphHB (univX l) (univEdges l))
        (graphHB_isHermitian _ _) (hwSub (univX l) p)
        (fun _ hv => graphHB_preserves_hwSub _ _ p hv) t := by
  unfold ferroW
  have hcard : (Finset.univ : Finset (ferroX l)).card = ferroV l := by rw [Finset.card_univ, card_ferroX]
  cases p with
  | zero =>
    simp only [↓reduceIte, sub_zero, ferroBg_fix_eq_subTrace]
    have heq : hwSub (univX l) 0 = secSub (univX l) 0 := by
      ext v; exact ⟨fun hv => hv.1, fun hv => ⟨hv, sPlus_mem_secSub_zero hv⟩⟩
    exact subTrace_congr_sub (graphHB_isHermitian _ _) heq.symm _ _ t
  | succ q =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ferroBg_fix_eq_subTrace]
    rw [subTrace_secSub_succ (Finset.univ : Finset (ferroX l)) (univEdges l) (by omega) t]
    ring

lemma ferroW_nonneg (l : ℕ) (t : ℝ) {p : ℕ} (hp : p ≤ ferroV l / 2) : 0 ≤ ferroW l t p := by
  rw [ferroW_eq_subTrace_hwSub l t hp]; exact subTrace_nonneg _ _ _ _ _

lemma ferroW_le_bg_fix (l : ℕ) (t : ℝ) {p : ℕ} (hp : p ≤ ferroV l / 2) :
    ferroW l t p ≤ ferroBg l t (ferroFix p) := by
  by_cases h0 : p = 0
  · simp [ferroW, h0]
  · simp only [ferroW, h0, ↓reduceIte]
    have hnn : 0 ≤ ferroBg l t (ferroFix (p - 1)) := by
      rw [ferroBg_fix_eq_subTrace]
      exact subTrace_nonneg (graphHB (univX l) (univEdges l)) (graphHB_isHermitian _ _)
        (secSub (univX l) (p - 1)) (fun _ hv => graphHB_preserves_secSub _ _ (p - 1) hv) t
    linarith only [hnn]

theorem ferroZ_eq_sum_ferroW (l : ℕ) (t : ℝ) :
    ferroZ l t = ∑ p ∈ Finset.range (ferroV l / 2 + 1),
      ((ferroV l : ℝ) - 2 * (p : ℝ) + 1) * ferroW l t p := by
  have hcard : (univX l).card = ferroV l := by rw [Finset.card_univ, card_ferroX]
  have hZ : ferroZ l t = ∑ i : univX l → Bool,
      Real.exp (-t * (graphHB_isHermitian (univX l) (univEdges l)).eigenvalues i) := by
    have hZ_sum : ferroZ l t = ∑ p ∈ Finset.range (ferroV l + 1), ferroBg l t (ferroFix p) := by
      unfold ferroZ ferroBg ferroTot
      rw [← Finset.mul_sum]
      congr 1
      have hwt_sum : ∀ σ : Equiv.Perm (ferroX l), ferroWt 0 σ = ∑ p ∈ Finset.range (ferroV l + 1), ferroFix p σ := by
        intro σ
        rw [ferroWt_zero_eq_trace_permMat, Matrix.trace]
        simp only [ferroFix_eq_sum_diag_permMat]
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext η; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
          refine ⟨(Finset.univ.filter (fun x => η x = false)).card, ?_, rfl⟩
          have : (Finset.univ.filter (fun x => η x = false)).card ≤ (Finset.univ : Finset (ferroX l)).card := Finset.card_le_univ _
          rw [Finset.card_univ, card_ferroX] at this; omega
        · intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro η h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      simp_rw [hwt_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.range _), Finset.mul_sum]
      refine Summable.tsum_finsetSum fun p _ => ?_
      have hfix_le : ∀ σ : Equiv.Perm (ferroX l), |ferroFix p σ| ≤ (2 : ℝ) ^ ferroV l := by
        intro σ; rw [abs_of_nonneg (by unfold ferroFix; positivity)]
        unfold ferroFix
        have hle : ((Finset.univ.powersetCard p).filter (fun A => A.image σ = A)).card ≤ 2 ^ ferroV l := by
          calc _ ≤ (Finset.univ : Finset (ferroX l)).powerset.card :=
                Finset.card_le_card (fun A _ => Finset.mem_powerset.mpr (Finset.subset_univ A))
            _ = 2 ^ ferroV l := by rw [Finset.card_powerset, Finset.card_univ, card_ferroX]
        exact_mod_cast hle
      refine ((Real.summable_pow_div_factorial (|t| / 2 * (3 * (ferroV l : ℝ)))).mul_left ((2 : ℝ) ^ ferroV l)).of_norm_bounded fun n => ?_
      rw [← Finset.mul_sum, norm_mul, norm_div, norm_pow, norm_div, Real.norm_eq_abs t,
        Real.norm_ofNat, Real.norm_natCast, Real.norm_eq_abs]
      have hsum_bd : |∑ e : Fin n → ferroE l, ferroFix p (ferroNet e)| ≤ ((3 * (ferroV l : ℝ)) ^ n) * (2 : ℝ) ^ ferroV l := by
        calc _ ≤ ∑ e : Fin n → ferroE l, |ferroFix p (ferroNet e)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e : Fin n → ferroE l, (2 : ℝ) ^ ferroV l := Finset.sum_le_sum fun e _ => hfix_le _
          _ = (Fintype.card (Fin n → ferroE l) : ℝ) * (2 : ℝ) ^ ferroV l := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = _ := by rw [Fintype.card_fun, card_ferroE, Fintype.card_fin]; push_cast; rfl
      calc (|t| / 2) ^ n / (n.factorial : ℝ) * |∑ e : Fin n → ferroE l, ferroFix p (ferroNet e)|
          ≤ (|t| / 2) ^ n / (n.factorial : ℝ) * ((3 * (ferroV l : ℝ)) ^ n * (2 : ℝ) ^ ferroV l) :=
              mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ = (2 : ℝ) ^ ferroV l * ((|t| / 2 * (3 * (ferroV l : ℝ))) ^ n / (n.factorial : ℝ)) := by
              rw [mul_pow, show |t| / 2 * (3 * (ferroV l : ℝ)) = |t| / 2 * 3 * (ferroV l : ℝ) by ring,
                mul_pow, mul_pow]; ring
    rw [hZ_sum, fullTrace_graphHB_eq_sum_secSub (univX l) (univEdges l) t, hcard]
    exact Finset.sum_congr rfl fun p _ => ferroBg_fix_eq_subTrace l t p
  rw [hZ, fullTrace_graphHB_eq_sum_hwSub (univX l) (univEdges l) t, hcard]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [ferroW_eq_subTrace_hwSub l t (Nat.le_of_lt_succ (Finset.mem_range.mp hq))]

lemma ferroF_nonneg (l : ℕ) (b t : ℝ) : 0 ≤ ferroF l b t :=
  Finset.sum_nonneg fun p hp => mul_nonneg (Real.exp_pos _).le (ferroW_nonneg l t (Nat.le_of_lt_succ (Finset.mem_range.mp hp)))

lemma ferroW_zero (l : ℕ) (t : ℝ) : ferroW l t 0 = 1 := by
  rw [ferroW_eq_subTrace_hwSub l t (Nat.zero_le _)]
  have hker : ∀ v ∈ hwSub (Finset.univ : Finset (ferroX l)) 0,
      (graphHB (Finset.univ : Finset (ferroX l)) (univEdges l)).mulVec v.ofLp = 0 := by
    intro v hv; ext η
    unfold graphHB
    rw [Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    unfold edgeHB
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
      permMatB_mulVec, Equiv.symm_swap]
    by_cases h0 : downCount Finset.univ η = 0
    · have hall : ∀ x, η x = true := fun x => by
        by_contra hf; have hfx : η x = false := Bool.eq_false_of_not_eq_true hf
        have hpos : 0 < downCount Finset.univ η :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩⟩
        omega
      have hsw : η ∘ Equiv.swap e.1 e.2 = η := by ext x; simp [hall]
      rw [hsw, sub_self, smul_zero]
    · rw [hv.1 η h0, hv.1 (η ∘ Equiv.swap e.1 e.2) (by rwa [downCount_comp_swap])]; simp
  have hdim : Module.finrank ℝ (hwSub (univX l) 0) = 1 := by
    let η0 : univX l → Bool := fun _ => true
    let v0 : hwSub (univX l) 0 :=
      ⟨singleVec η0,
       ⟨fun ζ hζ => by
          have hne : ζ ≠ η0 := fun h => hζ (by rw [h]; unfold downCount; simp [η0])
          simp [singleVec_apply, hne],
        sPlus_mem_secSub_zero (fun ζ hζ => by
          have hne : ζ ≠ η0 := fun h => hζ (by rw [h]; unfold downCount; simp [η0])
          simp [singleVec_apply, hne])⟩⟩
    have hv0_ne : v0 ≠ 0 := by
      intro h; have := congr_fun (congr_arg WithLp.ofLp (congr_arg Subtype.val h)) η0
      simp [v0, singleVec_apply] at this
    have hsp : ⊤ = Submodule.span ℝ ({v0} : Set _) := by
      refine le_antisymm ?_ le_top; intro u _
      have hu : u = u.1.ofLp η0 • v0 := by
        apply Subtype.ext; ext ζ
        simp only [Submodule.coe_smul_of_tower, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, v0,
          singleVec_apply]
        by_cases hζ : ζ = η0
        · subst hζ; simp
        · simp only [hζ, ↓reduceIte, mul_zero]
          refine u.2.1 ζ ?_
          intro h0; apply hζ; ext x
          by_contra hf; have hfx : ζ x = false := Bool.eq_false_of_not_eq_true hf
          have hpos : 0 < downCount Finset.univ ζ :=
            Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩⟩
          exact (h0 ▸ hpos).false
      rw [hu]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v0))
    rw [← finrank_top, hsp, finrank_span_singleton hv0_ne]
  unfold subTrace
  have hterm : ∀ i, (restrictMat_isSymmetric (graphHB_isHermitian (univX l) (univEdges l))
      (hwSub (univX l) 0) (fun _ hv => graphHB_preserves_hwSub (univX l) (univEdges l) 0 hv)).eigenvalues rfl i = 0 := by
    intro i
    let hT := restrictMat_isSymmetric (graphHB_isHermitian (univX l) (univEdges l)) (hwSub (univX l) 0) (fun _ hv => graphHB_preserves_hwSub (univX l) (univEdges l) 0 hv)
    have h1 := hT.apply_eigenvectorBasis rfl i
    have h2 : restrictMat (graphHB (univX l) (univEdges l)) (hwSub (univX l) 0) (fun _ hv => graphHB_preserves_hwSub (univX l) (univEdges l) 0 hv) (hT.eigenvectorBasis rfl i) = 0 :=
      Subtype.ext (by ext η; exact congr_fun (hker _ (hT.eigenvectorBasis rfl i).2) η)
    rw [h2] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_right (by intro h; have := (hT.eigenvectorBasis rfl).orthonormal.1 i; rw [h, norm_zero] at this; norm_num at this)
  simp_rw [hterm, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
  norm_num

lemma ferroF_ge_one (l : ℕ) (b t : ℝ) : 1 ≤ ferroF l b t := by
  unfold ferroF
  have h0 : 0 ∈ Finset.range (ferroV l / 2 + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun p : ℕ => Real.exp (-b * (p : ℝ)) * ferroW l t p)
    (fun p hp => mul_nonneg (Real.exp_pos _).le (ferroW_nonneg l t (Nat.le_of_lt_succ (Finset.mem_range.mp hp)))) h0
  simpa [ferroW_zero] using hle

end SubspaceTrace

/-! ### Exact lattice-box partition of `ferroX l` -/

/-- Partition `n` into `m = n / M` contiguous intervals `[partLo n M k, partLo n M (k + 1))`. -/
def partLo (n M k : ℕ) : ℕ :=
  let m := n / M
  let r := n % M
  let q := r / m
  let s := r % m
  k * (M + q) + if k ≤ m - s then 0 else k - (m - s)

def partHi (n M k : ℕ) : ℕ := partLo n M (k + 1)

lemma partLo_zero (n M : ℕ) : partLo n M 0 = 0 := by simp [partLo]

lemma partLo_last (n M : ℕ) (hM : 0 < M) (hMn : M ≤ n) : partLo n M (n / M) = n := by
  unfold partLo
  set m := n / M
  have hm_pos : 0 < m := Nat.div_pos hMn hM
  set r := n % M
  set q := r / m
  set s := r % m
  have hs_le : s < m := Nat.mod_lt r hm_pos
  have h1 : m * M + r = n := by have h := Nat.div_add_mod n M; rw [mul_comm] at h; exact h
  have h2 : m * q + s = r := Nat.div_add_mod r m
  have hif : (if m ≤ m - s then 0 else m - (m - s)) = s := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · rw [ite_eq_right (by omega)]; omega
  dsimp only; rw [hif, mul_add, add_assoc, h2, h1]

lemma partLo_mono (n M : ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) : partLo n M j₁ ≤ partLo n M j₂ := by
  unfold partLo; dsimp only
  have hmul : j₁ * (M + n % M / (n / M)) ≤ j₂ * (M + n % M / (n / M)) := Nat.mul_le_mul_right _ hj
  have hite : (if j₁ ≤ n / M - n % M % (n / M) then 0 else j₁ - (n / M - n % M % (n / M))) ≤
      (if j₂ ≤ n / M - n % M % (n / M) then 0 else j₂ - (n / M - n % M % (n / M))) := by
    split_ifs <;> omega
  exact Nat.add_le_add hmul hite

lemma partHi_sub_partLo (n M k : ℕ) (hM : 0 < M) (hMn : M ≤ n) :
    M ≤ partHi n M k - partLo n M k ∧
    partHi n M k - partLo n M k ≤ M + M / (n / M) + 1 := by
  have hM_mul_sub : ∀ k : ℕ, partHi n M k - partLo n M k =
      (M + n % M / (n / M)) +
        ((if k + 1 ≤ n / M - n % M % (n / M) then 0 else k + 1 - (n / M - n % M % (n / M))) -
         (if k ≤ n / M - n % M % (n / M) then 0 else k - (n / M - n % M % (n / M)))) := by
    intro k; unfold partHi partLo; dsimp only
    rw [Nat.succ_mul]
    set a := k * (M + n % M / (n / M))
    set b := M + n % M / (n / M)
    set c := if k + 1 ≤ n / M - n % M % (n / M) then 0 else k + 1 - (n / M - n % M % (n / M))
    set d := if k ≤ n / M - n % M % (n / M) then 0 else k - (n / M - n % M % (n / M))
    have hdc : d ≤ c := by dsimp [c, d]; split_ifs <;> omega
    rw [show a + b + c = a + (b + c) by ac_rfl, Nat.add_sub_add_left, Nat.add_sub_assoc hdc]
  rw [hM_mul_sub k]
  have hq_le : n % M / (n / M) ≤ M / (n / M) := Nat.div_le_div_right (Nat.mod_lt n hM).le
  have hdiff : (if k + 1 ≤ n / M - n % M % (n / M) then 0 else k + 1 - (n / M - n % M % (n / M))) -
      (if k ≤ n / M - n % M % (n / M) then 0 else k - (n / M - n % M % (n / M))) ≤ 1 := by
    split_ifs <;> omega
  exact ⟨Nat.le_add_right_of_le (Nat.le_add_right M _), Nat.add_le_add (Nat.add_le_add_left hq_le M) hdiff⟩

lemma partLo_lt_partHi (n M k : ℕ) (hM : 0 < M) (hMn : M ≤ n) : partLo n M k < partHi n M k := by
  have := (partHi_sub_partLo n M k hM hMn).1; omega

lemma partHi_le (n M k : ℕ) (hM : 0 < M) (hMn : M ≤ n) (hk : k < n / M) :
    partHi n M k ≤ n :=
  (partLo_mono n M hk).trans_eq (partLo_last n M hM hMn)

lemma part_cover_unique (n M : ℕ) (hM : 0 < M) (hMn : M ≤ n) (x : ℕ) (hx : x < n) :
    ∃! k : ℕ, k < n / M ∧ partLo n M k ≤ x ∧ x < partHi n M k := by
  have hfind : ∃ k, k < n / M ∧ partLo n M k ≤ x ∧ x < partHi n M k := by
    set S := (Finset.range (n / M)).filter (fun k => partLo n M k ≤ x)
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.div_pos hMn hM), by rw [partLo_zero]; exact Nat.zero_le x⟩⟩
    set k := S.max' hne
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
    have hk_lt : k < n / M := Finset.mem_range.mp hk_mem.1
    refine ⟨k, hk_lt, hk_mem.2, ?_⟩
    by_contra hge; push Not at hge
    by_cases hlast : k + 1 = n / M
    · unfold partHi at hge; rw [hlast, partLo_last n M hM hMn] at hge; omega
    · have hk1_mem : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      have := Finset.le_max' S (k + 1) hk1_mem; omega
  rcases hfind with ⟨k, hk1, hk2, hk3⟩
  refine ⟨k, ⟨hk1, hk2, hk3⟩, fun k' ⟨_, hk'2, hk'3⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : partLo n M (k' + 1) ≤ partLo n M k := partLo_mono n M hlt
    unfold partHi at hk'3; omega
  · have h1 : partLo n M (k + 1) ≤ partLo n M k' := partLo_mono n M hgt
    unfold partHi at hk3; omega

/-- Box `idx : Fin 3 → Fin ((l + 3) / M)` in the exact partition of `ferroX l`. -/
def partBox (l M : ℕ) (idx : Fin 3 → Fin ((l + 3) / M)) : Finset (ferroX l) :=
  boxSet l (fun i => partLo (l + 3) M (idx i).val) (fun i => partHi (l + 3) M (idx i).val)

def partBoxEdges (l M : ℕ) (idx : Fin 3 → Fin ((l + 3) / M)) : Finset (ferroE l) :=
  boxEdges l (fun i => partLo (l + 3) M (idx i).val) (fun i => partHi (l + 3) M (idx i).val)

lemma partBox_disjoint {l M : ℕ} (hM : 0 < M) (hMn : M ≤ l + 3)
    {idx₁ idx₂ : Fin 3 → Fin ((l + 3) / M)} (hne : idx₁ ≠ idx₂) :
    Disjoint (partBox l M idx₁) (partBox l M idx₂) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [partBox, boxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  apply hne; ext i
  have hu := part_cover_unique (l + 3) M hM hMn (x i).val (ZMod.val_lt (x i))
  exact hu.unique ⟨(idx₁ i).isLt, hx1 i⟩ ⟨(idx₂ i).isLt, hx2 i⟩

lemma partBox_cover (l M : ℕ) (hM : 0 < M) (hMn : M ≤ l + 3) :
    (Finset.univ : Finset (Fin 3 → Fin ((l + 3) / M))).biUnion (partBox l M) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, partBox, boxSet, Finset.mem_filter]
  choose k hk _ using fun i : Fin 3 => part_cover_unique (l + 3) M hM hMn (x i).val (ZMod.val_lt (x i))
  exact ⟨fun i => ⟨k i, (hk i).1⟩, fun i => (hk i).2⟩

/-- Open-box Casimir lower bound on highest-weight sector `hwSub B p`:
for any box `B = boxSet l a b` with side lengths `≤ L` (`0 < L`, `b i ≤ l + 3`) and `2 * p ≤ B.card`,
`p / (24 * L^2) * ‖v‖^2 ≤ ⟨v, boxH v⟩`. -/
theorem open_box_casimir_lower {l : ℕ} {a b : Fin 3 → ℕ} (hb : ∀ i, b i ≤ l + 3)
    {L : ℝ} (hL : 0 < L) (hside : ∀ i : Fin 3, ((b i - a i : ℕ) : ℝ) ≤ L)
    {p : ℕ} (hp : 2 * p ≤ (boxSet l a b).card)
    (E_B : Finset (boxSet l a b × boxSet l a b))
    (hE_eq : E_B = (boxEdges l a b).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hb he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hb he).2⟩))
    {v : EuclideanSpace ℝ (boxSet l a b → Bool)} (hv : v ∈ hwSub (boxSet l a b) p) :
    ((p : ℝ) / (24 * L ^ 2)) * ‖v‖ ^ 2 ≤
      dotProduct v.ofLp ((graphHB (boxSet l a b) E_B).mulVec v.ofLp) := by
  let B := boxSet l a b
  -- Extend `v : (B → Bool) → ℝ` to `w : (ferroX l → Bool) → ℝ` by reading only coordinates in `B`!
  let w : (ferroX l → Bool) → ℝ := fun η => v.ofLp (fun x => η x.1)
  have hbc := box_casimir_le hb hL.le hside w
  have hquad_edge : ∀ (x y : B),
      dotProduct w ((edgeH x.1 y.1).mulVec w) =
      (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v.ofLp ((edgeHB B x y).mulVec v.ofLp) := by
    intro x y
    rw [edgeH_quad_eq, edgeHB_quad_eq]
    let hsplit : (ferroX l → Bool) ≃ ((B → Bool) × ({z : ferroX l // z ∉ B} → Bool)) :=
      { toFun := fun η => (fun z => η z.1, fun z => η z.1)
        invFun := fun p z => if hz : z ∈ B then p.1 ⟨z, hz⟩ else p.2 ⟨z, hz⟩
        left_inv := fun η => by ext z; by_cases hz : z ∈ B <;> simp [hz]
        right_inv := fun ⟨p1, p2⟩ => by ext ⟨z, hz⟩ <;> simp [hz] }
    rw [Fintype.sum_equiv hsplit _ (fun q => (v.ofLp q.1 - v.ofLp (q.1 ∘ Equiv.swap x y)) ^ 2) fun η => by
      have h1 : w η = v.ofLp (hsplit η).1 := rfl
      have h2 : w (η ∘ Equiv.swap x.1 y.1) = v.ofLp ((hsplit η).1 ∘ Equiv.swap x y) := by
        apply congr_arg v.ofLp; ext ⟨z, hz⟩
        change η (Equiv.swap x.1 y.1 z) = η (Equiv.swap x y ⟨z, hz⟩).1
        simp only [Equiv.swap_apply_def]
        by_cases h1' : z = x.1
        · subst h1'; simp
        · by_cases h2' : z = y.1
          · subst h2'; simp [h1', show y ≠ x from fun h => h1' (congr_arg Subtype.val h)]
          · have h1'' : (⟨z, hz⟩ : B) ≠ x := fun h => h1' (congr_arg Subtype.val h)
            have h2'' : (⟨z, hz⟩ : B) ≠ y := fun h => h2' (congr_arg Subtype.val h)
            simp [h1', h2', h1'', h2'']
      rw [h1, h2]]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcard_c : Fintype.card ({z : ferroX l // z ∉ B} → Bool) = 2 ^ (ferroV l - B.card) := by
      rw [Fintype.card_fun, Fintype.card_bool]
      have : Fintype.card {z : ferroX l // z ∉ B} = (Finset.univ \ B).card := by
        rw [Fintype.card_subtype]; congr 1; ext z; simp
      rw [this, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B), Finset.card_univ, card_ferroX]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_c]
    push_cast; ring
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (ferroV l - B.card) := by positivity
  have hcas_eq : (1 / 2 : ℝ) * ∑ x ∈ B, ∑ y ∈ B, dotProduct w ((edgeH x y).mulVec w) =
      (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v.ofLp (casimirB B v.ofLp) := by
    rw [dotProduct_casimirB_eq_edgeHB]
    have hs : ∑ x ∈ B, ∑ y ∈ B, dotProduct w ((edgeH x y).mulVec w) =
        ∑ x : B, ∑ y : B, (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v.ofLp ((edgeHB B x y).mulVec v.ofLp) := by
      rw [← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort B]
      exact Finset.sum_congr rfl fun y _ => hquad_edge x y
    rw [hs]; simp only [← Finset.mul_sum]; ring
  have hE_sum : ∑ e ∈ boxEdges l a b, dotProduct w ((edgeH e.1 (ferroTip e)).mulVec w) =
      (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := by
    have hE' : E_B = (boxEdges l a b).attach.image fun ⟨e, he⟩ =>
      (⟨e.1, (boxEdges_subset_endpoints hb he).1⟩, ⟨ferroTip e, (boxEdges_subset_endpoints hb he).2⟩) := hE_eq
    rw [hE', graphHB, Matrix.sum_mulVec, dotProduct_sum, Finset.sum_image]
    · rw [Finset.mul_sum, ← Finset.sum_attach (boxEdges l a b)]
      exact Finset.sum_congr rfl fun ⟨e, he⟩ _ => hquad_edge ⟨e.1, (boxEdges_subset_endpoints hb he).1⟩ ⟨ferroTip e, (boxEdges_subset_endpoints hb he).2⟩
    · intro ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h
      exact Subtype.ext (ferroTip_inj (congr_arg Subtype.val (congr_arg Prod.fst h)) (congr_arg Subtype.val (congr_arg Prod.snd h)))
  rw [hcas_eq, hE_sum] at hbc
  have hbc' : dotProduct v.ofLp (casimirB B v.ofLp) ≤
      6 * L ^ 2 * (B.card : ℝ) * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := by
    have : (2 : ℝ) ^ (ferroV l - B.card) * dotProduct v.ofLp (casimirB B v.ofLp) ≤
        (2 : ℝ) ^ (ferroV l - B.card) * (6 * L ^ 2 * (B.card : ℝ) * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp)) := by linarith
    exact le_of_mul_le_mul_left this hpos_pow
  have hcl := casimirB_lower_on_hwSub hp hv
  have hcomb : ((1 / 2 : ℝ) * (p : ℝ) * ((B.card : ℝ) + 1 - (p : ℝ))) * ‖v‖ ^ 2 ≤
      6 * L ^ 2 * (B.card : ℝ) * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := hcl.trans hbc'
  by_cases hB0 : B.card = 0
  · have hp0 : p = 0 := by change 2 * p ≤ B.card at hp; omega
    simp [hp0, graphHB_quad_nonneg]
  · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2p : 2 * (p : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hp
    have hhalf : (B.card : ℝ) / 2 ≤ (B.card : ℝ) + 1 - (p : ℝ) := by linarith
    have hLhs : (p : ℝ) * ((B.card : ℝ) / 4) * ‖v‖ ^ 2 ≤
        6 * L ^ 2 * (B.card : ℝ) * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := by
      calc (p : ℝ) * ((B.card : ℝ) / 4) * ‖v‖ ^ 2
          = ((1 / 2 : ℝ) * (p : ℝ) * ((B.card : ℝ) / 2)) * ‖v‖ ^ 2 := by ring
        _ ≤ ((1 / 2 : ℝ) * (p : ℝ) * ((B.card : ℝ) + 1 - (p : ℝ))) * ‖v‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ ≤ _ := hcomb
    have hdiv : ((p : ℝ) / (24 * L ^ 2)) * ‖v‖ ^ 2 ≤
        dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) := by
      have hden : 0 < 24 * L ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      have hfactor : (p : ℝ) * ‖v‖ ^ 2 * (B.card : ℝ) ≤
          24 * L ^ 2 * dotProduct v.ofLp ((graphHB B E_B).mulVec v.ofLp) * (B.card : ℝ) := by linarith
      have hcancel := le_of_mul_le_mul_right hfactor hBpos
      linarith
    exact hdiv

end Conjectures.EdgePublic.FerroThermalPressureLimits
