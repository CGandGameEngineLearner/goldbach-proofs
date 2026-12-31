import Conjectures.EdgePublic.FerroOrderedDistinctCycleMoments.BlockSpin4

/-
Cubes, reduced torus box states, translation and SU(2) symmetries, and disjoint
tiling helpers for the 3D spin-1/2 Heisenberg ferromagnet on the periodic torus.
Adapted from EDGE-Public (quantum-ferromagnets-cycles-diffusion V01, commit
966754083afb10833d85582cd4d2590ecd8db476).
-/

noncomputable section
namespace FerroODCM

open Equiv Equiv.Perm Finset Function Matrix Filter Topology
open scoped Classical BigOperators Matrix

section Cubes

/- Small spectral and tensor-split helpers used across BlockSpin5 / BlockSpin5b. -/
lemma isHerm_smul {m : Type*} [Fintype m] [DecidableEq m]
    (c : ℝ) {A : Matrix m m ℝ} (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul]
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hA
  rw [hA]

lemma matFun_isHerm {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (matFun A hA f).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact matFun_symm A hA f

lemma matFun_eq_of_eq_herm {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA hA' : A.IsHermitian) (f : ℝ → ℝ) :
    matFun A hA f = matFun A hA' f := by
  rw [matFun_eq_of_diag A hA _ (unitary_mul_transpose A hA') (transpose_mul_unitary A hA')
    hA'.eigenvalues (matFun_id_eq A hA') f]

lemma matFun_eq_of_mat_eq {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (f : ℝ → ℝ) :
    matFun A hA f = matFun B hB f := by
  subst h; exact matFun_eq_of_eq_herm A hA hB f

lemma matFun_comp {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    matFun (matFun A hA f) (matFun_isHerm A hA f) g = matFun A hA (g ∘ f) := by
  rw [matFun_eq_of_diag (matFun A hA f) (matFun_isHerm A hA f) _
    (unitary_mul_transpose A hA) (transpose_mul_unitary A hA)
    (fun i => f (hA.eigenvalues i)) (matFun_apply_eq A hA f) g]
  exact (matFun_apply_eq A hA (g ∘ f)).symm

lemma eig_nn_of_psd {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (hpsd : A.PosSemidef) :
    ∀ i, 0 ≤ hA.eigenvalues i := by
  intro i
  set v : m → ℝ := ⇑(hA.eigenvectorBasis i)
  have hn1 : dotProduct v v = 1 := by
    have hnorm : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hnorm
    rw [dotProduct]; simpa [v, Real.norm_eq_abs, sq_abs, sq] using hnorm
  have he : dotProduct v (A.mulVec v) = hA.eigenvalues i := by
    rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hn1, mul_one]
  rw [← he]
  simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg v

lemma exp_neg_inv_trace_pos {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) :
    0 < (NormedSpace.exp A).trace := by
  rw [← matFun_exp A hA, matFun_trace]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) univ_nonempty

lemma gibbs_state_eq {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix m m ℝ) (hA : A.IsHermitian) :
    let Z := (NormedSpace.exp A).trace
    let ρ := Z⁻¹ • NormedSpace.exp A
    have hρ : ρ.IsHermitian := isHerm_smul Z⁻¹ (by rw [← matFun_exp A hA]; exact matFun_isHerm A hA _)
    negEnt ρ hρ - (ρ * A).trace + Real.log Z = 0 := by
  intro Z ρ hρ
  have hZpos : 0 < Z := exp_neg_inv_trace_pos hA
  have hρ_fun : ρ = matFun A hA (fun x => Z⁻¹ * Real.exp x) := by
    simp only [ρ, ← matFun_exp A hA, ← matFun_smul]
  have hne : negEnt ρ hρ = ∑ i, xlogx (Z⁻¹ * Real.exp (hA.eigenvalues i)) := by
    rw [negEnt, matFun_eq_of_mat_eq ρ (matFun A hA (fun x => Z⁻¹ * Real.exp x))
      hρ (matFun_isHerm A hA _) hρ_fun xlogx, matFun_comp, matFun_trace]
    rfl
  have htr1 : ∑ i, Z⁻¹ * Real.exp (hA.eigenvalues i) = 1 := by
    have h1 := matFun_trace A hA (fun x => Z⁻¹ * Real.exp x)
    rw [← hρ_fun, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hZpos.ne'] at h1
    exact h1.symm
  have hE : (ρ * A).trace =
      ∑ i, (Z⁻¹ * Real.exp (hA.eigenvalues i)) * hA.eigenvalues i := by
    have h1 := matFun_mul A hA (fun x => Z⁻¹ * Real.exp x) id
    rw [← hρ_fun, matFun_id] at h1
    rw [h1, matFun_trace]
    rfl
  rw [hne, hE]
  have hsum : ∑ i, xlogx (Z⁻¹ * Real.exp (hA.eigenvalues i)) =
      (∑ i, (Z⁻¹ * Real.exp (hA.eigenvalues i)) * hA.eigenvalues i) -
      (∑ i, Z⁻¹ * Real.exp (hA.eigenvalues i)) * Real.log Z := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold xlogx
    rw [Real.log_mul (inv_pos.mpr hZpos).ne' (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    ring
  rw [hsum, htr1, one_mul]
  ring

lemma gibbs_state_eig_nn {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix m m ℝ) (hA : A.IsHermitian) :
    let Z := (NormedSpace.exp A).trace
    let ρ := Z⁻¹ • NormedSpace.exp A
    have hρ : ρ.IsHermitian := isHerm_smul Z⁻¹ (by rw [← matFun_exp A hA]; exact matFun_isHerm A hA _)
    ∀ i, 0 ≤ hρ.eigenvalues i := by
  intro Z ρ hρ
  have hZpos : 0 < Z := exp_neg_inv_trace_pos hA
  have hρ_fun : ρ = matFun A hA (fun x => Z⁻¹ * Real.exp x) := by
    simp only [ρ, ← matFun_exp A hA, ← matFun_smul]
  have hpsd : ρ.PosSemidef := by
    rw [hρ_fun]
    exact matFun_posSemidef A hA (fun i => mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le)
  exact eig_nn_of_psd hρ hpsd

def splitConfEquiv {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X) :
    (X → Bool) ≃ (A → Bool) × ({x : X // x ∉ A} → Bool) where
  toFun := fun w => (fun x => w x.1, fun x => w x.1)
  invFun := fun ⟨a, b⟩ x => if hx : x ∈ A then a ⟨x, hx⟩ else b ⟨x, hx⟩
  left_inv := fun w => funext fun x => by by_cases hx : x ∈ A <;> simp [hx]
  right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨x, hx⟩ => by simp [hx])
    (funext fun ⟨x, hx⟩ => by simp [hx])

lemma ptr_comm_left_of_add_comm {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ)
    (M : Matrix (A → Bool) (A → Bool) ℝ)
    (N : Matrix ({x : X // x ∉ A} → Bool) ({x : X // x ∉ A} → Bool) ℝ)
    (hcomm : ρ * (matKron A M 1 + matKron A 1 N) = (matKron A M 1 + matKron A 1 N) * ρ) :
    ptr A ρ * M = M * ptr A ρ := by
  have hadd : ∀ P Q : Matrix (X → Bool) (X → Bool) ℝ, ptr A (P + Q) = ptr A P + ptr A Q :=
    fun P Q => by ext u v; simp [ptr, Finset.sum_add_distrib]
  have h1 := ptr_comm_right A ρ N
  have hc := congrArg (ptr A) hcomm
  rw [mul_add, add_mul, hadd, hadd, h1] at hc
  have h2 := add_right_cancel hc
  let e := splitConfEquiv A
  have he_fst : ∀ u r0, (fun x : A => e.symm (u, r0) x.1) = u := fun u r0 =>
    funext fun ⟨x, hx⟩ => by simp [e, splitConfEquiv, hx]
  have he_snd : ∀ u r0, (fun x : {x : X // x ∉ A} => e.symm (u, r0) x.1) = r0 := fun u r0 =>
    funext fun ⟨x, hx⟩ => by simp [e, splitConfEquiv, hx]
  have he_fst' : ∀ (u : A → Bool) (r0 : {x : X // x ∉ A} → Bool),
      (fun x : A => if hx : x.1 ∈ A then u ⟨x.1, hx⟩ else r0 ⟨x.1, hx⟩) = u :=
    fun u r0 => funext fun ⟨x, hx⟩ => by simp [hx]
  have he_snd' : ∀ (u : A → Bool) (r0 : {x : X // x ∉ A} → Bool),
      (fun x : {x : X // x ∉ A} => if hx : x.1 ∈ A then u ⟨x.1, hx⟩ else r0 ⟨x.1, hx⟩) = r0 :=
    fun u r0 => funext fun ⟨x, hx⟩ => by simp [hx]
  have hL : ptr A (ρ * matKron A M 1) = ptr A ρ * M := by
    ext u v; simp only [ptr, Matrix.mul_apply, matKron, Matrix.one_apply]
    trans ∑ r0, ∑ u', ρ (e.symm (u, r0)) (e.symm (u', r0)) * M u' v
    · refine Finset.sum_congr rfl fun r0 _ => ?_
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_eq_single r0]
      · simp only [he_fst, he_snd, he_fst', he_snd', ite_true, mul_one]; rfl
      · intro r' _ hne; simp [he_snd, he_snd', hne]
      · intro hn; exact (hn (mem_univ r0)).elim
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => (Finset.sum_mul _ _ _).symm
  have hR : ptr A (matKron A M 1 * ρ) = M * ptr A ρ := by
    ext u v; simp only [ptr, Matrix.mul_apply, matKron, Matrix.one_apply]
    trans ∑ r0, ∑ u', M u u' * ρ (e.symm (u', r0)) (e.symm (v, r0))
    · refine Finset.sum_congr rfl fun r0 _ => ?_
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_eq_single r0]
      · simp only [he_fst, he_snd, he_fst', he_snd', ite_true, mul_one]; rfl
      · intro r' _ hne; simp [he_snd, he_snd', hne.symm]
      · intro hn; exact (hn (mem_univ r0)).elim
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => (Finset.mul_sum _ _ _).symm
  rw [← hL, ← hR, h2]

lemma magZ_split {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X) (w : X → Bool) :
    magZ w = magZ (fun x : A => w x.1) + magZ (fun x : {x : X // x ∉ A} => w x.1) := by
  unfold magZ
  rw [← Finset.sum_add_sum_compl A]
  congr 1
  · exact (Finset.sum_coe_sort A _).symm
  · have hc : Aᶜ = univ.filter (fun x => x ∉ A) := by ext x; simp
    rw [hc]
    exact Finset.sum_subtype (univ.filter fun x => x ∉ A) (p := fun x => x ∉ A) (by simp)
      (fun x => if w x then (1 / 2 : ℝ) else -1 / 2)

lemma eq_iff_split {X : Type*} [DecidableEq X] (A : Finset X) (w v : X → Bool) :
    w = v ↔ (fun x : A => w x.1) = (fun x => v x.1) ∧
      (fun x : {x : X // x ∉ A} => w x.1) = (fun x => v x.1) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; funext x
    by_cases hx : x ∈ A
    · exact congrFun h1 ⟨x, hx⟩
    · exact congrFun h2 ⟨x, hx⟩

lemma magMat_matKron_split {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X) :
    magMat (X := X) = matKron A (magMat (X := A)) 1 +
      matKron A 1 (magMat (X := {x : X // x ∉ A})) := by
  ext w v; simp only [magMat, Matrix.add_apply, Matrix.diagonal_apply, matKron, Matrix.one_apply]
  by_cases hw : w = v
  · subst hw; simp [magZ_split A w]
  · simp only [hw, ite_false]
    have hne : (fun x : A => w x.1) ≠ (fun x => v x.1) ∨
        (fun x : {x : X // x ∉ A} => w x.1) ≠ (fun x => v x.1) := by
      by_contra h; push Not at h; exact hw ((eq_iff_split A w v).mpr h)
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]

abbrev Cube (r : ℕ) := Fin 3 → Fin (r + 1)

lemma card_cube (r : ℕ) : Fintype.card (Cube r) = (r + 1) ^ 3 := by
  simp [Cube]

abbrev CubeEdge (r : ℕ) := { p : Cube r × Fin 3 // (p.1 p.2).val + 1 < r + 1 }

def cubeTip {r : ℕ} (e : CubeEdge r) : Cube r :=
  fun i => if h : i = e.1.2 then ⟨(e.1.1 i).val + 1, h ▸ e.2⟩ else e.1.1 i

lemma cubeTip_ne {r : ℕ} (e : CubeEdge r) : cubeTip e ≠ e.1.1 := by
  intro h
  have hi := congrArg Fin.val (congrFun h e.1.2)
  simp [cubeTip] at hi

def cubeSwap {r : ℕ} (e : CubeEdge r) : Perm (Cube r) :=
  Equiv.swap e.1.1 (cubeTip e)

def cubeHam (r : ℕ) : Matrix (Cube r → Bool) (Cube r → Bool) ℝ :=
  spinHam (fun e : CubeEdge r => cubeSwap e)

lemma cubeHam_symm (r : ℕ) : (cubeHam r)ᵀ = cubeHam r :=
  spinHam_symm _ (fun e => by simp [cubeSwap])

lemma cubeHam_isHermitian (r : ℕ) : (cubeHam r).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, cubeHam_symm]

lemma cubeHam_comm_magMat (r : ℕ) : cubeHam r * magMat = magMat * cubeHam r :=
  spinHam_comm_magMat _

lemma cubeHam_comm_Lp (r : ℕ) : cubeHam r * Lp (Cube r) = Lp (Cube r) * cubeHam r := by
  simp only [cubeHam, spinHam, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, permMat_comm_Lp]

lemma cubeHam_comm_Lm (r : ℕ) : cubeHam r * Lm (Cube r) = Lm (Cube r) * cubeHam r := by
  simp only [cubeHam, spinHam, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, permMat_comm_Lm]

lemma cubeHam_comm_Lsq (r : ℕ) : Lsq (Cube r) * cubeHam r = cubeHam r * Lsq (Cube r) := by
  simp only [cubeHam, spinHam, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, Finset.sum_mul, Finset.mul_sum, ← permMat_comm_Lsq]

def cubeZ (β h : ℝ) (r : ℕ) : ℝ :=
  Real.log (NormedSpace.exp ((-β) • cubeHam r + h • magMat)).trace

def boxEmbed (l r : ℕ) (z : Tor l) (x : Cube r) : Tor l :=
  fun i => z i + ((x i).val : ZMod (l + 3))

lemma boxEmbed_injective {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) :
    Function.Injective (boxEmbed l r z) := by
  intro x y hxy
  funext i
  have hi := congrFun hxy i
  simp only [boxEmbed] at hi
  have hi' := add_left_cancel hi
  have hx : (x i).val < l + 3 := lt_of_lt_of_le (x i).isLt (by omega)
  have hy : (y i).val < l + 3 := lt_of_lt_of_le (y i).isLt (by omega)
  have hv := congrArg ZMod.val hi'
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
  exact Fin.ext hv

def boxSet (l r : ℕ) (z : Tor l) : Finset (Tor l) :=
  univ.image (boxEmbed l r z)

lemma card_boxSet {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) :
    (boxSet l r z).card = (r + 1) ^ 3 := by
  rw [boxSet, Finset.card_image_of_injective _ (boxEmbed_injective hr z), card_univ, card_cube]

def boxEquiv {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) : Cube r ≃ boxSet l r z :=
  Equiv.ofBijective (fun x => ⟨boxEmbed l r z x, mem_image_of_mem _ (mem_univ x)⟩)
    ⟨fun x y h => boxEmbed_injective hr z (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by
       obtain ⟨x, _, hx⟩ := mem_image.mp hy
       exact ⟨x, Subtype.ext hx⟩⟩

def boxConfEquiv {l r : ℕ} (hr : r ≤ l + 2) (z : Tor l) :
    (boxSet l r z → Bool) ≃ (Cube r → Bool) :=
  Equiv.arrowCongr (boxEquiv hr z).symm (Equiv.refl Bool)

def torHam (l : ℕ) : Matrix (Tor l → Bool) (Tor l → Bool) ℝ :=
  spinHam (fun e : Edge l => edgeSwap e)

def torState (l : ℕ) (β : ℝ) : Matrix (Tor l → Bool) (Tor l → Bool) ℝ :=
  (NormedSpace.exp ((-β) • torHam l)).trace⁻¹ • NormedSpace.exp ((-β) • torHam l)

lemma torHam_isHermitian (l : ℕ) : (torHam l).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact spinHam_symm _ (fun e => by simp [edgeSwap])

lemma trace_exp_tor_zero_pos (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 < (NormedSpace.exp ((-β) • torHam l)).trace := by
  have h := trace_exp_tor (l := l) β 0
  simp only [zero_smul, add_zero] at h
  rw [torHam, h]
  exact mul_pos (Real.exp_pos _) (tot_wt_pos hβ 0)

lemma torState_isHermitian (l : ℕ) (β : ℝ) :
    (torState l β).IsHermitian := by
  have hA := isHerm_smul (-β) (torHam_isHermitian l)
  exact isHerm_smul _ (by rw [← matFun_exp _ hA]; exact matFun_isHerm _ hA Real.exp)

lemma torState_pos (l : ℕ) (β : ℝ) :
    ∀ i, 0 ≤ (torState_isHermitian l β).eigenvalues i :=
  gibbs_state_eig_nn ((-β) • torHam l) (isHerm_smul (-β) (torHam_isHermitian l))

lemma torState_trace (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) : (torState l β).trace = 1 := by
  rw [torState, Matrix.trace_smul, smul_eq_mul,
    inv_mul_cancel₀ (trace_exp_tor_zero_pos l hβ).ne']

lemma torState_eq_sum_prob (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    torState l β = ∑ σ : Perm (Tor l), (ww l β σ / tot l β (wt 0)) • permMat σ := by
  have htr := trace_exp_tor (l := l) β 0
  simp only [zero_smul, add_zero] at htr
  rw [torState, torHam, htr, exp_spinHam_eq_sum, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [smul_smul]
  congr 1
  have he1 : Real.exp (-3 * (Vol l : ℝ) * β / 2) ≠ 0 := (Real.exp_pos _).ne'
  have he2 : tot l β (wt 0) ≠ 0 := (tot_wt_pos hβ 0).ne'
  field_simp

lemma torState_trace_mul_permMat (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) (τ : Perm (Tor l)) :
    (torState l β * permMat τ).trace =
    av l β 0 (fun σ => (permMat (σ * τ)).trace / (2 : ℝ) ^ numCyc σ) := by
  rw [torState_eq_sum_prob l hβ, Finset.sum_mul, Matrix.trace_sum, av_eq_sum_prob]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, permMat_mul]
  unfold prob
  rw [wt_zero_eq_pow]
  have h2 : (2 : ℝ) ^ numCyc σ ≠ 0 := by positivity
  field_simp

lemma torState_gibbs_eq (l : ℕ) (β : ℝ) :
    negEnt (torState l β) (torState_isHermitian l β) + β * (torState l β * torHam l).trace +
      Real.log (NormedSpace.exp ((-β) • torHam l)).trace = 0 := by
  have h := gibbs_state_eq ((-β) • torHam l) (isHerm_smul (-β) (torHam_isHermitian l))
  dsimp only at h
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at h
  change negEnt ((NormedSpace.exp ((-β) • torHam l)).trace⁻¹ • NormedSpace.exp ((-β) • torHam l)) _ +
    β * (((NormedSpace.exp ((-β) • torHam l)).trace⁻¹ • NormedSpace.exp ((-β) • torHam l)) * torHam l).trace +
    Real.log (NormedSpace.exp ((-β) • torHam l)).trace = 0
  linarith

/- Translation symmetry of torState. -/
def torShift (l : ℕ) (a : Tor l) : Perm (Tor l) :=
  Equiv.addLeft a

lemma permMat_torShift_comm_torHam (l : ℕ) (a : Tor l) :
    permMat (torShift l a) * torHam l = torHam l * permMat (torShift l a) := by
  have hconj : ∀ e : Edge l,
      permMat (torShift l a) * permMat (edgeSwap e) =
      permMat (edgeSwap (a + e.1, e.2)) * permMat (torShift l a) := by
    intro e
    rw [permMat_mul, permMat_mul]
    congr 1; apply Equiv.ext; intro x
    simp only [Perm.mul_apply, torShift, Equiv.coe_addLeft, edgeSwap]
    have htip : a + tip e = tip (a + e.1, e.2) := by
      funext i; simp only [tip, Pi.add_apply]; by_cases hi : i = e.2 <;> simp [hi]
      ring
    by_cases h1 : x = e.1
    · subst h1; rw [Equiv.swap_apply_left, htip, Equiv.swap_apply_left]
    · by_cases h2 : x = tip e
      · subst h2; rw [Equiv.swap_apply_right, htip, Equiv.swap_apply_right]
      · have h1' : a + x ≠ a + e.1 := fun h => h1 (add_left_cancel h)
        have h2' : a + x ≠ tip (a + e.1, e.2) := by
          rw [← htip]; exact fun h => h2 (add_left_cancel h)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
  have hsum : permMat (torShift l a) * ∑ e : Edge l, permMat (edgeSwap e) =
      (∑ e : Edge l, permMat (edgeSwap e)) * permMat (torShift l a) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun e _ => hconj e]
    exact Equiv.sum_comp (Equiv.prodCongr (Equiv.addLeft a) (Equiv.refl (Fin 3)))
      (fun e : Edge l => permMat (edgeSwap e) * permMat (torShift l a))
  unfold torHam spinHam
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, one_mul, hsum]

lemma permMat_torShift_comm_torState (l : ℕ) (β : ℝ) (a : Tor l) :
    permMat (torShift l a) * torState l β = torState l β * permMat (torShift l a) := by
  have hstep : ((-β) • torHam l) * permMat (torShift l a) =
      permMat (torShift l a) * ((-β) • torHam l) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, permMat_torShift_comm_torHam]
  have hA := isHerm_smul (-β) (torHam_isHermitian l)
  have hexp : NormedSpace.exp ((-β) • torHam l) * permMat (torShift l a) =
      permMat (torShift l a) * NormedSpace.exp ((-β) • torHam l) := by
    rw [← matFun_exp _ hA]
    exact matFun_comm ((-β) • torHam l) (permMat (torShift l a)) hA hstep Real.exp
  rw [torState, Matrix.mul_smul, Matrix.smul_mul, hexp.symm]

lemma ptr_boxSet_translate {l r : ℕ} (hr : r ≤ l + 2) (β : ℝ) (z : Tor l) :
    let e : (boxSet l r z → Bool) ≃ (boxSet l r 0 → Bool) :=
      (boxConfEquiv hr z).trans (boxConfEquiv hr 0).symm
    ∀ u v : boxSet l r 0 → Bool,
      ptr (boxSet l r z) (torState l β) (e.symm u) (e.symm v) =
      ptr (boxSet l r 0) (torState l β) u v := by
  intro e u v
  have hmem_iff : ∀ x : Tor l, x ∈ boxSet l r z ↔ x - z ∈ boxSet l r 0 := fun x => by
    constructor
    · intro hm; obtain ⟨y, _, hy⟩ := mem_image.mp hm
      refine mem_image.mpr ⟨y, mem_univ y, funext fun i => ?_⟩
      have hi := congrFun hy i; simp only [boxEmbed, Pi.sub_apply, Pi.zero_apply, zero_add] at hi ⊢
      rw [← hi]; ring
    · intro hm; obtain ⟨y, _, hy⟩ := mem_image.mp hm
      refine mem_image.mpr ⟨y, mem_univ y, funext fun i => ?_⟩
      have hi := congrFun hy i; simp only [boxEmbed, Pi.sub_apply, Pi.zero_apply, zero_add] at hi ⊢
      exact (eq_add_of_sub_eq hi.symm |> fun h' => by rw [h']; ring)
  let er : ({x : Tor l // x ∉ boxSet l r 0} → Bool) ≃ ({x : Tor l // x ∉ boxSet l r z} → Bool) :=
    Equiv.arrowCongr
      { toFun := fun x => ⟨z + x.1, fun hm => x.2 (by
          have := (hmem_iff (z + x.1)).mp hm; rwa [add_sub_cancel_left] at this)⟩
        invFun := fun x => ⟨x.1 - z, fun hm => x.2 ((hmem_iff x.1).mpr hm)⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp)
        right_inv := fun ⟨x, _⟩ => Subtype.ext (by simp) } (Equiv.refl Bool)
  have hρ_conj : ∀ w₁ w₂ : Tor l → Bool,
      torState l β (w₁ ∘ torShift l (-z)) (w₂ ∘ torShift l (-z)) = torState l β w₁ w₂ := by
    intro w₁ w₂
    have hneg := permMat_torShift_comm_torState l β (-z)
    have h1 : permMat (torShift l (-z)) * torState l β * (permMat (torShift l (-z)))ᵀ =
        torState l β := by
      rw [permMat_transpose, hneg, Matrix.mul_assoc, permMat_mul, mul_inv_cancel,
        permMat_one, mul_one]
    have hmul : (permMat (torShift l (-z)) * torState l β * (permMat (torShift l (-z)))ᵀ) w₁ w₂ =
        torState l β (w₁ ∘ torShift l (-z)) (w₂ ∘ torShift l (-z)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [h1] at hmul; exact hmul.symm
  have hcomp_eq : ∀ (a : boxSet l r 0 → Bool) (r0 : {x : Tor l // x ∉ boxSet l r 0} → Bool),
      (fun x : Tor l => if hx : x ∈ boxSet l r z then e.symm a ⟨x, hx⟩ else er r0 ⟨x, hx⟩) =
      (fun x : Tor l => if hx : x ∈ boxSet l r 0 then a ⟨x, hx⟩ else r0 ⟨x, hx⟩) ∘
        torShift l (-z) := by
    intro a r0; funext x
    have hsh : torShift l (-z) x = x - z := by simp [torShift, sub_eq_add_neg, add_comm]
    simp only [Function.comp_apply, hsh]
    by_cases hx : x ∈ boxSet l r z
    · have hx0 : x - z ∈ boxSet l r 0 := (hmem_iff x).mp hx
      simp only [hx, hx0, dite_true]
      obtain ⟨y, _, hy⟩ := mem_image.mp hx
      have hye : (boxEquiv hr z).symm ⟨x, hx⟩ = y :=
        (boxEquiv hr z).symm_apply_eq.mpr (Subtype.ext hy.symm)
      have hsub : (boxEquiv hr 0) ((boxEquiv hr z).symm ⟨x, hx⟩) = ⟨x - z, hx0⟩ := by
        rw [hye]; apply Subtype.ext; funext i
        have hi := congrFun hy i
        simp only [boxEmbed] at hi
        change boxEmbed l r 0 y i = x i - z i
        simp only [boxEmbed, Pi.zero_apply, zero_add]
        rw [← hi]; ring
      change a ((boxEquiv hr 0) ((boxEquiv hr z).symm ⟨x, hx⟩)) = a ⟨x - z, hx0⟩
      rw [hsub]
    · have hx0 : x - z ∉ boxSet l r 0 := fun hm => hx ((hmem_iff x).mpr hm)
      simp only [hx, hx0, dite_false]
      rfl
  simp only [ptr]
  rw [← er.sum_comp]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  rw [hcomp_eq u r0, hcomp_eq v r0, hρ_conj]

/- Reindex a reduced trace onto `Cube r` via `boxConfEquiv`. -/
def cubeState (l r : ℕ) (hr : r ≤ l + 2) (β : ℝ) (z : Tor l) :
    Matrix (Cube r → Bool) (Cube r → Bool) ℝ :=
  fun u v => ptr (boxSet l r z) (torState l β) (boxConfEquiv hr z |>.symm u)
    (boxConfEquiv hr z |>.symm v)

lemma cubeState_eq_zero {l r : ℕ} (hr : r ≤ l + 2) (β : ℝ) (z : Tor l) :
    cubeState l r hr β z = cubeState l r hr β 0 := by
  funext u v
  have h := ptr_boxSet_translate hr β z ((boxConfEquiv hr 0).symm u) ((boxConfEquiv hr 0).symm v)
  have hsymm : ∀ w : Cube r → Bool,
      ((boxConfEquiv hr z).trans (boxConfEquiv hr 0).symm).symm ((boxConfEquiv hr 0).symm w) =
      (boxConfEquiv hr z).symm w := fun w => by simp
  simpa only [cubeState, hsymm] using h

lemma cubeState_isHermitian {l r : ℕ} (hr : r ≤ l + 2) (β : ℝ) (z : Tor l) :
    (cubeState l r hr β z).IsHermitian := by
  set B := boxSet l r z
  set P := ptr B (torState l β)
  have hp : Pᵀ = P := by
    have h := ptr_isHermitian B (torState l β) (torState_isHermitian l β)
    simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using h
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext u v
  exact congrFun (congrFun hp ((boxConfEquiv hr z).symm u)) ((boxConfEquiv hr z).symm v)

lemma cubeState_pos {l r : ℕ} (hr : r ≤ l + 2) (β : ℝ) (z : Tor l) :
    ∀ i, 0 ≤ (cubeState_isHermitian hr β z).eigenvalues i := by
  have hpp := ptr_posSemidef (boxSet l r z) (torState l β)
    (torState_isHermitian l β) (torState_pos l β)
  have hpsd_p := matFun_posSemidef _ (ptr_isHermitian (boxSet l r z) (torState l β)
    (torState_isHermitian l β)) (f := id) hpp
  rw [matFun_id] at hpsd_p
  refine eig_nn_of_psd (cubeState_isHermitian hr β z)
    (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (cubeState_isHermitian hr β z) fun v => ?_)
  let v' : (boxSet l r z → Bool) → ℝ := v ∘ boxConfEquiv hr z
  have heq : star v ⬝ᵥ (cubeState l r hr β z).mulVec v =
      star v' ⬝ᵥ (ptr (boxSet l r z) (torState l β)).mulVec v' := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, cubeState, v', Function.comp_apply]
    rw [← (boxConfEquiv hr z).symm.sum_comp]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Equiv.apply_symm_apply]
    congr 1; rw [← (boxConfEquiv hr z).symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
  rw [heq]; exact hpsd_p.dotProduct_mulVec_nonneg v'

lemma cubeState_trace {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    (cubeState l r hr β z).trace = 1 := by
  have h1 : (cubeState l r hr β z).trace = (ptr (boxSet l r z) (torState l β)).trace := by
    change ∑ u : Cube r → Bool, ptr (boxSet l r z) (torState l β)
        ((boxConfEquiv hr z).symm u) ((boxConfEquiv hr z).symm u) =
      ∑ u : boxSet l r z → Bool, ptr (boxSet l r z) (torState l β) u u
    exact (boxConfEquiv hr z).symm.sum_comp (fun u => ptr (boxSet l r z) (torState l β) u u)
  rw [h1, ptr_trace, torState_trace l hβ]

lemma cubeState_negEnt_eq {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    negEnt (cubeState l r hr β z) (cubeState_isHermitian hr β z) =
    negEnt (ptr (boxSet l r z) (torState l β))
      (ptr_isHermitian (boxSet l r z) (torState l β) (torState_isHermitian l β)) := by
  obtain ⟨_, _, _, heq⟩ := negEnt_reindex (boxConfEquiv hr z)
    (ptr (boxSet l r z) (torState l β))
    (ptr_isHermitian (boxSet l r z) (torState l β) (torState_isHermitian l β))
    (ptr_posSemidef (boxSet l r z) (torState l β) (torState_isHermitian l β) (torState_pos l β))
    ((ptr_trace _ _).trans (torState_trace l hβ))
    (cubeState l r hr β z) (fun _ _ => rfl)
  exact heq

lemma cubeState_comm_magMat {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    cubeState l r hr β z * magMat = magMat * cubeState l r hr β z := by
  have hρ_comm : torState l β * magMat = magMat * torState l β := by
    rw [torState_eq_sum_prob l hβ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, permMat_comm_magMat]
  have hp_comm := ptr_comm_left_of_add_comm (boxSet l r z) (torState l β)
    (magMat (X := boxSet l r z)) (magMat (X := {x : Tor l // x ∉ boxSet l r z}))
    (magMat_matKron_split (boxSet l r z) ▸ hρ_comm)
  ext u v
  have he := congrFun (congrFun hp_comm ((boxConfEquiv hr z).symm u)) ((boxConfEquiv hr z).symm v)
  simp only [magMat, Matrix.mul_diagonal, Matrix.diagonal_mul, cubeState] at he ⊢
  have hmz : ∀ w : Cube r → Bool, magZ ((boxConfEquiv hr z).symm w) = magZ w := fun w => by
    unfold magZ
    exact (boxEquiv hr z).symm.sum_comp (fun x => if w x then (1 / 2 : ℝ) else -1 / 2)
  rw [hmz u, hmz v] at he
  exact he

lemma spinFlip_add_split {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X)
    (b : Bool) :
    (fun (w v : X → Bool) => ∑ x : X, if v x = b ∧ w = spinFlip v x then (1 : ℝ) else 0) =
    matKron A (fun u v => ∑ x : A, if v x = b ∧ u = spinFlip v x then (1 : ℝ) else 0) 1 +
    matKron A 1 (fun u v => ∑ x : {x : X // x ∉ A}, if v x = b ∧ u = spinFlip v x then (1 : ℝ) else 0) := by
  ext w v
  simp only [Matrix.add_apply, matKron, Matrix.one_apply]
  have h1 : (∑ x : X, if v x = b ∧ w = spinFlip v x then (1 : ℝ) else 0) =
      (∑ x ∈ A, if v x = b ∧ w = spinFlip v x then (1 : ℝ) else 0) +
      (∑ x ∈ Aᶜ, if v x = b ∧ w = spinFlip v x then (1 : ℝ) else 0) :=
    (Finset.sum_add_sum_compl A _).symm
  rw [h1]; congr 1
  · by_cases hrest : (fun x : {x : X // x ∉ A} => w x.1) = (fun x => v x.1)
    · rw [ite_eq_left hrest, mul_one, ← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => ?_
      have heq : w = spinFlip v x ↔
          (fun y : A => w y.1) = spinFlip (fun y : A => v y.1) ⟨x, hx⟩ := by
        constructor
        · intro h; funext ⟨y, hy⟩; have := congrFun h y
          by_cases hxy : y = x
          · subst hxy; simpa [spinFlip] using this
          · simpa [spinFlip, hxy] using this
        · intro h; funext y
          by_cases hy : y ∈ A
          · have := congrFun h ⟨y, hy⟩
            by_cases hxy : y = x
            · subst hxy; simpa [spinFlip] using this
            · simpa [spinFlip, hxy] using this
          · have hne : y ≠ x := fun h => hy (h ▸ hx)
            simpa [spinFlip, hne] using congrFun hrest ⟨y, hy⟩
      simp [heq]
    · rw [ite_eq_right hrest, mul_zero]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [ite_eq_right]; rintro ⟨_, hw⟩
      apply hrest; funext ⟨y, hy⟩
      have hne : y ≠ x := fun h => hy (h ▸ hx)
      simpa [spinFlip, hne] using congrFun hw y
  · by_cases hrest : (fun x : A => w x.1) = (fun x => v x.1)
    · rw [ite_eq_left hrest, one_mul]
      have hc : Aᶜ = univ.filter (fun x => x ∉ A) := by ext x; simp
      rw [hc]
      trans ∑ x : {x : X // x ∉ A}, if v x.1 = b ∧ w = spinFlip v x.1 then (1 : ℝ) else 0
      · exact Finset.sum_subtype (univ.filter fun x => x ∉ A) (p := fun x => x ∉ A) (by simp)
          (fun x => if v x = b ∧ w = spinFlip v x then (1 : ℝ) else 0)
      refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ => ?_
      have heq : w = spinFlip v x ↔
          (fun y : {x : X // x ∉ A} => w y.1) =
          spinFlip (fun y : {x : X // x ∉ A} => v y.1) ⟨x, hx⟩ := by
        constructor
        · intro h; funext ⟨y, hy⟩; have := congrFun h y
          by_cases hxy : y = x
          · subst hxy; simpa [spinFlip] using this
          · simpa [spinFlip, hxy] using this
        · intro h; funext y
          by_cases hy : y ∈ A
          · have hne : y ≠ x := fun h => hx (h ▸ hy)
            simpa [spinFlip, hne] using congrFun hrest ⟨y, hy⟩
          · have := congrFun h ⟨y, hy⟩
            by_cases hxy : y = x
            · subst hxy; simpa [spinFlip] using this
            · simpa [spinFlip, hxy] using this
      simp [heq]
    · rw [ite_eq_right hrest, zero_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x ∉ A := Finset.mem_compl.mp hx
      rw [ite_eq_right]; rintro ⟨_, hw⟩
      apply hrest; funext ⟨y, hy⟩
      have hne : y ≠ x := fun h => hx' (h ▸ hy)
      simpa [spinFlip, hne] using congrFun hw y

lemma cubeState_comm_Lp {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    cubeState l r hr β z * Lp (Cube r) = Lp (Cube r) * cubeState l r hr β z := by
  have hρ_Lp : torState l β * Lp (Tor l) = Lp (Tor l) * torState l β := by
    rw [torState_eq_sum_prob l hβ, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, permMat_comm_Lp]
  have hsplit : Lp (Tor l) = matKron (boxSet l r z) (Lp (boxSet l r z)) 1 +
      matKron (boxSet l r z) 1 (Lp {x : Tor l // x ∉ boxSet l r z}) :=
    spinFlip_add_split (boxSet l r z) false
  have hp_comm := ptr_comm_left_of_add_comm (boxSet l r z) (torState l β)
    (Lp (boxSet l r z)) (Lp {x : Tor l // x ∉ boxSet l r z}) (hsplit ▸ hρ_Lp)
  have hLp_re : ∀ a b : Cube r → Bool,
      Lp (boxSet l r z) ((boxConfEquiv hr z).symm a) ((boxConfEquiv hr z).symm b) = Lp (Cube r) a b := by
    intro a b; simp only [Lp]
    rw [← (boxEquiv hr z).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : (boxConfEquiv hr z).symm b (boxEquiv hr z x) = b x := by simp [boxConfEquiv]
    have h2 : (boxConfEquiv hr z).symm a = spinFlip ((boxConfEquiv hr z).symm b) (boxEquiv hr z x) ↔
        a = spinFlip b x := by
      constructor
      · intro h; funext y; have := congrFun h (boxEquiv hr z y)
        by_cases hxy : y = x
        · subst hxy; simpa [spinFlip, boxConfEquiv] using this
        · have hne : boxEquiv hr z y ≠ boxEquiv hr z x := fun h' => hxy ((boxEquiv hr z).injective h')
          simpa [spinFlip, hxy, hne, boxConfEquiv] using this
      · intro h; funext y; have := congrFun h ((boxEquiv hr z).symm y)
        by_cases hxy : (boxEquiv hr z).symm y = x
        · have hy : y = boxEquiv hr z x := (boxEquiv hr z).symm_apply_eq.mp hxy
          subst hy; simpa [spinFlip, boxConfEquiv] using this
        · have hne : y ≠ boxEquiv hr z x := fun h' => hxy ((boxEquiv hr z).symm_apply_eq.mpr h')
          simpa [spinFlip, hxy, hne, boxConfEquiv] using this
    simp [h1, h2]
  ext u v
  have he := congrFun (congrFun hp_comm ((boxConfEquiv hr z).symm u)) ((boxConfEquiv hr z).symm v)
  simp only [Matrix.mul_apply, cubeState] at he ⊢
  rw [← (boxConfEquiv hr z).symm.sum_comp] at he
  rw [← (boxConfEquiv hr z).symm.sum_comp] at he
  simpa [hLp_re] using he

lemma cubeState_comm_Lm {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    cubeState l r hr β z * Lm (Cube r) = Lm (Cube r) * cubeState l r hr β z := by
  have ht := congrArg Matrix.transpose (cubeState_comm_Lp hr hβ z)
  have hρT : (cubeState l r hr β z)ᵀ = cubeState l r hr β z := by
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using cubeState_isHermitian hr β z
  simpa only [transpose_mul, hρT, show (Lp (Cube r))ᵀ = Lm (Cube r) from rfl] using ht.symm

lemma cubeState_comm_Lsq {l r : ℕ} (hr : r ≤ l + 2) {β : ℝ} (hβ : 0 ≤ β) (z : Tor l) :
    Lsq (Cube r) * cubeState l r hr β z = cubeState l r hr β z * Lsq (Cube r) := by
  rw [Lsq_eq_alt]
  have h1 := cubeState_comm_Lp hr hβ z
  have h2 := cubeState_comm_Lm hr hβ z
  have h3 := cubeState_comm_magMat hr hβ z
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  have a1 : Lp (Cube r) * Lm (Cube r) * cubeState l r hr β z =
      cubeState l r hr β z * (Lp (Cube r) * Lm (Cube r)) := by
    rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc]
  have a2 : magMat * magMat * cubeState l r hr β z =
      cubeState l r hr β z * (magMat * magMat) := by
    rw [Matrix.mul_assoc, ← h3, ← Matrix.mul_assoc, ← h3, Matrix.mul_assoc]
  rw [a1, a2, ← h3]

/- Disjoint cube tiling of `Tor l`. -/
def tileOrigin (l r : ℕ) (u : Fin 3 → Fin ((l + 3) / (r + 1))) : Tor l :=
  fun i => (((u i).val * (r + 1) : ℕ) : ZMod (l + 3))

lemma tile_disjoint {l r : ℕ} (hr : r ≤ l + 2)
    (u v : Fin 3 → Fin ((l + 3) / (r + 1))) (hne : u ≠ v) :
    Disjoint (boxSet l r (tileOrigin l r u)) (boxSet l r (tileOrigin l r v)) := by
  rw [Finset.disjoint_left]
  intro y hyu hyv
  obtain ⟨x₁, _, hx₁⟩ := mem_image.mp hyu
  obtain ⟨x₂, _, hx₂⟩ := mem_image.mp hyv
  apply hne; funext i
  have h1 : (((u i).val * (r + 1) : ℕ) : ZMod (l + 3)) + ((x₁ i).val : ZMod (l + 3)) = y i :=
    congrFun hx₁ i
  have h2 : (((v i).val * (r + 1) : ℕ) : ZMod (l + 3)) + ((x₂ i).val : ZMod (l + 3)) = y i :=
    congrFun hx₂ i
  have hmod : (((u i).val * (r + 1) + (x₁ i).val : ℕ) : ZMod (l + 3)) =
      (((v i).val * (r + 1) + (x₂ i).val : ℕ) : ZMod (l + 3)) := by
    simpa [Nat.cast_add] using h1.trans h2.symm
  have hb1 : (u i).val * (r + 1) + (x₁ i).val < l + 3 := by
    have hq := (u i).isLt
    have hx := (x₁ i).isLt
    have : (u i).val + 1 ≤ (l + 3) / (r + 1) := by omega
    have hdiv := Nat.mul_div_le (l + 3) (r + 1)
    nlinarith
  have hb2 : (v i).val * (r + 1) + (x₂ i).val < l + 3 := by
    have hq := (v i).isLt
    have hx := (x₂ i).isLt
    have : (v i).val + 1 ≤ (l + 3) / (r + 1) := by omega
    have hdiv := Nat.mul_div_le (l + 3) (r + 1)
    nlinarith
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hb1, ZMod.val_natCast_of_lt hb2] at hval
  have hx1 : (x₁ i).val < r + 1 := (x₁ i).isLt
  have hx2 : (x₂ i).val < r + 1 := (x₂ i).isLt
  exact Fin.ext (by nlinarith)

lemma trace_mul_self_psd_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (ρ P : Matrix m m ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i)
    (hPT : Pᵀ = P) : 0 ≤ (ρ * (P * P)).trace := by
  have hρ_psd := matFun_posSemidef ρ hρ (f := id) hnn
  rw [matFun_id] at hρ_psd
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ * P) P, ← Matrix.mul_assoc]
  refine Finset.sum_nonneg fun w _ => ?_
  let e : m → ℝ := Pi.single w 1
  have he : dotProduct e ((P * ρ * P).mulVec e) = (P * ρ * P).diag w := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.diag_apply]
  rw [← he, Matrix.mul_assoc P, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hvt : e ᵥ* P = P.mulVec e := by
    funext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm,
      show ∀ u v, P u v = P v u from fun u v => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hPT v) u]
  rw [hvt, ← Matrix.mulVec_mulVec]
  simpa [star_trivial] using hρ_psd.dotProduct_mulVec_nonneg (P.mulVec e)

lemma sum_swap_psd {X : Type*} [Fintype X] [DecidableEq X] (a b : X)
    (ρ : Matrix (X → Bool) (X → Bool) ℝ) (hρ : ρ.IsHermitian) (hnn : ∀ i, 0 ≤ hρ.eigenvalues i) :
    0 ≤ (ρ * ((1 : Matrix (X → Bool) (X → Bool) ℝ) - permMat (Equiv.swap a b))).trace := by
  set P := (1 : Matrix (X → Bool) (X → Bool) ℝ) - permMat (Equiv.swap a b)
  have hPT : Pᵀ = P := by simp [P, permMat_transpose]
  have hP2 : P * P = (2 : ℝ) • P := by
    simp only [P, sub_mul, mul_sub, one_mul, mul_one, permMat_mul, Equiv.swap_mul_self, permMat_one]
    module
  have hPSD : P = (1 / 2 : ℝ) • (P * P) := by rw [hP2, smul_smul]; norm_num
  rw [hPSD, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  exact mul_nonneg (by norm_num) (trace_mul_self_psd_nonneg ρ P hρ hnn hPT)

end Cubes

end FerroODCM
end
