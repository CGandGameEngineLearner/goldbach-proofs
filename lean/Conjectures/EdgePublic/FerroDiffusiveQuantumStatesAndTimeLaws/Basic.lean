import Mathlib
import Conjectures.EdgePublic.FerroSpinGapUniformSectors
import Conjectures.EdgePublic.FerroThermalTraceUniformBound

/-
Core definitions, spectral representation of heat and unitary propagators,
SU(2) top-projection identities, trace equalities, and uniform exponential
sector tails for FerroDiffusiveQuantumStatesAndTimeLaws.
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

abbrev X (l : ℕ) := Fin 3 → ZMod (l + 3)
abbrev E (l : ℕ) := X l × Fin 3
abbrev V (l : ℕ) := (l + 3) ^ 3
abbrev R (l : ℕ) : ℝ := (l : ℝ) + 3
abbrev Q (l : ℕ) := Finset (X l)
abbrev M (l : ℕ) := Matrix (Q l) (Q l) ℂ
abbrev K := Fin 3 → ℤ
abbrev O := K →₀ ℕ
abbrev Tor3 := Fin 3 → ℝ
open Conjectures.EdgePublic.FerroThermalTraceUniformBound

def tip {l : ℕ} (e : E l) : X l := fun i => e.1 i + if i = e.2 then 1 else 0

def ex {l : ℕ} (A : M l) : M l := ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) • A ^ n

def H (l : ℕ) : M l :=
  Matrix.of fun A B : Q l =>
    (1 / 2 : ℂ) * ∑ e : E l,
      ((if A = B then (1 : ℂ) else 0) -
        (if A.image (Equiv.swap e.1 (tip e)) = B then (1 : ℂ) else 0))

def heat (l : ℕ) (t : ℝ) : M l := ex (((-t * R l ^ 2 : ℝ) : ℂ) • H l)

def unitU (l : ℕ) (s : ℝ) : M l := ex ((Complex.I * ((s * R l ^ 2 : ℝ) : ℂ)) • H l)

def top {l : ℕ} (p : ℕ) (A B : Q l) : ℝ :=
  ∑ j ∈ Finset.range (p + 1),
    (-1 : ℝ) ^ j * ((((A ∩ B).card.choose (p - j)) : ℕ) : ℝ) /
      ((((V l - 2 * p + j + 1).choose j) : ℕ) : ℝ)

def rho (sel : Bool) (t b : ℝ) (l : ℕ) : M l :=
  Matrix.of fun A B : Q l =>
    if sel then
      if A.card = B.card ∧ 2 * A.card ≤ V l then
        (((V l : ℝ) - 2 * A.card + 1 : ℝ) : ℂ) / Matrix.trace (heat l t) *
          ∑ C ∈ (Finset.univ : Q l).powersetCard A.card,
            (top A.card A C : ℂ) * heat l t C B
      else 0
    else
      (Real.exp (-b * A.card) : ℂ) * heat l t A B /
        (∑ C : Q l, (Real.exp (-b * C.card) : ℂ) * heat l t C C)

def sample {l : ℕ} (x : X l) : Tor3 := fun i => ((x i).val : ℝ) / R l

def create (l : ℕ) (f : Tor3 → ℂ) : M l :=
  Matrix.of fun A B : Q l =>
    (Real.sqrt (V l : ℝ) : ℂ)⁻¹ * ∑ x : X l,
      if x ∉ B ∧ A = insert x B then f (sample x) else 0

def dens (l : ℕ) (f : Tor3 → ℂ) : M l :=
  Matrix.of fun A B : Q l => if A = B then ∑ x ∈ A, f (sample x) else 0

def op (l : ℕ) (j : Fin 3) (f : Tor3 → ℂ) : M l :=
  if j = 0 then create l f
  else if j = 1 then (create l f).conjTranspose
  else dens l f

lemma card_X (l : ℕ) : Fintype.card (X l) = V l := by
  simp [X, V, ZMod.card]

lemma V_eq_R_pow (l : ℕ) : (V l : ℝ) = R l ^ 3 := by
  unfold V R; push_cast; ring

lemma R_pos (l : ℕ) : 0 < R l := by unfold R; positivity
lemma V_pos (l : ℕ) : 0 < V l := by unfold V; positivity
lemma V_real_pos (l : ℕ) : (0 : ℝ) < V l := Nat.cast_pos.mpr (V_pos l)

/-! ### Entrywise convergence of `ex` (zero `NormedSpace.exp` instance clashes) -/

lemma ex_summable_entry {l : ℕ} (A : M l) :
    Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) := by
  let S : ℝ := ∑ B : Q l, ∑ C : Q l, ‖A B C‖
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hent : ∀ (n : ℕ) (B C : Q l), ‖(A ^ n) B C‖ ≤ (max S 1) ^ n := fun n => by
    induction n with
    | zero =>
      intro B C; simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ n ih =>
      intro B C
      rw [pow_succ', Matrix.mul_apply]
      calc ‖∑ D : Q l, A B D * (A ^ n) D C‖
          ≤ ∑ D : Q l, ‖A B D‖ * ‖(A ^ n) D C‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun D _ => (norm_mul _ _).le)
        _ ≤ ∑ D : Q l, ‖A B D‖ * (max S 1) ^ n :=
            Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (ih D C) (norm_nonneg _)
        _ = (∑ D : Q l, ‖A B D‖) * (max S 1) ^ n := (Finset.sum_mul _ _ _).symm
        _ ≤ max S 1 * (max S 1) ^ n := mul_le_mul_of_nonneg_right
            ((Finset.single_le_sum (fun B' _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ B)).trans
              (le_max_left S 1)) (by positivity)
        _ = (max S 1) ^ (n + 1) := (pow_succ' _ _).symm
  refine Pi.summable.mpr fun B => Pi.summable.mpr fun C => ?_
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (max S 1)) fun n => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hent n B C) (by positivity)

lemma ex_apply {l : ℕ} (A : M l) (B C : Q l) :
    ex A B C = ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * (A ^ n) B C := by
  unfold ex
  have hsum := ex_summable_entry A
  have hcont : Continuous (fun Y : M l => Y B C) := (continuous_apply C).comp (continuous_apply B)
  let ev : M l →+ ℂ := { toFun := fun Y => Y B C, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hm := hsum.hasSum.map ev hcont
  exact hm.tsum_eq.symm

lemma H_isHermitian (l : ℕ) : (H l).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, H, Matrix.of_apply]
  rw [star_mul, show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num, mul_comm, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [star_sub]
  have h2 : (B.image (Equiv.swap e.1 (tip e)) = A) ↔ (A.image (Equiv.swap e.1 (tip e)) = B) := by
    constructor <;> intro heq <;> subst heq <;> ext x <;> simp [Finset.mem_image]
  congr 1
  · by_cases h : A = B <;> simp [h, eq_comm]
  · by_cases h : A.image (Equiv.swap e.1 (tip e)) = B <;> simp [h2, h]

lemma H_card_eq_zero {l : ℕ} {A B : Q l} (h : A.card ≠ B.card) : H l A B = 0 := by
  simp only [H, Matrix.of_apply]
  suffices ∑ e : E l, ((if A = B then (1 : ℂ) else 0) -
      if A.image (Equiv.swap e.1 (tip e)) = B then 1 else 0) = 0 by rw [this, mul_zero]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h1 : A ≠ B := fun he => h (congrArg Finset.card he)
  have h2 : A.image (Equiv.swap e.1 (tip e)) ≠ B := fun he => by
    apply h; rw [← he, Finset.card_image_of_injective _ (Equiv.swap e.1 (tip e)).injective]
  simp [h1, h2]

lemma H_block {l p : ℕ} (A B : FerroSpinGap.HSec l p) :
    H l A.1 B.1 = ((FerroSpinGap.HMat l p A B : ℝ) : ℂ) := by
  simp only [H, Matrix.of_apply, FerroSpinGap.HMat_eq_sum, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sub_apply, Matrix.one_apply, FerroSpinGap.permMat, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_sub]
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : (A = B) ↔ (A.1 = B.1) := Subtype.ext_iff
  have h2 : (FerroSpinGap.permAction (Equiv.swap e.1 (FerroSpinGap.tip e)) B = A) ↔
      (A.1.image (Equiv.swap e.1 (tip e)) = B.1) := by
    constructor
    · intro h; have hv := congrArg Subtype.val h
      change B.1.image (Equiv.swap e.1 (tip e)) = A.1 at hv
      rw [← hv]; ext x; simp [Finset.mem_image]
    · intro h; apply Subtype.ext
      change B.1.image (Equiv.swap e.1 (tip e)) = A.1
      rw [← h]; ext x; simp [Finset.mem_image]
  congr 1
  · by_cases he : A.1 = B.1 <;> simp [h1, he]
  · by_cases he : A.1.image (Equiv.swap e.1 (tip e)) = B.1 <;> simp [h2, he]

lemma H_pow_card_eq_zero {l n : ℕ} {A B : Q l} (h : A.card ≠ B.card) : (H l ^ n) A B = 0 := by
  induction n generalizing A with
  | zero =>
    have hne : A ≠ B := fun he => h (congrArg Finset.card he)
    simp [hne]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    by_cases hC : A.card = C.card
    · rw [ih (by omega), mul_zero]
    · rw [H_card_eq_zero hC, zero_mul]

lemma H_pow_block {l p n : ℕ} (A B : FerroSpinGap.HSec l p) :
    (H l ^ n) A.1 B.1 = (((FerroSpinGap.HMat l p ^ n) A B : ℝ) : ℂ) := by
  induction n generalizing A with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
    by_cases h : A.1 = B.1 <;> simp [h]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
    have hsub : ∑ C : Q l, H l A.1 C * (H l ^ n) C B.1 =
        ∑ C ∈ Finset.univ.filter (fun C : Q l => C.card = p), H l A.1 C * (H l ^ n) C B.1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun C _ hC => ?_
      have hne : C.card ≠ p := fun he => hC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      rw [H_pow_card_eq_zero (by rw [B.2]; exact hne), mul_zero]
    rw [hsub]
    refine Finset.sum_bij (fun C hC => ⟨C, (Finset.mem_filter.mp hC).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun C _ => ⟨C.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩, rfl⟩)
      fun C hC => by
        rw [H_block A ⟨C, (Finset.mem_filter.mp hC).2⟩, ih ⟨C, (Finset.mem_filter.mp hC).2⟩,
          Complex.ofReal_mul]

lemma ex_smul_H_card_eq_zero {l : ℕ} (c : ℂ) {A B : Q l} (h : A.card ≠ B.card) :
    ex (c • H l) A B = 0 := by
  rw [ex_apply]
  have hz : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * ((c • H l) ^ n) A B) = fun _ => 0 :=
    funext fun n => by rw [smul_pow, Matrix.smul_apply, H_pow_card_eq_zero h, smul_zero, mul_zero]
  rw [hz, tsum_zero]

/-! ### Sector spectral decomposition of `ex (c • H l)` -/

def secMat (l p : ℕ) (c : ℂ) : Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℂ :=
  fun A B => ex (c • H l) A.1 B.1

def heatSec (l p : ℕ) (t : ℝ) : Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℂ :=
  secMat l p (((-t * R l ^ 2 : ℝ) : ℂ))

def unitSec (l p : ℕ) (s : ℝ) : Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℂ :=
  secMat l p (Complex.I * ((s * R l ^ 2 : ℝ) : ℂ))

lemma secMat_apply_eigen {l p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (FerroSpinGap.Vec l p)) (lam : ι → ℝ) (c : ℂ)
    (heig : ∀ i, FerroSpinGap.HMat l p *ᵥ (b i).ofLp = lam i • (b i).ofLp)
    (A B : FerroSpinGap.HSec l p) :
    secMat l p c A B =
      ∑ i : ι, Complex.exp (c * (lam i : ℂ)) * ((b i).ofLp A : ℂ) * ((b i).ofLp B : ℂ) := by
  have hpow : ∀ n : ℕ, (FerroSpinGap.HMat l p ^ n) A B =
      ∑ i : ι, (lam i) ^ n * (b i).ofLp A * (b i).ofLp B := fun n => by
    have hvec : ∀ i, (FerroSpinGap.HMat l p ^ n) *ᵥ (b i).ofLp = (lam i) ^ n • (b i).ofLp := fun i => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig i, smul_smul, pow_succ]
    let δB : FerroSpinGap.Vec l p := FerroSpinGap.toEuc l p (Pi.single B 1)
    have hcoeff : ∀ i, b.repr δB i = (b i).ofLp B := fun i => by
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [δB, dotProduct, Pi.single_apply]
    have hsum : (Pi.single B (1 : ℝ) : FerroSpinGap.HSec l p → ℝ) =
        ∑ i : ι, (b i).ofLp B • (b i).ofLp := by
      have h1 := congrArg (FerroSpinGap.toEuc l p).symm (b.sum_repr δB).symm
      rw [map_sum] at h1
      simpa [δB, hcoeff] using h1
    have hmat : ((FerroSpinGap.HMat l p ^ n) *ᵥ Pi.single B 1) A = (FerroSpinGap.HMat l p ^ n) A B := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hmat, hsum, Matrix.mulVec_sum]
    simp only [Finset.sum_apply, Matrix.mulVec_smul, hvec, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold secMat
  rw [ex_apply]
  have hs : ∀ i : ι, HasSum (fun n : ℕ =>
      ((n.factorial : ℂ)⁻¹) * (c * (lam i : ℂ)) ^ n * (((b i).ofLp A : ℂ) * ((b i).ofLp B : ℂ)))
      (Complex.exp (c * (lam i : ℂ)) * (((b i).ofLp A : ℂ) * ((b i).ofLp B : ℂ))) := fun i => by
    have he := NormedSpace.expSeries_div_hasSum_exp (c * (lam i : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at he
    refine (he.mul_right (((b i).ofLp A : ℂ) * ((b i).ofLp B : ℂ))).congr_fun fun n => ?_
    ring
  have htot := hasSum_sum (s := Finset.univ) fun i _ => hs i
  have hcongr : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * ((c • H l) ^ n) A.1 B.1) =
      fun n : ℕ => ∑ i : ι, ((n.factorial : ℂ)⁻¹) * (c * (lam i : ℂ)) ^ n *
        (((b i).ofLp A : ℂ) * ((b i).ofLp B : ℂ)) := funext fun n => by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, H_pow_block A B, hpow n,
      Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rw [mul_pow]; ring
  rw [hcongr, htot.tsum_eq]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma heatSec_apply_eigen {l p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (FerroSpinGap.Vec l p)) (lam : ι → ℝ) (t : ℝ)
    (heig : ∀ i, FerroSpinGap.HMat l p *ᵥ (b i).ofLp = lam i • (b i).ofLp)
    (A B : FerroSpinGap.HSec l p) :
    heatSec l p t A B =
      ((∑ i : ι, Real.exp (-t * R l ^ 2 * lam i) * (b i).ofLp A * (b i).ofLp B : ℝ) : ℂ) := by
  unfold heatSec
  rw [secMat_apply_eigen b lam _ heig, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((-t * R l ^ 2 : ℝ) : ℂ) * (lam i : ℂ) = ((-t * R l ^ 2 * lam i : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  push_cast; rfl

lemma ex_smul_H_isHermitian_of_real {l : ℕ} (r : ℝ) : (ex ((r : ℂ) • H l)).IsHermitian := by
  ext A B
  rw [Matrix.conjTranspose_apply]
  by_cases hcard : A.card = B.card
  · let p := A.card
    let hH := FerroSpinGap.HMat_isHermitian l p
    have h1 := secMat_apply_eigen hH.eigenvectorBasis hH.eigenvalues (r : ℂ)
      (fun i => hH.mulVec_eigenvectorBasis i) ⟨B, hcard.symm⟩ ⟨A, rfl⟩
    have h2 := secMat_apply_eigen hH.eigenvectorBasis hH.eigenvalues (r : ℂ)
      (fun i => hH.mulVec_eigenvectorBasis i) ⟨A, rfl⟩ ⟨B, hcard.symm⟩
    change star (secMat l p (r : ℂ) ⟨B, hcard.symm⟩ ⟨A, rfl⟩) = secMat l p (r : ℂ) ⟨A, rfl⟩ ⟨B, hcard.symm⟩
    rw [h1, h2, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (r : ℂ) * (hH.eigenvalues i : ℂ) = ((r * hH.eigenvalues i : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  · rw [ex_smul_H_card_eq_zero _ (Ne.symm hcard), ex_smul_H_card_eq_zero _ hcard, star_zero]

lemma heat_isHermitian (l : ℕ) (t : ℝ) : (heat l t).IsHermitian :=
  ex_smul_H_isHermitian_of_real (-t * R l ^ 2)

lemma ex_smul_H_mul {l : ℕ} (c1 c2 : ℂ) :
    ex (c1 • H l) * ex (c2 • H l) = ex ((c1 + c2) • H l) := by
  ext A B
  rw [Matrix.mul_apply]
  by_cases hcard : A.card = B.card
  · let p := A.card
    have hfilt : ∑ C : Q l, ex (c1 • H l) A C * ex (c2 • H l) C B =
        ∑ C ∈ Finset.univ.filter (fun C : Q l => C.card = p), ex (c1 • H l) A C * ex (c2 • H l) C B := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun C _ hC => ?_
      have hne : C.card ≠ p := fun he => hC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      rw [ex_smul_H_card_eq_zero _ (by omega : C.card ≠ B.card), mul_zero]
    rw [hfilt]
    let hH := FerroSpinGap.HMat_isHermitian l p
    let b := hH.eigenvectorBasis
    let lam := hH.eigenvalues
    have heig : ∀ i, FerroSpinGap.HMat l p *ᵥ (b i).ofLp = lam i • (b i).ofLp :=
      fun i => hH.mulVec_eigenvectorBasis i
    have hsum : ∑ C ∈ Finset.univ.filter (fun C : Q l => C.card = p), ex (c1 • H l) A C * ex (c2 • H l) C B =
        ∑ C : FerroSpinGap.HSec l p, secMat l p c1 ⟨A, rfl⟩ C * secMat l p c2 C ⟨B, hcard.symm⟩ :=
      Finset.sum_bij (fun C hC => ⟨C, (Finset.mem_filter.mp hC).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun C _ => ⟨C.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsum]
    change _ = secMat l p (c1 + c2) ⟨A, rfl⟩ ⟨B, hcard.symm⟩
    simp_rw [secMat_apply_eigen b lam _ heig, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have horth : ∀ j : FerroSpinGap.HSec l p,
        ∑ C : FerroSpinGap.HSec l p, ((b i).ofLp C : ℂ) * ((b j).ofLp C : ℂ) = if i = j then 1 else 0 :=
      fun j => by
        have h1 : ∑ C : FerroSpinGap.HSec l p, (b i).ofLp C * (b j).ofLp C = if i = j then 1 else 0 := by
          have := b.orthonormal
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl]
            have h := this.1 i; have h2 := FerroSpinGap.euc_norm_sq_eq_dot (b i)
            rw [h, one_pow] at h2; simpa [dotProduct] using h2.symm
          · rw [ite_eq_right hij]
            have h : inner ℝ (b i) (b j) = 0 := this.2 hij
            rw [EuclideanSpace.inner_eq_star_dotProduct] at h
            simpa [dotProduct, mul_comm] using h
        rw [show (∑ C : FerroSpinGap.HSec l p, ((b i).ofLp C : ℂ) * ((b j).ofLp C : ℂ)) =
          ((∑ C : FerroSpinGap.HSec l p, (b i).ofLp C * (b j).ofLp C : ℝ) : ℂ) by push_cast; rfl, h1]
        split_ifs <;> simp
    have hinner : ∑ j : FerroSpinGap.HSec l p, ∑ C : FerroSpinGap.HSec l p,
        Complex.exp (c1 * (lam i : ℂ)) * ((b i).ofLp ⟨A, rfl⟩ : ℂ) * ((b i).ofLp C : ℂ) *
          (Complex.exp (c2 * (lam j : ℂ)) * ((b j).ofLp C : ℂ) * ((b j).ofLp ⟨B, hcard.symm⟩ : ℂ)) =
        ∑ j : FerroSpinGap.HSec l p,
          (Complex.exp (c1 * (lam i : ℂ)) * Complex.exp (c2 * (lam j : ℂ)) *
            ((b i).ofLp ⟨A, rfl⟩ : ℂ) * ((b j).ofLp ⟨B, hcard.symm⟩ : ℂ)) *
            ∑ C : FerroSpinGap.HSec l p, ((b i).ofLp C : ℂ) * ((b j).ofLp C : ℂ) :=
      Finset.sum_congr rfl fun j _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun C _ => by ring
    rw [hinner]
    simp_rw [horth]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, ← Complex.exp_add]; congr 2; ring
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [ex_smul_H_card_eq_zero _ hcard]
    refine Finset.sum_eq_zero fun C _ => ?_
    by_cases hC : A.card = C.card
    · rw [ex_smul_H_card_eq_zero _ (by omega : C.card ≠ B.card), mul_zero]
    · rw [ex_smul_H_card_eq_zero _ hC, zero_mul]

lemma unitU_conjTranspose (l : ℕ) (s : ℝ) : (unitU l s).conjTranspose = unitU l (-s) := by
  ext A B; rw [Matrix.conjTranspose_apply]
  by_cases hcard : A.card = B.card
  · let p := A.card
    let hH := FerroSpinGap.HMat_isHermitian l p
    have h1 := secMat_apply_eigen hH.eigenvectorBasis hH.eigenvalues (Complex.I * ((s * R l ^ 2 : ℝ) : ℂ))
      (fun i => hH.mulVec_eigenvectorBasis i) ⟨B, hcard.symm⟩ ⟨A, rfl⟩
    have h2 := secMat_apply_eigen hH.eigenvectorBasis hH.eigenvalues (Complex.I * ((-s * R l ^ 2 : ℝ) : ℂ))
      (fun i => hH.mulVec_eigenvectorBasis i) ⟨A, rfl⟩ ⟨B, hcard.symm⟩
    change star (secMat l p _ ⟨B, hcard.symm⟩ ⟨A, rfl⟩) = secMat l p _ ⟨A, rfl⟩ ⟨B, hcard.symm⟩
    rw [h1, h2, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_mul, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hex : Complex.exp (-Complex.I * ((s * R l ^ 2 : ℝ) : ℂ) * (hH.eigenvalues i : ℂ)) =
        Complex.exp (Complex.I * ((-s * R l ^ 2 : ℝ) : ℂ) * (hH.eigenvalues i : ℂ)) := by
      congr 1; push_cast; ring
    rw [hex]; ring
  · unfold unitU
    rw [ex_smul_H_card_eq_zero _ (Ne.symm hcard), ex_smul_H_card_eq_zero _ hcard, star_zero]

lemma unitU_mul_neg (l : ℕ) (s : ℝ) : unitU l s * unitU l (-s) = 1 := by
  unfold unitU
  rw [ex_smul_H_mul]
  have hz : Complex.I * ((s * R l ^ 2 : ℝ) : ℂ) + Complex.I * ((-s * R l ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [hz, zero_smul]
  ext A B; rw [ex_apply, tsum_eq_single 0]
  · simp
  · intro n hn; rw [zero_pow hn]; simp

lemma unitU_commute_heat (l : ℕ) (s t : ℝ) : unitU l s * heat l t = heat l t * unitU l s := by
  unfold unitU heat
  rw [ex_smul_H_mul, ex_smul_H_mul, add_comm]

lemma trace_heatSec_eq_bg {l p : ℕ} (t : ℝ) :
    Matrix.trace (heatSec l p t) = ((FerroSpinGap.bg l (t * R l ^ 2) (FerroSpinGap.fix p) : ℝ) : ℂ) := by
  let hH := FerroSpinGap.HMat_isHermitian l p
  let b := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  have heig : ∀ i, FerroSpinGap.HMat l p *ᵥ (b i).ofLp = lam i • (b i).ofLp := fun i =>
    hH.mulVec_eigenvectorBasis i
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [heatSec_apply_eigen b lam t heig]
  rw [← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_comm]
  have hsum1 : ∑ i : FerroSpinGap.HSec l p, ∑ A : FerroSpinGap.HSec l p,
      Real.exp (-t * R l ^ 2 * lam i) * (b i).ofLp A * (b i).ofLp A =
      ∑ i : FerroSpinGap.HSec l p, Real.exp (-(t * R l ^ 2) * lam i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : ∑ A : FerroSpinGap.HSec l p, (b i).ofLp A * (b i).ofLp A = 1 := by
      have h1 := b.orthonormal.1 i
      have h2 := FerroSpinGap.euc_norm_sq_eq_dot (b i)
      rw [h1, one_pow] at h2
      simpa [dotProduct] using h2.symm
    calc ∑ A : FerroSpinGap.HSec l p, Real.exp (-t * R l ^ 2 * lam i) * (b i).ofLp A * (b i).ofLp A
        = Real.exp (-(t * R l ^ 2) * lam i) * ∑ A : FerroSpinGap.HSec l p, (b i).ofLp A * (b i).ofLp A := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by ring
      _ = Real.exp (-(t * R l ^ 2) * lam i) := by rw [hn, mul_one]
  rw [hsum1]
  symm
  refine FerroSpinGap.bg_fix_eq_sum_exp_of_eigenbasis (b.toBasis.map (FerroSpinGap.toEuc l p).symm) lam (t * R l ^ 2)
    fun i => by simpa using heig i

lemma heat_diag_pos (l : ℕ) (t : ℝ) (A : Q l) : 0 < (heat l t A A).re := by
  let hH := FerroSpinGap.HMat_isHermitian l A.card
  let b := hH.eigenvectorBasis
  have he := heatSec_apply_eigen b hH.eigenvalues t (fun i => hH.mulVec_eigenvectorBasis i) ⟨A, rfl⟩ ⟨A, rfl⟩
  change 0 < (heatSec l A.card t ⟨A, rfl⟩ ⟨A, rfl⟩).re
  rw [he, Complex.ofReal_re]
  have hpos : ∃ i, (b i).ofLp ⟨A, rfl⟩ ≠ 0 := by
    by_contra hall; push Not at hall
    let δ : FerroSpinGap.Vec l A.card := FerroSpinGap.toEuc l A.card (Pi.single ⟨A, rfl⟩ 1)
    have h1 := congrArg (fun u : FerroSpinGap.Vec l A.card => u.ofLp ⟨A, rfl⟩) (b.sum_repr δ)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hall, mul_zero, Finset.sum_const_zero, δ, FerroSpinGap.toEuc_ofLp, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  obtain ⟨i₀, hi₀⟩ := hpos
  refine Finset.sum_pos' (fun i _ => by
    rw [show Real.exp (-t * R l ^ 2 * hH.eigenvalues i) * (b i).ofLp ⟨A, rfl⟩ * (b i).ofLp ⟨A, rfl⟩ =
      Real.exp (-t * R l ^ 2 * hH.eigenvalues i) * ((b i).ofLp ⟨A, rfl⟩) ^ 2 by ring]; positivity)
    ⟨i₀, Finset.mem_univ _, by
      rw [show Real.exp (-t * R l ^ 2 * hH.eigenvalues i₀) * (b i₀).ofLp ⟨A, rfl⟩ * (b i₀).ofLp ⟨A, rfl⟩ =
        Real.exp (-t * R l ^ 2 * hH.eigenvalues i₀) * ((b i₀).ofLp ⟨A, rfl⟩) ^ 2 by ring]
      exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi₀)⟩

lemma heat_diag_eq_re (l : ℕ) (t : ℝ) (A : Q l) : heat l t A A = ((heat l t A A).re : ℂ) := by
  let hH := FerroSpinGap.HMat_isHermitian l A.card
  have he := heatSec_apply_eigen hH.eigenvectorBasis hH.eigenvalues t
    (fun i => hH.mulVec_eigenvectorBasis i) ⟨A, rfl⟩ ⟨A, rfl⟩
  change heatSec l A.card t ⟨A, rfl⟩ ⟨A, rfl⟩ = ((heatSec l A.card t ⟨A, rfl⟩ ⟨A, rfl⟩).re : ℂ)
  rw [he, Complex.ofReal_re]

/-! ### Exact Vandermonde telescoping proof that `top p` is the orthogonal projection onto `KSub` -/

lemma sum_choose_adj (V p r j : ℕ) (hV : 2 * p ≤ V) (hr : r ≤ p - 1) (hp1 : 1 ≤ p) (hj : j ≤ p) :
    ((p : ℝ) - r) * (((r + 1).choose (p - j) : ℕ) : ℝ) +
      ((V : ℝ) - 2 * p + 1 + r) * ((r.choose (p - j) : ℕ) : ℝ) =
    (if j < p then ((j + 1 : ℕ) : ℝ) * ((r.choose (p - j - 1) : ℕ) : ℝ) else 0) +
      ((V - 2 * p + j + 1 : ℕ) : ℝ) * ((r.choose (p - j) : ℕ) : ℝ) := by
  by_cases hjp : j < p
  · simp only [hjp, ↓reduceIte]
    set m := p - j - 1 with hm_def
    have hpm : p - j = m + 1 := by omega
    rw [hpm]
    have hpascal : ((r + 1).choose (m + 1) : ℝ) = (r.choose m : ℝ) + (r.choose (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ r m
    have habsR : ((r.choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) =
        ((r.choose m : ℕ) : ℝ) * ((r : ℝ) - (m : ℝ)) := by
      by_cases hrm : m ≤ r
      · have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq r m)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hrm] at h
        exact h
      · rw [Nat.choose_eq_zero_of_lt (by omega : r < m),
          Nat.choose_eq_zero_of_lt (by omega : r < m + 1)]; simp
    have hp_cast : (p : ℝ) - (m : ℝ) = (j : ℝ) + 1 := by
      have h : (p : ℝ) = (m : ℝ) + ((j : ℝ) + 1) := by exact_mod_cast (show p = m + (j + 1) by omega)
      linarith
    have hV_cast : ((V - 2 * p + j + 1 : ℕ) : ℝ) = (V : ℝ) - 2 * (p : ℝ) + (j : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hV]; push_cast; ring
    rw [hpascal, hV_cast]
    push_cast at habsR ⊢
    nlinarith [habsR, hp_cast]
  · simp only [hjp, ↓reduceIte]
    have hjeq : j = p := by omega
    subst hjeq
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
    have h1 : V - 2 * j + j + 1 = V - j + 1 := by omega
    rw [h1, Nat.cast_add, Nat.cast_sub (by omega : j ≤ V)]; push_cast; ring

lemma top_Sp_zero {l q : ℕ} (hq : 2 * (q + 1) ≤ V l) (A : FerroSpinGap.HSec l (q + 1))
    (D : FerroSpinGap.HSec l q) :
    ∑ x : {x : X l // x ∉ D.1}, top (q + 1) A.1 (insert x.1 D.1) = 0 := by
  let r := (A.1 ∩ D.1).card
  have hr_le : r ≤ q := (Finset.card_le_card Finset.inter_subset_right).trans_eq D.2
  have hcard_in : (A.1 \ D.1).card = q + 1 - r := by
    have := Finset.card_sdiff_add_card_inter A.1 D.1
    rw [A.2] at this; omega
  have hcard_out : (Finset.univ \ (A.1 ∪ D.1)).card = V l - 2 * (q + 1) + 1 + r := by
    have hu : (A.1 ∪ D.1).card + r = A.1.card + D.1.card := Finset.card_union_add_card_inter A.1 D.1
    have hsd : (Finset.univ \ (A.1 ∪ D.1)).card + (Finset.univ ∩ (A.1 ∪ D.1)).card = (Finset.univ : Q l).card :=
      Finset.card_sdiff_add_card_inter Finset.univ (A.1 ∪ D.1)
    rw [Finset.univ_inter, Finset.card_univ, card_X] at hsd
    rw [A.2, D.2] at hu; omega
  have hterm : ∀ j ∈ Finset.range (q + 2),
      ∑ x : {x : X l // x ∉ D.1},
        ((((A.1 ∩ insert x.1 D.1).card.choose (q + 1 - j)) : ℕ) : ℝ) =
      ((q + 1 : ℝ) - r) * (((r + 1).choose (q + 1 - j) : ℕ) : ℝ) +
        ((V l : ℝ) - 2 * (q + 1) + 1 + r) * ((r.choose (q + 1 - j) : ℕ) : ℝ) := fun j _ => by
    have hsum1 : ∑ x : {x : X l // x ∉ D.1},
        ((((A.1 ∩ insert x.1 D.1).card.choose (q + 1 - j)) : ℕ) : ℝ) =
        ∑ x ∈ Finset.univ \ D.1, ((((A.1 ∩ insert x D.1).card.choose (q + 1 - j)) : ℕ) : ℝ) :=
      Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    have hsplit : Finset.univ \ D.1 = (A.1 \ D.1) ∪ (Finset.univ \ (A.1 ∪ D.1)) := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_union]; tauto
    have hdisj : Disjoint (A.1 \ D.1) (Finset.univ \ (A.1 ∪ D.1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx1 hx2; tauto
    rw [hsum1, hsplit, Finset.sum_union hdisj]
    have h1 : ∑ x ∈ A.1 \ D.1, ((((A.1 ∩ insert x D.1).card.choose (q + 1 - j)) : ℕ) : ℝ) =
        ((A.1 \ D.1).card : ℝ) * (((r + 1).choose (q + 1 - j) : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxA := (Finset.mem_sdiff.mp hx).1; have hxD := (Finset.mem_sdiff.mp hx).2
      have hins : A.1 ∩ insert x D.1 = insert x (A.1 ∩ D.1) := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hyA, rfl | hyD⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyA, hyD⟩
        · rintro (rfl | ⟨hyA, hyD⟩)
          · exact ⟨hxA, Or.inl rfl⟩
          · exact ⟨hyA, Or.inr hyD⟩
      rw [hins, Finset.card_insert_of_notMem fun hm => hxD (Finset.mem_inter.mp hm).2]
    have h2 : ∑ x ∈ Finset.univ \ (A.1 ∪ D.1), ((((A.1 ∩ insert x D.1).card.choose (q + 1 - j)) : ℕ) : ℝ) =
        ((Finset.univ \ (A.1 ∪ D.1)).card : ℝ) * ((r.choose (q + 1 - j) : ℕ) : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxA : x ∉ A.1 := fun hm => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hm)
      have hins : A.1 ∩ insert x D.1 = A.1 ∩ D.1 := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hyA, rfl | hyD⟩
          · exact absurd hyA hxA
          · exact ⟨hyA, hyD⟩
        · rintro ⟨hyA, hyD⟩; exact ⟨hyA, Or.inr hyD⟩
      rw [hins]
    rw [h1, h2, hcard_in, hcard_out]
    rw [Nat.cast_sub (by omega : r ≤ q + 1), Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub hq]
    push_cast; ring
  unfold top
  rw [Finset.sum_comm]
  let a : ℕ → ℝ := fun j =>
    (-1 : ℝ) ^ j * (((V l - 2 * (q + 1) + j + 1 : ℕ) : ℝ) * ((r.choose (q + 1 - j) : ℕ) : ℝ)) /
      ((((V l - 2 * (q + 1) + j + 1).choose j) : ℕ) : ℝ)
  have hsum_eq : ∑ j ∈ Finset.range (q + 2), ∑ x : {x : X l // x ∉ D.1},
      (-1 : ℝ) ^ j * ((((A.1 ∩ insert x.1 D.1).card.choose (q + 1 - j)) : ℕ) : ℝ) /
        ((((V l - 2 * (q + 1) + j + 1).choose j) : ℕ) : ℝ) =
      (∑ j ∈ Finset.range (q + 2),
        if j < q + 1 then (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * ((r.choose (q + 1 - j - 1) : ℕ) : ℝ)) /
          ((((V l - 2 * (q + 1) + j + 1).choose j) : ℕ) : ℝ) else 0) +
      ∑ j ∈ Finset.range (q + 2), a j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ q + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hf : ∑ x : {x : X l // x ∉ D.1},
        (-1 : ℝ) ^ j * ((((A.1 ∩ insert x.1 D.1).card.choose (q + 1 - j)) : ℕ) : ℝ) /
          ((((V l - 2 * (q + 1) + j + 1).choose j) : ℕ) : ℝ) =
        (-1 : ℝ) ^ j * (∑ x : {x : X l // x ∉ D.1},
          ((((A.1 ∩ insert x.1 D.1).card.choose (q + 1 - j)) : ℕ) : ℝ)) /
            ((((V l - 2 * (q + 1) + j + 1).choose j) : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div]
    rw [hf, hterm j hj]
    have hadj := sum_choose_adj (V l) (q + 1) r j hq (by omega) (by omega) hjle
    have hc1 : (((q + 1 : ℕ) : ℝ) - (r : ℝ)) = (q : ℝ) + 1 - (r : ℝ) := by push_cast; ring
    have hc2 : ((V l : ℝ) - 2 * ((q + 1 : ℕ) : ℝ) + 1 + (r : ℝ)) = (V l : ℝ) - 2 * ((q : ℝ) + 1) + 1 + (r : ℝ) := by push_cast; ring
    rw [hc1, hc2] at hadj
    rw [hadj]
    by_cases hlt : j < q + 1 <;> simp [hlt, a] <;> ring
  rw [hsum_eq]
  have hzero0 : a 0 = 0 := by
    dsimp [a]; rw [Nat.choose_eq_zero_of_lt (by omega : r < q + 1)]; simp
  have hrel : ∀ j ∈ Finset.range (q + 1),
      (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * ((r.choose (q + 1 - j - 1) : ℕ) : ℝ)) /
        ((((V l - 2 * (q + 1) + j + 1).choose j) : ℕ) : ℝ) = -a (j + 1) := fun j hj => by
    dsimp [a]
    have hch : (V l - 2 * (q + 1) + j + 2).choose (j + 1) * (j + 1) =
        (V l - 2 * (q + 1) + j + 1).choose j * (V l - 2 * (q + 1) + j + 2) := by
      have h2 := Nat.add_one_mul_choose_eq (V l - 2 * (q + 1) + j + 1) j
      have h3 : V l - 2 * (q + 1) + j + 1 + 1 = V l - 2 * (q + 1) + j + 2 := by omega
      rw [h3] at h2; linarith
    have h1 : V l - 2 * (q + 1) + (j + 1) + 1 = V l - 2 * (q + 1) + j + 2 := by omega
    rw [h1, show q + 1 - (j + 1) = q + 1 - j - 1 by omega, pow_succ]
    have hd1 : (0 : ℝ) < (((V l - 2 * (q + 1) + j + 1).choose j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j ≤ V l - 2 * (q + 1) + j + 1)
    have hd2 : (0 : ℝ) < (((V l - 2 * (q + 1) + j + 2).choose (j + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ V l - 2 * (q + 1) + j + 2)
    have hchR : (((V l - 2 * (q + 1) + j + 2).choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (((V l - 2 * (q + 1) + j + 1).choose j : ℕ) : ℝ) * ((V l - 2 * (q + 1) + j + 2 : ℕ) : ℝ) := by
      exact_mod_cast hch
    field_simp [hd1.ne', hd2.ne']; nlinarith [hchR]
  have hs1 : (∑ j ∈ Finset.range (q + 2),
      if j < q + 1 then (-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * ((r.choose (q + 1 - j - 1) : ℕ) : ℝ)) /
        ((((V l - 2 * (q + 1) + j + 1).choose j) : ℕ) : ℝ) else 0) =
      -∑ j ∈ Finset.range (q + 1), a (j + 1) := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj), hrel j hj]
  have hs2 : ∑ j ∈ Finset.range (q + 2), a j = ∑ j ∈ Finset.range (q + 1), a (j + 1) := by
    rw [Finset.sum_range_succ', hzero0, add_zero]
  rw [hs1, hs2]; ring

def topMat (l p : ℕ) : Matrix (FerroSpinGap.HSec l p) (FerroSpinGap.HSec l p) ℝ :=
  fun A B => top p A.1 B.1

lemma topMat_isHermitian (l p : ℕ) : (topMat l p).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, star_trivial, topMat, top, Finset.inter_comm]

lemma sum_subset_eq_zero_of_ker {l k : ℕ} (φ : FerroSpinGap.HSec l (k + 1) → ℝ)
    (hφ : FerroSpinGap.Sp l k φ = 0) :
    ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → ∀ S : Finset (X l), S.card = k + 1 - m →
      ∑ B : FerroSpinGap.HSec l (k + 1), (if S ⊆ B.1 then φ B else 0) = 0 := by
  intro m hm1
  induction m with
  | zero => omega
  | succ m ih =>
    intro hm S hS
    cases m with
    | zero =>
      have hSc : S.card = k := by omega
      have hk := congrFun hφ ⟨S, hSc⟩
      simp only [FerroSpinGap.Sp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk
      rw [← Finset.sum_filter, ← hk]
      symm
      refine Finset.sum_bij (fun x _ => ⟨insert x.1 S, by rw [Finset.card_insert_of_notMem x.2, hSc]⟩)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert _ _⟩)
        (fun x _ y _ heq => Subtype.ext ((Finset.mem_insert.mp (show x.1 ∈ insert y.1 S by
          have hv : insert x.1 S = insert y.1 S := congrArg Subtype.val heq
          rw [← hv]; exact Finset.mem_insert_self _ _)).resolve_right x.2))
        (fun B hB => by
          have hsub : S ⊆ B.1 := (Finset.mem_filter.mp hB).2
          have hsd : (B.1 \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, B.2, hSc]; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
          have hxB : x ∈ B.1 := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
          have hxS : x ∉ S := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
          refine ⟨⟨x, hxS⟩, Finset.mem_univ _, Subtype.ext ?_⟩
          ext y; constructor
          · intro hy; rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact hxB
            · exact hsub hyS
          · intro hyB; by_cases hyS : y ∈ S
            · exact Finset.mem_insert_of_mem hyS
            · have hyx : y = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hyB, hyS⟩)
              rw [hyx]; exact Finset.mem_insert_self _ _)
        (fun _ _ => rfl)
    | succ m' =>
      have hcnt : ∀ B : FerroSpinGap.HSec l (k + 1),
          (if S ⊆ B.1 then (1 : ℝ) else 0) =
          ((m' + 2 : ℕ) : ℝ)⁻¹ * ∑ x : {x : X l // x ∉ S},
            if insert x.1 S ⊆ B.1 then (1 : ℝ) else 0 := fun B => by
        by_cases hsub : S ⊆ B.1
        · rw [ite_eq_left hsub, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hfc : (Finset.univ.filter fun x : {x : X l // x ∉ S} => insert x.1 S ⊆ B.1).card = (B.1 \ S).card :=
            Finset.card_bij (fun x _ => x.1)
              (fun x hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).2 (Finset.mem_insert_self _ _), x.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun x hx => ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_subset (Finset.mem_sdiff.mp hx).1 hsub⟩, rfl⟩)
          rw [hfc, Finset.card_sdiff_of_subset hsub, B.2, hS,
            show k + 1 - (k + 1 - (m' + 1 + 1)) = m' + 2 by omega]
          exact (inv_mul_cancel₀ (by positivity : ((m' + 2 : ℕ) : ℝ) ≠ 0)).symm
        · rw [ite_eq_right hsub]
          have hz : ∑ x : {x : X l // x ∉ S}, (if insert x.1 S ⊆ B.1 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun x _ => ite_eq_right fun hi => hsub ((Finset.subset_insert _ _).trans hi)
          rw [hz, mul_zero]
      have hrew : ∑ B : FerroSpinGap.HSec l (k + 1), (if S ⊆ B.1 then φ B else 0) =
          ((m' + 2 : ℕ) : ℝ)⁻¹ * ∑ x : {x : X l // x ∉ S},
            ∑ B : FerroSpinGap.HSec l (k + 1), (if insert x.1 S ⊆ B.1 then φ B else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        have h1 := congrArg (· * φ B) (hcnt B)
        simp only [ite_mul, one_mul, zero_mul, mul_assoc, Finset.sum_mul] at h1 ⊢
        exact h1
      rw [hrew]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)
      exact ih (by omega) (by omega) (insert x.1 S) (by rw [Finset.card_insert_of_notMem x.2, hS]; omega)

lemma topMat_mulVec_of_mem_KSub {l p : ℕ} (hp : 2 * p ≤ V l)
    (ψ : FerroSpinGap.HSec l p → ℝ) (hψ : ψ ∈ FerroSpinGap.KSub l p) :
    topMat l p *ᵥ ψ = ψ := by
  ext A
  simp only [Matrix.mulVec, dotProduct, topMat, top, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, div_one]
    rw [Finset.sum_eq_single A]
    · simp [A.2]
    · intro B _ hBA
      have hlt : (A.1 ∩ B.1).card < p := by
        by_contra hge
        have heq : (A.1 ∩ B.1).card = p := le_antisymm ((Finset.card_le_card Finset.inter_subset_left).trans_eq A.2) (not_lt.mp hge)
        exact hBA (Subtype.ext ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq, B.2])).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq, A.2]))))
      rw [Nat.choose_eq_zero_of_lt hlt]; simp
    · intro h; exact absurd (Finset.mem_univ A) h
  · intro j hj hne
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hne
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hvan : ∑ B : FerroSpinGap.HSec l p, ((((A.1 ∩ B.1).card.choose (p - j)) : ℕ) : ℝ) * ψ B = 0 := by
      have hcount : ∀ B : FerroSpinGap.HSec l p,
          ((((A.1 ∩ B.1).card.choose (p - j)) : ℕ) : ℝ) =
          ∑ D ∈ A.1.powersetCard (p - j), if D ⊆ B.1 then (1 : ℝ) else 0 := fun B => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        rw [show (A.1.powersetCard (p - j)).filter (fun D => D ⊆ B.1) = (A.1 ∩ B.1).powersetCard (p - j) by
          ext D; simp [Finset.mem_powersetCard, Finset.subset_inter_iff]; tauto, Finset.card_powersetCard]
      simp_rw [hcount, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun D hD => ?_
      cases p with
      | zero => omega
      | succ q =>
        have hker : FerroSpinGap.Sp l q ψ = 0 := hψ
        have h1 := sum_subset_eq_zero_of_ker ψ hker j hj1 hjp D (Finset.mem_powersetCard.mp hD).2
        simpa [ite_mul, one_mul, zero_mul] using h1
    rw [show ∑ B : FerroSpinGap.HSec l p,
        (-1 : ℝ) ^ j * ((((A.1 ∩ B.1).card.choose (p - j)) : ℕ) : ℝ) /
          ((((V l - 2 * p + j + 1).choose j) : ℕ) : ℝ) * ψ B =
        ((-1 : ℝ) ^ j / ((((V l - 2 * p + j + 1).choose j) : ℕ) : ℝ)) *
          ∑ B : FerroSpinGap.HSec l p, ((((A.1 ∩ B.1).card.choose (p - j)) : ℕ) : ℝ) * ψ B by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => by ring]
    rw [hvan, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos p)) h

lemma topMat_mulVec_mem_KSub {l p : ℕ} (hp : 2 * p ≤ V l) (ψ : FerroSpinGap.HSec l p → ℝ) :
    topMat l p *ᵥ ψ ∈ FerroSpinGap.KSub l p := by
  cases p with
  | zero => exact Submodule.mem_top
  | succ q =>
    change FerroSpinGap.Sp l q (topMat l (q + 1) *ᵥ ψ) = 0
    ext D
    simp only [FerroSpinGap.Sp, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Matrix.mulVec, dotProduct, topMat]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun A _ => ?_
    rw [← Finset.sum_mul]
    have hsym : ∀ x : {x : X l // x ∉ D.1},
        top (q + 1) (insert x.1 D.1) A.1 = top (q + 1) A.1 (insert x.1 D.1) := fun _ => by
      simp [top, Finset.inter_comm]
    simp_rw [hsym]; rw [top_Sp_zero hp A D, zero_mul]

lemma trace_topMat_mul_heatSec_real {l p : ℕ} (hp : 2 * p ≤ V l) (t : ℝ)
    (b : OrthonormalBasis (FerroSpinGap.HSec l p) ℝ (FerroSpinGap.Vec l p))
    (lam : FerroSpinGap.HSec l p → ℝ)
    (heig : ∀ i, FerroSpinGap.HMat l p *ᵥ (b i).ofLp = lam i • (b i).ofLp) :
    ∑ A : FerroSpinGap.HSec l p, ∑ C : FerroSpinGap.HSec l p,
      topMat l p A C * (∑ i, Real.exp (-t * R l ^ 2 * lam i) *
        (b i).ofLp C * (b i).ofLp A) =
    ∑ i : Fin (FerroSpinGap.kDim l p), Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) := by
  let kb := FerroSpinGap.kBasis l p
  have hP_proj : ∀ v : FerroSpinGap.Vec l p,
      FerroSpinGap.toEuc l p (topMat l p *ᵥ v.ofLp) =
        ∑ i : Fin (FerroSpinGap.kDim l p), inner ℝ (kb i).1 v • (kb i).1 := fun v => by
    let u : FerroSpinGap.KEuc l p := ⟨FerroSpinGap.toEuc l p (topMat l p *ᵥ v.ofLp),
      ⟨topMat l p *ᵥ v.ofLp, topMat_mulVec_mem_KSub hp v.ofLp, rfl⟩⟩
    have hv : u.1 = ∑ i : Fin (FerroSpinGap.kDim l p), kb.repr u i • (kb i).1 := by
      have h := congrArg Subtype.val (kb.sum_repr u).symm
      simpa [Submodule.coe_sum] using h
    change u.1 = _
    rw [hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [kb.repr_apply_apply]
    change inner ℝ (kb i).1 (FerroSpinGap.toEuc l p (topMat l p *ᵥ v.ofLp)) = inner ℝ (kb i).1 v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, FerroSpinGap.toEuc_ofLp]
    have hfix : (topMat l p)ᵀ *ᵥ (kb i).1.ofLp = (kb i).1.ofLp := by
      have ht : (topMat l p)ᵀ = topMat l p := by
        ext A B; exact congrFun (congrFun (topMat_isHermitian l p) A) B
      rw [ht]
      rcases (kb i).2 with ⟨ψ, hψ, he⟩
      rw [show (kb i).1.ofLp = ψ from congrArg WithLp.ofLp he.symm]
      exact topMat_mulVec_of_mem_KSub hp ψ hψ
    have hdot : dotProduct (topMat l p *ᵥ v.ofLp) (kb i).1.ofLp =
        dotProduct v.ofLp ((topMat l p)ᵀ *ᵥ (kb i).1.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
    rw [hdot, hfix]
  have hL : ∑ A : FerroSpinGap.HSec l p, ∑ C : FerroSpinGap.HSec l p,
      topMat l p A C * (∑ i, Real.exp (-t * R l ^ 2 * lam i) * (b i).ofLp C * (b i).ofLp A) =
      ∑ j : FerroSpinGap.HSec l p, Real.exp (-t * R l ^ 2 * lam j) *
        inner ℝ (b j) (FerroSpinGap.toEuc l p (topMat l p *ᵥ (b j).ofLp)) := by
    simp_rw [Finset.mul_sum]
    calc ∑ A, ∑ C, ∑ j, topMat l p A C * (Real.exp (-t * R l ^ 2 * lam j) * (b j).ofLp C * (b j).ofLp A)
        = ∑ A, ∑ j, ∑ C, topMat l p A C * (Real.exp (-t * R l ^ 2 * lam j) * (b j).ofLp C * (b j).ofLp A) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ A, ∑ C, topMat l p A C * (Real.exp (-t * R l ^ 2 * lam j) * (b j).ofLp C * (b j).ofLp A) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          simp only [star_trivial, FerroSpinGap.toEuc_ofLp, Matrix.mulVec, dotProduct]
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun C _ => by ring
  rw [hL]
  have hrew : ∑ j : FerroSpinGap.HSec l p, Real.exp (-t * R l ^ 2 * lam j) *
      inner ℝ (b j) (FerroSpinGap.toEuc l p (topMat l p *ᵥ (b j).ofLp)) =
      ∑ j : FerroSpinGap.HSec l p, ∑ i : Fin (FerroSpinGap.kDim l p),
        Real.exp (-t * R l ^ 2 * lam j) * (inner ℝ (kb i).1 (b j) * inner ℝ (b j) (kb i).1) :=
    Finset.sum_congr rfl fun j _ => by rw [hP_proj (b j), inner_sum, Finset.mul_sum]; simp [inner_smul_right]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hzero : ∀ j, lam j ≠ FerroSpinGap.kEval l p i → inner ℝ (kb i).1 (b j) = 0 := fun j hne => by
    have hsym := FerroSpinGap.HEuc_isSymmetric l p (kb i).1 (b j)
    have h1 : FerroSpinGap.HEuc l p (kb i).1 = FerroSpinGap.kEval l p i • (kb i).1 := by
      ext A; exact congrFun (FerroSpinGap.HK_kBasis l p i) A
    have h2 : FerroSpinGap.HEuc l p (b j) = lam j • b j := by
      ext A; exact congrFun (heig j) A
    rw [h1, h2, inner_smul_left, inner_smul_right] at hsym
    simp only [conj_trivial] at hsym
    exact (mul_eq_zero.mp (by linarith : (FerroSpinGap.kEval l p i - lam j) * inner ℝ (kb i).1 (b j) = 0)).resolve_left
      (sub_ne_zero.mpr hne.symm)
  calc ∑ j : FerroSpinGap.HSec l p,
        Real.exp (-t * R l ^ 2 * lam j) * (inner ℝ (kb i).1 (b j) * inner ℝ (b j) (kb i).1)
      = Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) *
          ∑ j : FerroSpinGap.HSec l p, (inner ℝ (b j) (kb i).1) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_comm (kb i).1 (b j)]
        by_cases he : lam j = FerroSpinGap.kEval l p i
        · rw [he]; ring
        · have hz := hzero j he; rw [hz]; ring
    _ = Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) * ‖(kb i).1‖ ^ 2 := by
        rw [b.sum_sq_inner_right (kb i).1]
    _ = Real.exp (-(t * R l ^ 2) * FerroSpinGap.kEval l p i) := by
        have hkn : ‖(kb i).1‖ = 1 := kb.orthonormal.1 i
        rw [hkn, one_pow, mul_one]

lemma trace_topMat_mul_heatSec {l p : ℕ} (hp : 2 * p ≤ V l) (t : ℝ) :
    ∑ A : FerroSpinGap.HSec l p, ∑ C : FerroSpinGap.HSec l p,
      (topMat l p A C : ℂ) * heatSec l p t C A =
    ((FerroSpinGap.W l (t * R l ^ 2) p : ℝ) : ℂ) := by
  let hH := FerroSpinGap.HMat_isHermitian l p
  have h1 := trace_topMat_mul_heatSec_real hp t hH.eigenvectorBasis hH.eigenvalues
    (fun i => hH.mulVec_eigenvectorBasis i)
  rw [FerroSpinGap.W_eq_sum_kEval l p hp (t * R l ^ 2), ← h1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [heatSec_apply_eigen hH.eigenvectorBasis hH.eigenvalues t (fun i => hH.mulVec_eigenvectorBasis i) C A]
  push_cast; rfl

/-! ### Trace identities for `heat` and `rho` -/

lemma trace_heat_eq_sum_sectors (l : ℕ) (t : ℝ) :
    Matrix.trace (heat l t) =
      ∑ p ∈ Finset.range (V l + 1), ((FerroSpinGap.bg l (t * R l ^ 2) (FerroSpinGap.fix p) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (V l + 1))
    (g := fun A : Q l => A.card) (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have := Finset.card_le_univ A; rwa [card_X] at this))) (fun A : Q l => heat l t A A)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← trace_heatSec_eq_bg (l := l) (p := p) t]
  simp only [Matrix.trace, Matrix.diag, heatSec, secMat]
  exact Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩) (fun _ _ => rfl)

lemma bg_fix_compl (l : ℕ) (β : ℝ) {p : ℕ} (hp : p ≤ V l) :
    FerroSpinGap.bg l β (FerroSpinGap.fix (V l - p)) =
      FerroSpinGap.bg l β (FerroSpinGap.fix p) := by
  have hcompl_im : ∀ (σ : Equiv.Perm (X l)) (S : Q l), Sᶜ.image σ = (S.image σ)ᶜ := fun σ S => by
    ext x; simp only [Finset.mem_image, Finset.mem_compl]; constructor
    · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (σ.injective hab ▸ hb)
    · intro hall; exact ⟨σ.symm x, fun hm => hall ⟨_, hm, by simp⟩, by simp⟩
  have hfix : ∀ σ : Equiv.Perm (X l),
      FerroSpinGap.fix (V l - p) σ = FerroSpinGap.fix p σ := fun σ => by
    unfold FerroSpinGap.fix
    congr 1
    refine Finset.card_bij (fun A _ => Aᶜ)
      (fun A hA => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, card_X, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2]; omega⟩,
        by rw [hcompl_im, (Finset.mem_filter.mp hA).2]⟩)
      (fun _ _ _ _ h => compl_inj_iff.mp h)
      (fun B hB => ⟨Bᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, card_X, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2]⟩,
        by rw [hcompl_im, (Finset.mem_filter.mp hB).2]⟩, compl_compl B⟩)
  unfold FerroSpinGap.bg FerroSpinGap.tot
  refine congrArg (Real.exp (-3 * (FerroSpinGap.V l : ℝ) * β / 2) * ·) ?_
  refine tsum_congr fun n => ?_
  refine congrArg ((β / 2) ^ n / (n.factorial : ℝ) * ·) ?_
  exact Finset.sum_congr rfl fun e _ => hfix (FerroSpinGap.net e)

lemma sum_W_eq_sum_bg_fix (l : ℕ) (β : ℝ) :
    ∑ p ∈ Finset.range (V l / 2 + 1), ((V l : ℝ) - 2 * p + 1) * FerroSpinGap.W l β p =
    ∑ p ∈ Finset.range (V l + 1), FerroSpinGap.bg l β (FerroSpinGap.fix p) := by
  let T : ℕ → ℝ := fun p => FerroSpinGap.bg l β (FerroSpinGap.fix p)
  have hLHS : ∀ h : ℕ, ∑ p ∈ Finset.range (h + 1), ((V l : ℝ) - 2 * p + 1) * FerroSpinGap.W l β p =
      (2 * ∑ p ∈ Finset.range h, T p) + ((V l : ℝ) - 2 * h + 1) * T h := fun h => by
    induction h with
    | zero => simp [FerroSpinGap.W, T]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show FerroSpinGap.W l β (k + 1) = T (k + 1) - T k by
        simp [FerroSpinGap.W, T], Finset.sum_range_succ]
      push_cast; ring
  have hsym : ∀ k ≤ V l, T (V l - k) = T k := fun k hk => bg_fix_compl l β hk
  rw [hLHS (V l / 2)]
  by_cases hev : Even (V l)
  · obtain ⟨m, hm⟩ := hev
    have hV2 : V l = 2 * m := by omega
    rw [show V l / 2 = m by omega, hV2, show 2 * m + 1 = (m + 1) + m by omega,
      Finset.sum_range_add, Finset.sum_range_succ]
    have hsc : ∑ x ∈ Finset.range m, T (m + 1 + x) = ∑ x ∈ Finset.range m, T x := by
      rw [← Finset.sum_range_reflect T m]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxm : x < m := Finset.mem_range.mp hx
      have h1 := hsym (m - 1 - x) (by omega)
      rwa [show V l - (m - 1 - x) = m + 1 + x by omega] at h1
    rw [hsc]; push_cast; ring
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
    rw [show V l / 2 = m by omega, hm, show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega,
      Finset.sum_range_add]
    have hsc : ∑ x ∈ Finset.range (m + 1), T (m + 1 + x) = ∑ x ∈ Finset.range (m + 1), T x := by
      rw [← Finset.sum_range_reflect T (m + 1)]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxm : x < m + 1 := Finset.mem_range.mp hx
      have h1 := hsym (m + 1 - 1 - x) (by omega)
      rwa [show V l - (m + 1 - 1 - x) = m + 1 + x by omega] at h1
    rw [hsc, Finset.sum_range_succ]; push_cast; ring

lemma trace_heat_eq_ferroZ (l : ℕ) (t : ℝ) :
    Matrix.trace (heat l t) = ((ferroZ l (t * R l ^ 2) : ℝ) : ℂ) := by
  rw [trace_heat_eq_sum_sectors, ← Complex.ofReal_sum]
  congr 1
  unfold ferroZ ferroBg ferroTot FerroSpinGap.bg FerroSpinGap.tot
  rw [← Finset.mul_sum]; congr 1
  have hsum : ∀ p ∈ Finset.range (V l + 1),
      Summable (fun n : ℕ => (t * R l ^ 2 / 2) ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → E l, FerroSpinGap.fix p (FerroSpinGap.net e)) := fun p _ => by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|t * R l ^ 2 / 2| * (3 * (V l : ℝ)))).mul_right (2 ^ V l : ℝ)) fun n => ?_
    have hf : ∀ σ : Equiv.Perm (X l), FerroSpinGap.fix p σ ≤ (2 ^ V l : ℝ) := fun σ => by
      unfold FerroSpinGap.fix
      exact_mod_cast (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_finset, card_X])
    have hnn : 0 ≤ ∑ e : Fin n → E l, FerroSpinGap.fix p (FerroSpinGap.net e) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n.factorial),
      abs_of_nonneg hnn]
    have hs : ∑ e : Fin n → E l, FerroSpinGap.fix p (FerroSpinGap.net e) ≤ (3 * (V l : ℝ)) ^ n * (2 ^ V l : ℝ) := by
      calc _ ≤ ∑ _e : Fin n → E l, (2 ^ V l : ℝ) := Finset.sum_le_sum fun e _ => hf _
        _ = (3 * (V l : ℝ)) ^ n * (2 ^ V l : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              FerroSpinGap.card_E]; push_cast; rfl
    calc |t * R l ^ 2 / 2| ^ n / (n.factorial : ℝ) * _
        ≤ |t * R l ^ 2 / 2| ^ n / (n.factorial : ℝ) * ((3 * (V l : ℝ)) ^ n * (2 ^ V l : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [mul_pow]; ring
  rw [← Summable.tsum_finsetSum hsum]
  refine tsum_congr fun n => ?_
  rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  let σ := FerroSpinGap.net e
  let cycSet : X l → Q l := fun x => (Finset.univ : Q l).filter fun y => ∃ k : ℕ, (σ ^ k) x = y
  let C := Finset.univ.image cycSet
  have hlen_eq : ∀ x : X l, ferroLen σ x = (cycSet x).card := fun x => by
    have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
    obtain ⟨ord, ho0, ho⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpos : 0 < Function.minimalPeriod σ x := Function.minimalPeriod_pos_of_mem_periodicPts
      ⟨ord, ho0, by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, ho]; rfl⟩
    have hle : Function.minimalPeriod σ x ≤ V l := by
      have hinj : Function.Injective (fun j : Fin (Function.minimalPeriod σ x) => (σ ^ j.val) x) := by
        intro a b hab
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · exfalso
          have h1 : (σ ^ (b.val - a.val)) x = x := by
            apply (σ ^ a.val).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hab.symm
          have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < b.val - a.val)
            (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact h1)
          omega
        · exact Fin.ext heq
        · exfalso
          have h1 : (σ ^ (a.val - b.val)) x = x := by
            apply (σ ^ b.val).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact hab
          have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < a.val - b.val)
            (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact h1)
          omega
      calc Function.minimalPeriod σ x = Fintype.card (Fin (Function.minimalPeriod σ x)) := (Fintype.card_fin _).symm
        _ ≤ Fintype.card (X l) := Fintype.card_le_of_injective _ hinj
        _ = V l := card_X l
    have hhead : ferroLen σ x = Function.minimalPeriod σ x := by
      unfold ferroLen
      have hmem : ∀ j, j ∈ (List.range (ferroV l + 1)).filter
          (fun j => decide (0 < j ∧ (σ ^ j) x = x)) ↔ j ≤ V l ∧ 0 < j ∧ (σ ^ j) x = x := fun j => by
        simp [List.mem_filter, List.mem_range, ferroV, V]
      have hsorted := (List.pairwise_lt_range (n := ferroV l + 1)).filter
        (fun j => decide (0 < j ∧ (σ ^ j) x = x))
      cases hL : (List.range (ferroV l + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x)) with
      | nil =>
        have hm := (hmem (Function.minimalPeriod σ x)).mpr ⟨hle, hpos, by
          have := Function.isPeriodicPt_minimalPeriod σ x
          rwa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] at this⟩
        rw [hL] at hm; simp at hm
      | cons hd tl =>
        simp only [List.headD_cons]
        have hhd := (hmem hd).mp (hL ▸ List.mem_cons_self)
        have hge : Function.minimalPeriod σ x ≤ hd := Function.IsPeriodicPt.minimalPeriod_le hhd.2.1
          (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact hhd.2.2)
        have hmp_mem : Function.minimalPeriod σ x ∈ hd :: tl := hL ▸ (hmem _).mpr ⟨hle, hpos, by
          have := Function.isPeriodicPt_minimalPeriod σ x
          rwa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] at this⟩
        rcases List.mem_cons.mp hmp_mem with heq | htl
        · omega
        · rw [hL, List.pairwise_cons] at hsorted; have := hsorted.1 _ htl; omega
    have hcard : (cycSet x).card = Function.minimalPeriod σ x := by
      have hbij : cycSet x = (Finset.range (Function.minimalPeriod σ x)).image (fun k => (σ ^ k) x) := by
        ext y; simp only [cycSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨k % Function.minimalPeriod σ x, Nat.mod_lt _ hpos, ?_⟩
          have hpow : ∀ q : ℕ, (σ ^ (Function.minimalPeriod σ x * q)) x = x := fun q => by
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply,
                show (σ ^ Function.minimalPeriod σ x) x = x by
                  rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod σ x, ih]
          conv_rhs => rw [← Nat.div_add_mod k (Function.minimalPeriod σ x)]
          rw [add_comm, pow_add, Equiv.Perm.mul_apply, hpow]
        · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
      rw [hbij, Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exfalso
        have h1 : (σ ^ (b - a)) x = x := by
          apply (σ ^ a).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hab.symm
        have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < b - a)
          (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact h1)
        omega
      · exact heq
      · exfalso
        have h1 : (σ ^ (a - b)) x = x := by
          apply (σ ^ b).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact hab
        have := Function.IsPeriodicPt.minimalPeriod_le (by omega : 0 < a - b)
          (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]; exact h1)
        omega
    rw [hhead, hcard]
  have hcyc_eq : ∀ x y : X l, y ∈ cycSet x → cycSet y = cycSet x := fun x y hy => by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨ord, ho0, ho⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
    ext z; simp only [cycSet, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨m, rfl⟩; exact ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply, hk]⟩
    · rintro ⟨m, rfl⟩
      refine ⟨m + (ord - k % ord), ?_⟩
      have hk' : (σ ^ (k % ord)) x = y := by
        rw [← hk]; conv_rhs => rw [← Nat.div_add_mod k ord, pow_add, pow_mul, ho, one_pow, one_mul]
      rw [← hk', ← Equiv.Perm.mul_apply, ← pow_add,
        show m + (ord - k % ord) + k % ord = m + ord by have := Nat.mod_lt k ho0; omega,
        pow_add, ho, mul_one]
  have hsum_inv : ∑ x : X l, (1 : ℝ) / ((cycSet x).card : ℝ) = (C.card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := C)
      (g := cycSet) (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun x : X l => (1 : ℝ) / ((cycSet x).card : ℝ))]
    have hconst : ∀ O ∈ C, ∑ x ∈ Finset.univ.filter (fun x => cycSet x = O),
        (1 : ℝ) / ((cycSet x).card : ℝ) = 1 := fun O hO => by
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hO
      have heq : Finset.univ.filter (fun x => cycSet x = cycSet x₀) = cycSet x₀ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
        · intro h; exact h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, 0, by simp⟩
        · exact hcyc_eq x₀ y
      rw [heq]
      have hpos : (0 : ℝ) < (cycSet x₀).card := by
        have hpos_n : 0 < (cycSet x₀).card := Finset.card_pos.mpr ⟨x₀, by simp [cycSet]; exact ⟨0, by simp⟩⟩
        exact_mod_cast hpos_n
      calc ∑ x ∈ cycSet x₀, (1 : ℝ) / ((cycSet x).card : ℝ)
          = ∑ _x ∈ cycSet x₀, (1 : ℝ) / ((cycSet x₀).card : ℝ) :=
            Finset.sum_congr rfl fun x hx => by rw [hcyc_eq x₀ x hx]
        _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hpos.ne']
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hwt : ferroWt 0 σ = (2 : ℝ) ^ C.card := by
    unfold ferroWt
    rw [Finset.prod_congr rfl fun x _ => show (2 * Real.cosh (0 * (ferroLen σ x : ℝ) / 2)) ^ ((1 : ℝ) / ferroLen σ x) =
        Real.exp (Real.log 2 * ((1 : ℝ) / ((cycSet x).card : ℝ))) by
          rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; simp [hlen_eq x],
      ← Real.exp_sum, ← Finset.mul_sum, hsum_inv, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast]
  have hcard_inv : ((Finset.univ.filter (fun A : Q l => A.image σ = A)).card : ℝ) = (2 : ℝ) ^ C.card := by
    have : (Finset.univ.filter (fun A : Q l => A.image σ = A)).card = C.powerset.card :=
      Finset.card_bij (fun A _ => C.filter (fun O => O ⊆ A))
        (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))
        (fun A hA B hB heq => by
          have hmem : ∀ (S : Q l), S.image σ = S → ∀ x ∈ S, cycSet x ⊆ S := fun S hS x hx y hy => by
            obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hy).2
            clear hy
            induction k with
            | zero => simpa using hx
            | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hS ▸ Finset.mem_image_of_mem _ ih
          ext x; constructor
          · intro hxA
            have hm : cycSet x ∈ C.filter (fun O => O ⊆ A) :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hmem A (Finset.mem_filter.mp hA).2 x hxA⟩
            have hmB : cycSet x ∈ C.filter (fun O => O ⊆ B) := by rwa [← heq]
            exact (Finset.mem_filter.mp hmB).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, 0, by simp⟩)
          · intro hxB
            have hm : cycSet x ∈ C.filter (fun O => O ⊆ B) :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hmem B (Finset.mem_filter.mp hB).2 x hxB⟩
            have hmA : cycSet x ∈ C.filter (fun O => O ⊆ A) := by rwa [heq]
            exact (Finset.mem_filter.mp hmA).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, 0, by simp⟩))
        (fun S hS => by
          let A : Q l := S.biUnion id
          have hAinv : A.image σ = A := by
            obtain ⟨ord, ho0, ho⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ)
            ext y; constructor
            · intro hy; obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨O, hOS, hxO⟩ := Finset.mem_biUnion.mp hxA
              obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hS hOS)
              obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hxO).2
              exact Finset.mem_biUnion.mpr ⟨cycSet x₀, hOS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩⟩
            · intro hy; obtain ⟨O, hOS, hyO⟩ := Finset.mem_biUnion.mp hy
              obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hS hOS)
              obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hyO).2
              refine Finset.mem_image.mpr ⟨(σ ^ (k + ord - 1)) x₀,
                Finset.mem_biUnion.mpr ⟨cycSet x₀, hOS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, rfl⟩⟩, ?_⟩
              rw [← Equiv.Perm.mul_apply, ← pow_succ', show k + ord - 1 + 1 = k + ord by omega, pow_add, ho, mul_one]
          refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAinv⟩, ?_⟩
          ext O; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hOC, hOA⟩
            obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hOC
            obtain ⟨O', hO'S, hxO'⟩ := Finset.mem_biUnion.mp (hOA (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, 0, by simp⟩))
            obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hS hO'S)
            exact (hcyc_eq x₁ x₀ hxO') ▸ hO'S
          · intro hOS; exact ⟨Finset.mem_powerset.mp hS hOS, fun y hy => Finset.mem_biUnion.mpr ⟨O, hOS, hy⟩⟩)
    rw [this, Finset.card_powerset]; push_cast; rfl
  rw [show ferroNet e = σ from rfl, hwt, ← hcard_inv]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun A : Q l => A.image σ = A)) (t := Finset.range (V l + 1))
    (g := fun A : Q l => A.card)
    (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by have := Finset.card_le_univ A; rwa [card_X] at this)))
    (fun _ : Q l => (1 : ℝ))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold FerroSpinGap.fix; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; congr 1; ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ, and_comm]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩

lemma trace_heat_pos (l : ℕ) (t : ℝ) (ht : 0 ≤ t) : 0 < (Matrix.trace (heat l t)).re := by
  rw [trace_heat_eq_ferroZ, Complex.ofReal_re]
  have h := ferroZ_ge_ground_mult l (by positivity : 0 ≤ t * R l ^ 2)
  linarith [show (0 : ℝ) < (ferroV l : ℝ) + 1 by positivity]

lemma trace_rho_sector_true_eq {l p : ℕ} {t b : ℝ} (hp : 2 * p ≤ V l) :
    ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), rho true t b l A A =
      ((((V l : ℝ) - 2 * p + 1) * FerroSpinGap.W l (t * R l ^ 2) p /
        (Matrix.trace (heat l t)).re : ℝ) : ℂ) := by
  have htr : Matrix.trace (heat l t) = ((Matrix.trace (heat l t)).re : ℂ) := by
    rw [trace_heat_eq_ferroZ, Complex.ofReal_re]
  have h1 : ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), rho true t b l A A =
      (((V l : ℝ) - 2 * p + 1 : ℝ) : ℂ) / Matrix.trace (heat l t) *
        ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p),
          ∑ C ∈ (Finset.univ : Q l).powersetCard p, (top p A C : ℂ) * heat l t C A := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A hA => by
      simp [rho, (Finset.mem_filter.mp hA).2, hp]
  have h2 : ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p),
      ∑ C ∈ (Finset.univ : Q l).powersetCard p, (top p A C : ℂ) * heat l t C A =
      ((FerroSpinGap.W l (t * R l ^ 2) p : ℝ) : ℂ) := by
    rw [← trace_topMat_mul_heatSec hp t]
    exact Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩)
      fun A _ => Finset.sum_bij (fun C hC => ⟨C, (Finset.mem_powersetCard.mp hC).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun C _ => ⟨C.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, C.2⟩, rfl⟩)
        (fun _ _ => rfl)
  rw [h1, h2, htr]; simp only [Complex.ofReal_re]; push_cast; ring

lemma trace_rho_eq_one (sel : Bool) {t b : ℝ} (ht : 0 < t) (l : ℕ) :
    Matrix.trace (rho sel t b l) = 1 := by
  cases sel with
  | false =>
    simp only [Matrix.trace, Matrix.diag, rho, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte]
    have hden_eq : (∑ C : Q l, (Real.exp (-b * C.card) : ℂ) * heat l t C C) =
        ((∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun C _ => by rw [Complex.ofReal_mul, ← heat_diag_eq_re]
    have hden_pos : 0 < ∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re :=
      Finset.sum_pos (fun C _ => mul_pos (Real.exp_pos _) (heat_diag_pos l t C)) Finset.univ_nonempty
    rw [← Finset.sum_div, hden_eq]
    exact div_self (Complex.ofReal_ne_zero.mpr hden_pos.ne')
  | true =>
    simp only [Matrix.trace, Matrix.diag]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (V l + 1))
      (g := fun A : Q l => A.card) (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have := Finset.card_le_univ A; rwa [card_X] at this))) (fun A : Q l => rho true t b l A A)]
    have hpart : ∑ p ∈ Finset.range (V l + 1),
        ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), rho true t b l A A =
        ∑ p ∈ Finset.range (V l / 2 + 1),
          ((((V l : ℝ) - 2 * p + 1) * FerroSpinGap.W l (t * R l ^ 2) p /
            (Matrix.trace (heat l t)).re : ℝ) : ℂ) := by
      symm
      rw [Finset.sum_congr rfl fun p hp => (trace_rho_sector_true_eq (by have := Finset.mem_range.mp hp; omega)).symm]
      refine Finset.sum_subset (fun p hp => Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega))
        fun p _ hp => Finset.sum_eq_zero fun A hA => ?_
      have hgt : ¬ 2 * p ≤ V l := by
        intro hle; exact hp (Finset.mem_range.mpr (by omega))
      simp [rho, (Finset.mem_filter.mp hA).2, hgt]
    rw [hpart, ← Complex.ofReal_sum, ← Finset.sum_div, sum_W_eq_sum_bg_fix]
    have htr : ∑ p ∈ Finset.range (V l + 1), FerroSpinGap.bg l (t * R l ^ 2) (FerroSpinGap.fix p) =
        (Matrix.trace (heat l t)).re := by
      have h := congrArg Complex.re (trace_heat_eq_sum_sectors l t)
      simp only [Complex.re_sum, Complex.ofReal_re] at h
      exact h.symm
    rw [htr, div_self (trace_heat_pos l t ht.le).ne', Complex.ofReal_one]

/-! ### Uniform exponential tail in `p` -/

lemma gap_ge_div_R_sq (l : ℕ) : 8 / R l ^ 2 ≤ FerroSpinGap.gap l := by
  unfold FerroSpinGap.gap FerroSpinGap.R
  have hR : (3 : ℝ) ≤ R l := FerroSpinGap.R_ge_three l
  have hsin := Real.mul_le_sin (by positivity : 0 ≤ Real.pi / R l) (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos])
  have h2 : 2 / R l ≤ Real.sin (Real.pi / R l) := by
    rwa [show (2 / Real.pi) * (Real.pi / R l) = 2 / R l by field_simp [Real.pi_pos.ne']] at hsin
  rw [show 2 * Real.pi / R l = 2 * (Real.pi / R l) by ring, Real.cos_two_mul']
  have hsq : (2 / R l) ^ 2 ≤ Real.sin (Real.pi / R l) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h8 : 8 / R l ^ 2 = 2 * (2 / R l) ^ 2 := by field_simp [(R_pos l).ne']; ring
  have hcs := Real.sin_sq_add_cos_sq (Real.pi / R l)
  linarith

lemma W_nonneg (l p : ℕ) (hp : 2 * p ≤ V l) (β : ℝ) : 0 ≤ FerroSpinGap.W l β p := by
  rw [FerroSpinGap.W_eq_sum_kEval l p hp β]
  exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

private lemma exp_tail_Z_half {t : ℝ} (ht : 0 < t) (l : ℕ) (hβ_half_ge : 1 ≤ t / 2 * R l ^ 2) :
    ∑ r ∈ Finset.range (V l / 2 + 1),
      ((V l : ℝ) - 2 * r + 1) * FerroSpinGap.W l (t / 2 * R l ^ 2) r ≤
      ((V l : ℝ) + 1) * Real.exp (ferroC * (t / 2) ^ (-(3 : ℝ) / 2)) := by
  have h1 := trace_heat_eq_ferroZ l (t / 2)
  rw [trace_heat_eq_sum_sectors l (t / 2), ← Complex.ofReal_sum, ← sum_W_eq_sum_bg_fix] at h1
  rw [Complex.ofReal_injective h1]
  refine (ferroZ_le_uniform_bound l hβ_half_ge).trans_eq ?_
  have hV : (ferroV l : ℝ) = R l ^ 3 := by unfold ferroV R; push_cast; ring
  have hrp : (t / 2 * R l ^ 2) ^ (-(3 : ℝ) / 2) = (t / 2) ^ (-(3 : ℝ) / 2) * R l ^ (-3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (R l) 2,
      ← Real.rpow_mul (R_pos l).le]; congr 2; norm_num
  have hcancel : R l ^ 3 * R l ^ (-3 : ℝ) = 1 := by
    rw [← Real.rpow_natCast (R l) 3, ← Real.rpow_add (R_pos l)]; norm_num
  have hexp : ferroC * (ferroV l : ℝ) * (t / 2 * R l ^ 2) ^ (-(3 : ℝ) / 2) =
      ferroC * (t / 2) ^ (-(3 : ℝ) / 2) := by
    rw [hV, hrp]
    calc ferroC * R l ^ 3 * ((t / 2) ^ (-(3 : ℝ) / 2) * R l ^ (-3 : ℝ))
        = ferroC * (t / 2) ^ (-(3 : ℝ) / 2) * (R l ^ 3 * R l ^ (-3 : ℝ)) := by ring
      _ = ferroC * (t / 2) ^ (-(3 : ℝ) / 2) := by rw [hcancel, mul_one]
  rw [hexp]; rfl

private lemma exp_tail_W_step {t : ℝ} (ht : 0 < t) {l p : ℕ} (hp : 2 * p ≤ V l)
    (hasy : 1 ≤ p →
      |FerroSpinGap.E₀ l p / (FerroSpinGap.gap l * ↑p * (1 - ↑p / ↑(FerroSpinGap.V l))) - 1| ≤ 1 / 2) :
    FerroSpinGap.W l (t * R l ^ 2) p ≤
      Real.exp (-t * p) * FerroSpinGap.W l (t / 2 * R l ^ 2) p := by
  by_cases hp0 : p = 0
  · subst hp0; simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    rw [FerroSpinGap.W_eq_sum_kEval l 0 hp, FerroSpinGap.W_eq_sum_kEval l 0 hp]
    exact Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (R l)]) (FerroSpinGap.kEval_nonneg l 0 i))
  · have hA := hasy (Nat.pos_of_ne_zero hp0)
    have hden_pos : 0 < FerroSpinGap.gap l * p * (1 - (p : ℝ) / V l) := by
      have := FerroSpinGap.gap_pos l
      have : (p : ℝ) / V l < 1 := by rw [div_lt_one (V_real_pos l)]; exact_mod_cast (by omega : p < V l)
      positivity
    have hE₀ : (1 / 2 : ℝ) * (FerroSpinGap.gap l * p * (1 - (p : ℝ) / V l)) ≤ FerroSpinGap.E₀ l p :=
      (le_div_iff₀ hden_pos).mp (by linarith [(abs_le.mp hA).1])
    have h1sub : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) / V l := by
      have : (p : ℝ) / V l ≤ 1 / 2 := by
        rw [div_le_iff₀ (V_real_pos l)]; linarith [show (2 : ℝ) * p ≤ V l by exact_mod_cast hp]
      linarith
    have hE₀_ge : 2 * p / R l ^ 2 ≤ FerroSpinGap.E₀ l p := by
      have hgp : 8 / R l ^ 2 * (p : ℝ) ≤ FerroSpinGap.gap l * (p : ℝ) :=
        mul_le_mul_of_nonneg_right (gap_ge_div_R_sq l) (Nat.cast_nonneg p)
      have hgp2 : (8 / R l ^ 2 * (p : ℝ)) * (1 / 2) ≤
          (FerroSpinGap.gap l * (p : ℝ)) * (1 - (p : ℝ) / V l) :=
        mul_le_mul hgp h1sub (by norm_num) (mul_nonneg (FerroSpinGap.gap_pos l).le (Nat.cast_nonneg p))
      calc 2 * (p : ℝ) / R l ^ 2 = (1 / 2) * ((8 / R l ^ 2 * p) * (1 / 2)) := by ring
        _ ≤ (1 / 2) * (FerroSpinGap.gap l * p * (1 - (p : ℝ) / V l)) := by linarith
        _ ≤ FerroSpinGap.E₀ l p := hE₀
    rw [FerroSpinGap.W_eq_sum_kEval l p hp, FerroSpinGap.W_eq_sum_kEval l p hp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hk := FerroSpinGap.E₀_le_kEval (FerroSpinGap.kDim_pos hp) i
    have hmul : t * p ≤ (t / 2 * R l ^ 2) * FerroSpinGap.kEval l p i := by
      rw [← show t / 2 * R l ^ 2 * (2 * p / R l ^ 2) = t * p by field_simp [(R_pos l).ne']]
      exact mul_le_mul_of_nonneg_left (hE₀_ge.trans hk) (by positivity)
    linarith

private lemma exp_tail_small_exp {t : ℝ} (ht : 0 < t) {l p : ℕ}
    (hsmall : ¬ 4 * p ≤ V l) (hRbig : 64 / t ^ 2 ≤ R l) :
    ((V l : ℝ) + 1) * Real.exp (-(t / 2) * p) ≤ 2 := by
  have hx : t / 8 * (V l : ℝ) ≤ (t / 2) * p := by
    have : (V l : ℝ) < 4 * p := by exact_mod_cast (not_le.mp hsmall)
    nlinarith
  calc ((V l : ℝ) + 1) * Real.exp (-(t / 2) * p)
      ≤ ((V l : ℝ) + 1) * Real.exp (-(t / 8 * (V l : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = ((V l : ℝ) + 1) / Real.exp (t / 8 * (V l : ℝ)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
    _ ≤ 2 := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        have hVr : (V l : ℝ) = ((l : ℝ) + 3) ^ 3 := V_eq_R_pow l
        have hq : 1 + (t / 8 * (V l : ℝ)) ^ 2 / 2 ≤ Real.exp (t / 8 * (V l : ℝ)) := by
          have h1 := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ t / 8 * (V l : ℝ)) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h1
          rw [← hVr] at h1
          linarith [show (0 : ℝ) ≤ t / 8 * (V l : ℝ) by positivity]
        have hR3 : R l ≤ (V l : ℝ) := by
          rw [V_eq_R_pow]; have hR1 : (1 : ℝ) ≤ R l := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) l]
          have hsq : R l ≤ R l ^ 2 := by nlinarith
          nlinarith
        have hVbig : 64 / t ^ 2 ≤ (V l : ℝ) := hRbig.trans hR3
        have h2 : 1 ≤ (t / 8) ^ 2 * (V l : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hVbig (by positivity : 0 ≤ (t / 8) ^ 2)
          rwa [show (t / 8) ^ 2 * (64 / t ^ 2) = 1 by field_simp [ht.ne']; ring] at hmul
        have h3 : (V l : ℝ) ≤ ((t / 8) ^ 2 * (V l : ℝ)) * (V l : ℝ) :=
          le_mul_of_one_le_left (V_real_pos l).le h2
        have h4 : (t / 8 * (V l : ℝ)) ^ 2 = ((t / 8) ^ 2 * (V l : ℝ)) * (V l : ℝ) := by ring
        linarith

private lemma exp_tail_W_arith {t V0 p0 W1 W2 Ch : ℝ}
    (ht : 0 < t) (hV0 : 0 < V0) (hp0 : 0 ≤ p0) (h2p : 2 * p0 ≤ V0)
    (hW2 : 0 ≤ W2) (hCh : 0 < Ch)
    (hstep : W1 ≤ Real.exp (-t * p0) * W2)
    (hterm : (V0 - 2 * p0 + 1) * W2 ≤ (V0 + 1) * Ch)
    (hsmall_bd : ¬ 4 * p0 ≤ V0 → (V0 + 1) * Real.exp (-(t / 2) * p0) ≤ 2) :
    W1 ≤ (2 * Ch) * Real.exp (-(t / 2) * p0) := by
  by_cases hsmall : 4 * p0 ≤ V0
  · have hW_half : W2 ≤ 2 * Ch := by
      have hfac : (V0 + 1) / 2 ≤ V0 - 2 * p0 + 1 := by linarith
      have h1 : (V0 + 1) / 2 * W2 ≤ (V0 + 1) * Ch :=
        (mul_le_mul_of_nonneg_right hfac hW2).trans hterm
      exact le_of_mul_le_mul_left (by linarith : (V0 + 1) * W2 ≤ (V0 + 1) * (2 * Ch)) (by linarith)
    refine hstep.trans ?_
    have hex : Real.exp (-t * p0) ≤ Real.exp (-(t / 2) * p0) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-t * p0) * W2
        ≤ Real.exp (-(t / 2) * p0) * (2 * Ch) := mul_le_mul hex hW_half hW2 (Real.exp_pos _).le
      _ = (2 * Ch) * Real.exp (-(t / 2) * p0) := mul_comm _ _
  · have hW_half : W2 ≤ (V0 + 1) * Ch := by
      have h1 : 1 * W2 ≤ (V0 + 1) * Ch := (mul_le_mul_of_nonneg_right (by linarith) hW2).trans hterm
      linarith
    have hse := hsmall_bd hsmall
    refine hstep.trans ?_
    calc Real.exp (-t * p0) * W2
        ≤ (Real.exp (-(t / 2) * p0) * Real.exp (-(t / 2) * p0)) * ((V0 + 1) * Ch) := by
          rw [← Real.exp_add, show -(t / 2) * p0 + -(t / 2) * p0 = -t * p0 by ring]
          exact mul_le_mul_of_nonneg_left hW_half (Real.exp_pos _).le
      _ = Ch * ((V0 + 1) * Real.exp (-(t / 2) * p0)) * Real.exp (-(t / 2) * p0) := by ring
      _ ≤ (2 * Ch) * Real.exp (-(t / 2) * p0) := by
          have := mul_le_mul_of_nonneg_left hse hCh.le
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

lemma exp_tail_W {t : ℝ} (ht : 0 < t) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ p : ℕ, 2 * p ≤ V l →
      FerroSpinGap.W l (t * R l ^ 2) p ≤ C * Real.exp (-c * p) := by
  obtain ⟨L1, hL1⟩ := FerroSpinGap.final_asymptotic (1 / 2) (by norm_num)
  obtain ⟨L2, hL2⟩ := exists_nat_gt (Real.sqrt (2 / t))
  obtain ⟨L3, hL3⟩ := exists_nat_gt (64 / t ^ 2)
  have hCh_pos : 0 < Real.exp (ferroC * (t / 2) ^ (-(3 : ℝ) / 2)) := Real.exp_pos _
  refine ⟨t / 2, 2 * Real.exp (ferroC * (t / 2) ^ (-(3 : ℝ) / 2)),
    half_pos ht, mul_pos two_pos hCh_pos, max L1 (max L2 L3), fun l hl p hp => ?_⟩
  have hl1 : L1 ≤ l := (le_max_left _ _).trans hl
  have hl2 : L2 ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have hl3 : L3 ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  have hβ_half_ge : 1 ≤ t / 2 * R l ^ 2 := by
    have hR : Real.sqrt (2 / t) ≤ R l := by
      unfold R; linarith [show (L2 : ℝ) ≤ (l : ℝ) by exact_mod_cast hl2]
    have hsq : 2 / t ≤ R l ^ 2 :=
      (Real.sq_sqrt (div_nonneg zero_le_two ht.le)).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2)
    have hmul := mul_le_mul_of_nonneg_left hsq (half_pos ht).le
    have hcancel : t / 2 * (2 / t) = 1 := by field_simp [ht.ne']
    rwa [hcancel] at hmul
  have hZ_half := exp_tail_Z_half ht l hβ_half_ge
  have hW_step := exp_tail_W_step ht hp (fun hp1 => hL1 l hl1 p hp1 hp)
  have hterm_nn : ∀ r ∈ Finset.range (V l / 2 + 1),
      0 ≤ ((V l : ℝ) - 2 * (r : ℝ) + 1) * FerroSpinGap.W l (t / 2 * R l ^ 2) r := fun r hr => by
    have h2r : 2 * r ≤ V l := by have := Finset.mem_range.mp hr; omega
    have h2r' : (2 : ℝ) * (r : ℝ) ≤ (V l : ℝ) := by exact_mod_cast h2r
    exact mul_nonneg (by linarith) (W_nonneg l r h2r _)
  have hterm_le : ((V l : ℝ) - 2 * (p : ℝ) + 1) * FerroSpinGap.W l (t / 2 * R l ^ 2) p ≤
      ((V l : ℝ) + 1) * Real.exp (ferroC * (t / 2) ^ (-(3 : ℝ) / 2)) :=
    (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (by omega))).trans hZ_half
  have hRbig : 64 / t ^ 2 ≤ R l := by unfold R; linarith [show (L3 : ℝ) ≤ (l : ℝ) by exact_mod_cast hl3]
  have h2pr : (2 : ℝ) * (p : ℝ) ≤ (V l : ℝ) := by exact_mod_cast hp
  exact exp_tail_W_arith (V0 := (V l : ℝ)) (p0 := (p : ℝ))
    (W1 := FerroSpinGap.W l (t * R l ^ 2) p) (W2 := FerroSpinGap.W l (t / 2 * R l ^ 2) p)
    (Ch := Real.exp (ferroC * (t / 2) ^ (-(3 : ℝ) / 2)))
    ht (V_real_pos l) (Nat.cast_nonneg p) h2pr
    (W_nonneg l p hp _) hCh_pos hW_step hterm_le fun hs =>
    exp_tail_small_exp ht (fun h4 => hs (by exact_mod_cast h4)) hRbig

lemma bg_fix_eq_sum_W (l : ℕ) (β : ℝ) (m : ℕ) :
    FerroSpinGap.bg l β (FerroSpinGap.fix m) =
      ∑ r ∈ Finset.range (m + 1), FerroSpinGap.W l β r := by
  induction m with
  | zero => simp [FerroSpinGap.W]
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; simp [FerroSpinGap.W]

lemma trace_heatSec_uniform_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ p ≤ V l,
      (Matrix.trace (heatSec l p t)).re ≤ C := by
  obtain ⟨c, C0, hc, hC0, L₀, hL₀⟩ := exp_tail_W ht
  have hrlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨C0 / (1 - Real.exp (-c)), div_pos hC0 (by linarith), L₀, fun l hl p hp => ?_⟩
  rw [trace_heatSec_eq_bg, Complex.ofReal_re]
  have hle : FerroSpinGap.bg l (t * R l ^ 2) (FerroSpinGap.fix p) ≤
      FerroSpinGap.bg l (t * R l ^ 2) (FerroSpinGap.fix (min p (V l - p))) := by
    by_cases h : p ≤ V l - p
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), bg_fix_compl l _ hp]
  refine hle.trans ?_
  rw [bg_fix_eq_sum_W]
  calc ∑ r ∈ Finset.range (min p (V l - p) + 1), FerroSpinGap.W l (t * R l ^ 2) r
      ≤ ∑ r ∈ Finset.range (min p (V l - p) + 1), C0 * (Real.exp (-c)) ^ r :=
        Finset.sum_le_sum fun r hr => by
          have := hL₀ l hl r (by have := Finset.mem_range.mp hr; omega)
          rwa [show -c * (r : ℝ) = (r : ℝ) * (-c) by ring, Real.exp_nat_mul] at this
    _ = C0 * ∑ r ∈ Finset.range (min p (V l - p) + 1), (Real.exp (-c)) ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ C0 * (1 - Real.exp (-c))⁻¹ := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one (Real.exp_pos _).le hrlt).sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq
          (tsum_geometric_of_lt_one (Real.exp_pos _).le hrlt)) hC0.le
    _ = C0 / (1 - Real.exp (-c)) := by rw [div_eq_mul_inv]

lemma trace_rho_sector_nonneg (sel : Bool) {t b : ℝ} (ht : 0 < t) (l p : ℕ) :
    0 ≤ ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re := by
  cases sel with
  | false =>
    have hden_pos : 0 < ∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re :=
      Finset.sum_pos (fun C _ => mul_pos (Real.exp_pos _) (heat_diag_pos l t C)) Finset.univ_nonempty
    have hden_eq : (∑ C : Q l, (Real.exp (-b * C.card) : ℂ) * heat l t C C) =
        ((∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun C _ => by rw [Complex.ofReal_mul, ← heat_diag_eq_re]
    refine Finset.sum_nonneg fun A _ => ?_
    simp only [rho, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, hden_eq]
    rw [heat_diag_eq_re l t A, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (heat_diag_pos l t A).le) hden_pos.le
  | true =>
    by_cases hp : 2 * p ≤ V l
    · rw [← Complex.re_sum, trace_rho_sector_true_eq hp, Complex.ofReal_re]
      exact div_nonneg (mul_nonneg (by linarith [show (2 : ℝ) * p ≤ V l by exact_mod_cast hp]) (W_nonneg l p hp _))
        (trace_heat_pos l t ht.le).le
    · rw [Finset.sum_eq_zero fun A hA => by simp [rho, (Finset.mem_filter.mp hA).2, hp]]

lemma trace_rho_sector_tail (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (q : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ P : ℕ,
      ∑ p ∈ (Finset.range (V l + 1)).filter (fun p => P ≤ p),
        ((1 + p : ℝ) ^ q) *
          (∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re) ≤
      C * Real.exp (-c * P) := by
  obtain ⟨c0, C0, hc0, hC0, L₀, hL₀⟩ := exp_tail_W ht
  obtain ⟨CT, hCT, L1, hL1⟩ := trace_heatSec_uniform_bound ht
  let c : ℝ := min (c0 / 2) (b / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hrlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd_pos : 0 < 1 - Real.exp (-c) := by linarith
  -- Elementary bound `(1 + p)^q * exp(-c * p) ≤ exp(c) * (q! / c^q)`!
  have hMb : ∀ p : ℕ, (1 + (p : ℝ)) ^ q * Real.exp (-c * p) ≤ Real.exp c * ((q.factorial : ℝ) / c ^ q) := fun p => by
    have hx : 0 ≤ c * (1 + (p : ℝ)) := by positivity
    have hpow := Real.pow_div_factorial_le_exp (c * (1 + (p : ℝ))) hx q
    rw [mul_pow] at hpow
    have h1 : (1 + (p : ℝ)) ^ q * Real.exp (-(c * (1 + (p : ℝ)))) ≤ (q.factorial : ℝ) / c ^ q := by
      have hne1 : c ^ q ≠ 0 := pow_ne_zero q hc_pos.ne'
      have hne2 : (q.factorial : ℝ) ≠ 0 := by positivity
      have h2 := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-(c * (1 + (p : ℝ))))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg (Nat.cast_nonneg q.factorial) (pow_nonneg hc_pos.le q))
      have heq : (q.factorial : ℝ) / c ^ q * (c ^ q * (1 + (p : ℝ)) ^ q / (q.factorial : ℝ) *
          Real.exp (-(c * (1 + (p : ℝ))))) = (1 + (p : ℝ)) ^ q * Real.exp (-(c * (1 + (p : ℝ)))) := by
        field_simp [hne1, hne2]
      linarith
    have he : Real.exp (-c * p) = Real.exp c * Real.exp (-(c * (1 + (p : ℝ)))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he]; nlinarith [Real.exp_pos c]
  let M : ℝ := Real.exp c * ((q.factorial : ℝ) / c ^ q)
  have hM_pos : 0 < M := by positivity
  have hgeom_sum : ∀ (V0 P : ℕ) (f : ℕ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ p ∈ (Finset.range (V0 + 1)).filter (fun p => P ≤ p), f p ≤ A * Real.exp (-c * p)) →
      ∑ p ∈ (Finset.range (V0 + 1)).filter (fun p => P ≤ p), f p ≤
        (A / (1 - Real.exp (-c))) * Real.exp (-c * P) := fun V0 P f A hA hf => by
    calc ∑ p ∈ (Finset.range (V0 + 1)).filter (fun p => P ≤ p), f p
        ≤ ∑ p ∈ (Finset.range (V0 + 1)).filter (fun p => P ≤ p), A * Real.exp (-c * p) :=
          Finset.sum_le_sum hf
      _ ≤ ∑ k ∈ Finset.range (V0 + 1), A * Real.exp (-c * ((P + k : ℕ) : ℝ)) := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun k => A * Real.exp (-c * ((P + k : ℕ) : ℝ)))
            (s := ((Finset.range (V0 + 1)).filter (fun p => P ≤ p)).image (· - P))
            (t := Finset.range (V0 + 1))
            (fun k hk => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega))
            (fun _ _ _ => by positivity)
          refine le_trans (le_of_eq ?_) h1
          rw [Finset.sum_image (fun x hx y hy h => by
            have := (Finset.mem_filter.mp hx).2; have := (Finset.mem_filter.mp hy).2; omega)]
          exact Finset.sum_congr rfl fun p hp => by
            rw [show P + (p - P) = p by have := (Finset.mem_filter.mp hp).2; omega]
      _ = (A * Real.exp (-c * P)) * ∑ k ∈ Finset.range (V0 + 1), (Real.exp (-c)) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
            rw [← Real.exp_nat_mul]; push_cast; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (A * Real.exp (-c * P)) * (1 - Real.exp (-c))⁻¹ :=
          mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one (Real.exp_pos _).le hrlt).sum_le_tsum _
            (fun _ _ => by positivity) |>.trans_eq (tsum_geometric_of_lt_one (Real.exp_pos _).le hrlt))
            (by positivity)
      _ = (A / (1 - Real.exp (-c))) * Real.exp (-c * P) := by ring
  refine ⟨c, max (C0 * M / (1 - Real.exp (-c))) (CT * M / (1 - Real.exp (-c))),
    hc_pos, by positivity, max L₀ L1, fun l hl P => ?_⟩
  have hl0 : L₀ ≤ l := (le_max_left _ _).trans hl
  have hl1 : L1 ≤ l := (le_max_right _ _).trans hl
  cases sel with
  | true =>
    have hZ_ge : (V l : ℝ) + 1 ≤ (Matrix.trace (heat l t)).re := by
      rw [trace_heat_eq_ferroZ, Complex.ofReal_re]
      exact ferroZ_ge_ground_mult l (by positivity)
    refine (hgeom_sum (V l) P _ (C0 * M) (by positivity) fun p hp => ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    by_cases hp2 : 2 * p ≤ V l
    · rw [← Complex.re_sum, trace_rho_sector_true_eq hp2, Complex.ofReal_re]
      have hrat : ((V l : ℝ) - 2 * p + 1) / (Matrix.trace (heat l t)).re ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith [Nat.cast_nonneg (α := ℝ) p]
      have h1 : ((V l : ℝ) - 2 * p + 1) * FerroSpinGap.W l (t * R l ^ 2) p / (Matrix.trace (heat l t)).re ≤
          C0 * Real.exp (-c0 * p) := by
        rw [mul_div_right_comm]
        exact (mul_le_mul_of_nonneg_right hrat (W_nonneg l p hp2 _)).trans (by rw [one_mul]; exact hL₀ l hl0 p hp2)
      have hexp : Real.exp (-c0 * p) ≤ Real.exp (-c * p) * Real.exp (-c * p) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [min_le_left (c0 / 2) (b / 2), Nat.cast_nonneg (α := ℝ) p]
      calc (1 + (p : ℝ)) ^ q * _
          ≤ (1 + (p : ℝ)) ^ q * (C0 * (Real.exp (-c * p) * Real.exp (-c * p))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hexp hC0.le)) (by positivity)
        _ = C0 * ((1 + (p : ℝ)) ^ q * Real.exp (-c * p)) * Real.exp (-c * p) := by ring
        _ ≤ (C0 * M) * Real.exp (-c * p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMb p) hC0.le) (Real.exp_pos _).le
    · rw [Finset.sum_eq_zero fun A hA => by simp [rho, (Finset.mem_filter.mp hA).2, hp2], mul_zero]
      positivity
  | false =>
    have hden_eq : (∑ C : Q l, (Real.exp (-b * C.card) : ℂ) * heat l t C C) =
        ((∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun C _ => by rw [Complex.ofReal_mul, ← heat_diag_eq_re]
    have hden_ge : 1 ≤ ∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re := by
      have h0 : heat l t ∅ ∅ = 1 := by
        have hpw : ∀ n : ℕ, (H l ^ n) ∅ ∅ = if n = 0 then 1 else 0 := fun n => by
          rw [H_pow_block (⟨∅, rfl⟩ : FerroSpinGap.HSec l 0) ⟨∅, rfl⟩]
          cases n with
          | zero => simp
          | succ n =>
            have hz : FerroSpinGap.HMat l 0 = 0 := by
              ext ⟨A, hA⟩ ⟨B, hB⟩
              have := Finset.card_eq_zero.mp hA; have := Finset.card_eq_zero.mp hB
              subst_vars
              simp only [FerroSpinGap.HMat_eq_sum, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
                Matrix.one_apply, FerroSpinGap.permMat, FerroSpinGap.permAction, Matrix.zero_apply]
              refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ => ?_)
              simp [Subtype.ext_iff]
            rw [hz, zero_pow (Nat.succ_ne_zero n)]; simp
        unfold heat; rw [ex_apply, tsum_eq_single 0]
        · simp
        · intro n hn; rw [smul_pow, Matrix.smul_apply, hpw n, ite_eq_right hn, smul_zero, mul_zero]
      refine le_trans (by simp [h0]) (Finset.single_le_sum
        (fun C _ => mul_nonneg (Real.exp_pos _).le (heat_diag_pos l t C).le) (Finset.mem_univ (∅ : Q l)))
    refine (hgeom_sum (V l) P _ (CT * M) (by positivity) fun p hp => ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hpV : p ≤ V l := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have hsec_eq : ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho false t b l A A).re =
        Real.exp (-b * p) * (Matrix.trace (heatSec l p t)).re /
          (∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re) := by
      rw [← Complex.re_sum]
      have hs : ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), rho false t b l A A =
          ((Real.exp (-b * p) * (Matrix.trace (heatSec l p t)).re /
            (∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re) : ℝ) : ℂ) := by
        simp only [rho, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte, hden_eq]
        rw [← Finset.sum_div,
          show (∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (Real.exp (-b * A.card) : ℂ) * heat l t A A) =
            (Real.exp (-b * p) : ℂ) * Matrix.trace (heatSec l p t) by
            rw [show (∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (Real.exp (-b * A.card) : ℂ) * heat l t A A) =
                (Real.exp (-b * p) : ℂ) * ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), heat l t A A by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]]
            congr 1; simp only [Matrix.trace, Matrix.diag, heatSec, secMat]
            exact Finset.sum_bij (fun A hA => ⟨A, (Finset.mem_filter.mp hA).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun A _ => ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩, rfl⟩) (fun _ _ => rfl),
          trace_heatSec_eq_bg, Complex.ofReal_re]
        push_cast; rfl
      rw [hs, Complex.ofReal_re]
    rw [hsec_eq]
    have htr_nn : 0 ≤ (Matrix.trace (heatSec l p t)).re := by
      simp only [Matrix.trace, Matrix.diag, heatSec, secMat, Complex.re_sum]
      exact Finset.sum_nonneg fun A _ => (heat_diag_pos l t A.1).le
    have hfrac : Real.exp (-b * p) * (Matrix.trace (heatSec l p t)).re /
        (∑ C : Q l, Real.exp (-b * C.card) * (heat l t C C).re) ≤ CT * Real.exp (-b * p) :=
      (div_le_div_of_nonneg_left (mul_nonneg (Real.exp_pos _).le htr_nn) zero_lt_one hden_ge).trans
        (by rw [div_one, mul_comm]; exact mul_le_mul_of_nonneg_right (hL1 l hl1 p hpV) (Real.exp_pos _).le)
    have hexp : Real.exp (-b * p) ≤ Real.exp (-c * p) * Real.exp (-c * p) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [min_le_right (c0 / 2) (b / 2), Nat.cast_nonneg (α := ℝ) p]
    calc (1 + (p : ℝ)) ^ q * _
        ≤ (1 + (p : ℝ)) ^ q * (CT * (Real.exp (-c * p) * Real.exp (-c * p))) :=
          mul_le_mul_of_nonneg_left (hfrac.trans (mul_le_mul_of_nonneg_left hexp hCT.le)) (by positivity)
      _ = CT * ((1 + (p : ℝ)) ^ q * Real.exp (-c * p)) * Real.exp (-c * p) := by ring
      _ ≤ (CT * M) * Real.exp (-c * p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMb p) hCT.le) (Real.exp_pos _).le

end FerroDQSTL
