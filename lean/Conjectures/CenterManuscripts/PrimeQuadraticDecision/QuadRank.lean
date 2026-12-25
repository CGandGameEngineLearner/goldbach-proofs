import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.QuadAlgebra
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SplitSolvability
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.SmallQuadZero

/-!
# QuadRank

Maximal invertible principal submatrix extraction for symmetric integer matrices `M = quadMat p`,
completing the square (`2 * Δ^2 * f(x) = (Δ x - u₀)^T M (Δ x - u₀) - N`),
elementary `L`-solvability characterizations for:
- `ℓ ∉ col(M)` (any rank),
- Rank 0 (`M = 0`),
- Rank 1 (`rank(M) = 1`, `ℓ ∈ col(M)`),
- Anisotropic `N = 0` (`rank(M) ≥ 2`, `ℓ ∈ col(M)`, `N = 0`),
and rational solvability reduction for `rank(M) ≥ 2`, `ℓ ∈ col(M)`, `N ≠ 0` to `SmallQuadZero`.
-/

namespace PrimeQuadraticDecision

open Matrix

section PrincipalMinor

variable {n : ℕ}

private lemma det_insert_ne_zero {M : Matrix (Fin n) (Fin n) ℚ} (hMsym : ∀ i j, M i j = M j i)
    (I : Finset (Fin n)) (k : Fin n) (hk : k ∉ I)
    (hI : (M.submatrix (fun i : I => i.1) (fun j : I => j.1)).det ≠ 0)
    (w : Fin n → ℚ) (hw_k : w k = 1) (hw_out : ∀ j, j ∉ I → j ≠ k → w j = 0)
    (hw_I : ∀ i : I, ∑ j : Fin n, M i.1 j * w j = 0)
    (hMk : ∑ j : Fin n, M k j * w j ≠ 0) :
    (M.submatrix (fun i : (insert k I : Finset (Fin n)) => i.1)
                 (fun j : (insert k I : Finset (Fin n)) => j.1)).det ≠ 0 := by
  intro hdet0
  let J := insert k I
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let u : Fin n → ℚ := fun j => if h : j ∈ J then v ⟨j, h⟩ else 0
  have hu_eq : ∀ i : J, ∑ j : Fin n, M i.1 j * u j = 0 := by
    intro i
    have hi := congrFun hv_ker i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [← hi]
    have hsum : ∑ j : Fin n, M i.1 j * u j = ∑ j ∈ J, M i.1 j * u j := by
      symm; apply Finset.sum_subset (Finset.subset_univ J); intro j _ hj; simp [u, hj]
    rw [hsum, ← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [u, j.2]
  have hvk : v ⟨k, Finset.mem_insert_self k I⟩ = 0 := by
    have h1 : ∑ i : Fin n, w i * (∑ j : Fin n, M i j * u j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ J
      · rw [hu_eq ⟨i, hi⟩, mul_zero]
      · have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
        have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k I)
        rw [hw_out i hiI hik, zero_mul]
    have h2 : ∑ i : Fin n, w i * (∑ j : Fin n, M i j * u j) =
        ∑ j : Fin n, u j * (∑ i : Fin n, M j i * w i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hMsym i j]; ring
    rw [h2] at h1
    have h3 : ∑ j : Fin n, u j * (∑ i : Fin n, M j i * w i) =
        u k * (∑ i : Fin n, M k i * w i) := by
      rw [Finset.sum_eq_single k]
      · intro j _ hjk
        by_cases hjI : j ∈ I
        · rw [hw_I ⟨j, hjI⟩, mul_zero]
        · have hjJ : j ∉ J := by simp [J, hjk, hjI]
          simp [u, hjJ]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [h3] at h1
    have huk : u k = 0 := (mul_eq_zero.mp h1).resolve_right hMk
    simpa [u, J] using huk
  -- Now v restricted to I is in ker(M_I), hence 0!
  let vI : I → ℚ := fun i => v ⟨i.1, Finset.mem_insert_of_mem i.2⟩
  have hvI_ker : (M.submatrix (fun i : I => i.1) (fun j : I => j.1)).mulVec vI = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hi := hu_eq ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    have hsum : ∑ j : Fin n, M i.1 j * u j = ∑ j ∈ J, M i.1 j * u j := by
      symm; apply Finset.sum_subset (Finset.subset_univ J); intro j _ hj; simp [u, hj]
    rw [hsum, Finset.sum_insert hk] at hi
    have huk : u k = 0 := by simpa [u, J] using hvk
    rw [huk, mul_zero, zero_add, ← Finset.sum_coe_sort I] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [vI, u, J, j.2]
  have hvI_zero : vI = 0 := by
    by_contra hne
    exact hI (Matrix.exists_mulVec_eq_zero_iff.mp ⟨vI, hne, hvI_ker⟩)
  apply hv_ne
  funext ⟨j, hj⟩
  rcases Finset.mem_insert.mp hj with rfl | hjI
  · exact hvk
  · exact congrFun hvI_zero ⟨j, hjI⟩

private lemma det_insert_two_ne_zero {M : Matrix (Fin n) (Fin n) ℚ} (hMsym : ∀ i j, M i j = M j i)
    (I : Finset (Fin n)) (k l : Fin n) (hk : k ∉ I) (hl : l ∉ I) (hkl : k ≠ l)
    (hI : (M.submatrix (fun i : I => i.1) (fun j : I => j.1)).det ≠ 0)
    (wk wl : Fin n → ℚ)
    (hwk_k : wk k = 1) (hwk_out : ∀ j, j ∉ I → j ≠ k → wk j = 0)
    (hwk_I : ∀ i : I, ∑ j : Fin n, M i.1 j * wk j = 0)
    (hwl_l : wl l = 1) (hwl_out : ∀ j, j ∉ I → j ≠ l → wl j = 0)
    (hwl_I : ∀ i : I, ∑ j : Fin n, M i.1 j * wl j = 0)
    (hMkk : ∑ j : Fin n, M k j * wk j = 0)
    (hMll : ∑ j : Fin n, M l j * wl j = 0)
    (hMkl : ∑ j : Fin n, M l j * wk j ≠ 0) :
    (M.submatrix (fun i : (insert k (insert l I) : Finset (Fin n)) => i.1)
                 (fun j : (insert k (insert l I) : Finset (Fin n)) => j.1)).det ≠ 0 := by
  intro hdet0
  let J := insert k (insert l I)
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let u : Fin n → ℚ := fun j => if h : j ∈ J then v ⟨j, h⟩ else 0
  have hu_eq : ∀ i : J, ∑ j : Fin n, M i.1 j * u j = 0 := by
    intro i
    have hi := congrFun hv_ker i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    rw [← hi]
    have hsum : ∑ j : Fin n, M i.1 j * u j = ∑ j ∈ J, M i.1 j * u j := by
      symm; apply Finset.sum_subset (Finset.subset_univ J); intro j _ hj; simp [u, hj]
    rw [hsum, ← Finset.sum_coe_sort J]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [u, j.2]
  have hMlk : ∑ j : Fin n, M k j * wl j = ∑ j : Fin n, M l j * wk j := by
    have h1 : ∑ i : Fin n, wl i * (∑ j : Fin n, M i j * wk j) =
        ∑ j : Fin n, wk j * (∑ i : Fin n, M j i * wl i) := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hMsym i j]; ring
    have hlhs : ∑ i : Fin n, wl i * (∑ j : Fin n, M i j * wk j) = ∑ j : Fin n, M l j * wk j := by
      rw [Finset.sum_eq_single l]
      · rw [hwl_l, one_mul]
      · intro i _ hil
        by_cases hiI : i ∈ I
        · rw [hwk_I ⟨i, hiI⟩, mul_zero]
        · rw [hwl_out i hiI hil, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ l) hnot
    have hrhs : ∑ j : Fin n, wk j * (∑ i : Fin n, M j i * wl i) = ∑ i : Fin n, M k i * wl i := by
      rw [Finset.sum_eq_single k]
      · rw [hwk_k, one_mul]
      · intro j _ hjk
        by_cases hjI : j ∈ I
        · rw [hwl_I ⟨j, hjI⟩, mul_zero]
        · rw [hwk_out j hjI hjk, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [hlhs, hrhs] at h1
    exact h1.symm
  have hvl : v ⟨l, Finset.mem_insert_of_mem (Finset.mem_insert_self l I)⟩ = 0 := by
    have h1 : ∑ i : Fin n, wk i * (∑ j : Fin n, M i j * u j) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      by_cases hi : i ∈ J
      · rw [hu_eq ⟨i, hi⟩, mul_zero]
      · have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        have hik : i ≠ k := fun h => hi (h ▸ Finset.mem_insert_self k _)
        rw [hwk_out i hiI hik, zero_mul]
    have h2 : ∑ i : Fin n, wk i * (∑ j : Fin n, M i j * u j) =
        ∑ j : Fin n, u j * (∑ i : Fin n, M j i * wk i) := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hMsym i j]; ring
    rw [h2] at h1
    have h3 : ∑ j : Fin n, u j * (∑ i : Fin n, M j i * wk i) =
        u l * (∑ i : Fin n, M l i * wk i) := by
      rw [Finset.sum_eq_single l]
      · intro j _ hjl
        by_cases hjI : j ∈ I
        · rw [hwk_I ⟨j, hjI⟩, mul_zero]
        · by_cases hjk : j = k
          · subst hjk; rw [hMkk, mul_zero]
          · have hjJ : j ∉ J := by simp [J, hjk, hjl, hjI]
            simp [u, hjJ]
      · intro hnot; exact absurd (Finset.mem_univ l) hnot
    rw [h3] at h1
    have hul : u l = 0 := (mul_eq_zero.mp h1).resolve_right hMkl
    simpa [u, J] using hul
  have hvk : v ⟨k, Finset.mem_insert_self k _⟩ = 0 := by
    have h1 : ∑ i : Fin n, wl i * (∑ j : Fin n, M i j * u j) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      by_cases hi : i ∈ J
      · rw [hu_eq ⟨i, hi⟩, mul_zero]
      · have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        have hil : i ≠ l := fun h => hi (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self l I))
        rw [hwl_out i hiI hil, zero_mul]
    have h2 : ∑ i : Fin n, wl i * (∑ j : Fin n, M i j * u j) =
        ∑ j : Fin n, u j * (∑ i : Fin n, M j i * wl i) := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hMsym i j]; ring
    rw [h2] at h1
    have h3 : ∑ j : Fin n, u j * (∑ i : Fin n, M j i * wl i) =
        u k * (∑ i : Fin n, M k i * wl i) := by
      rw [Finset.sum_eq_single k]
      · intro j _ hjk
        by_cases hjI : j ∈ I
        · rw [hwl_I ⟨j, hjI⟩, mul_zero]
        · by_cases hjl : j = l
          · subst hjl; rw [hMll, mul_zero]
          · have hjJ : j ∉ J := by simp [J, hjk, hjl, hjI]
            simp [u, hjJ]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [h3, hMlk] at h1
    have huk : u k = 0 := (mul_eq_zero.mp h1).resolve_right hMkl
    simpa [u, J] using huk
  let vI : I → ℚ := fun i => v ⟨i.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem i.2)⟩
  have hvI_ker : (M.submatrix (fun i : I => i.1) (fun j : I => j.1)).mulVec vI = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hi := hu_eq ⟨i.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem i.2)⟩
    have hsum : ∑ j : Fin n, M i.1 j * u j = ∑ j ∈ J, M i.1 j * u j := by
      symm; apply Finset.sum_subset (Finset.subset_univ J); intro j _ hj; simp [u, hj]
    have hk_not : k ∉ insert l I := by simp [hkl, hk]
    rw [hsum, Finset.sum_insert hk_not, Finset.sum_insert hl] at hi
    have huk : u k = 0 := by simpa [u, J] using hvk
    have hul : u l = 0 := by simpa [u, J] using hvl
    rw [huk, hul, mul_zero, mul_zero, zero_add, zero_add, ← Finset.sum_coe_sort I] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [vI, u, J, j.2]
  have hvI_zero : vI = 0 := by
    by_contra hne
    exact hI (Matrix.exists_mulVec_eq_zero_iff.mp ⟨vI, hne, hvI_ker⟩)
  apply hv_ne
  funext ⟨j, hj⟩
  rcases Finset.mem_insert.mp hj with rfl | hj1
  · exact hvk
  · rcases Finset.mem_insert.mp hj1 with rfl | hjI
    · exact hvl
    · exact congrFun hvI_zero ⟨j, hjI⟩

/-- For any symmetric integer matrix `M : Fin n → Fin n → ℤ`, given a maximal invertible
principal submatrix `I`, the integer adjugate null-vectors `kerVec M I k` lie in `ker(M)`. -/
def minorMat (M : Fin n → Fin n → ℤ) (I : Finset (Fin n)) : Matrix I I ℤ :=
  fun i j => M i.1 j.1

def minorDet (M : Fin n → Fin n → ℤ) (I : Finset (Fin n)) : ℤ :=
  (minorMat M I).det

def kerVec (M : Fin n → Fin n → ℤ) (I : Finset (Fin n)) (k : Fin n) : Fin n → ℤ :=
  fun j =>
    if k ∈ I then 0
    else if j = k then minorDet M I
    else if hji : j ∈ I then
      -(∑ r : I, (minorMat M I).adjugate ⟨j, hji⟩ r * M r.1 k)
    else 0

private lemma minorDet_cast (M : Fin n → Fin n → ℤ) (I : Finset (Fin n)) :
    ((Matrix.of (fun i j : Fin n => (M i j : ℚ))).submatrix
      (fun i : I => i.1) (fun j : I => j.1)).det = (minorDet M I : ℚ) := by
  have h : (Matrix.of (fun i j : Fin n => (M i j : ℚ))).submatrix
      (fun i : I => i.1) (fun j : I => j.1) =
      (Int.castRingHom ℚ).mapMatrix (minorMat M I) := rfl
  rw [h, ← RingHom.map_det]
  rfl

lemma exists_maximal_principal_minor (M : Fin n → Fin n → ℤ) (hMsym : ∀ i j, M i j = M j i) :
    ∃ I : Finset (Fin n), minorDet M I ≠ 0 ∧
      ∀ k : Fin n, ∀ i : Fin n, ∑ j : Fin n, M i j * kerVec M I k j = 0 := by
  classical
  let good : Finset (Finset (Fin n)) := Finset.univ.filter (fun I => minorDet M I ≠ 0)
  have hne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [minorDet]⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := good.exists_max_image Finset.card hne
  have hI_det : minorDet M I ≠ 0 := (Finset.mem_filter.mp hI_mem).2
  let MQ : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun i j => (M i j : ℚ))
  have hMQ_sym : ∀ i j, MQ i j = MQ j i := fun i j => by
    simp only [MQ, Matrix.of_apply]; exact congrArg (Int.cast (R := ℚ)) (hMsym i j)
  have hI_detQ : (MQ.submatrix (fun i : I => i.1) (fun j : I => j.1)).det ≠ 0 := by
    rw [minorDet_cast]; exact_mod_cast hI_det
  have hkerI : ∀ k : Fin n, ∀ i : I, ∑ j : Fin n, M i.1 j * kerVec M I k j = 0 := by
    intro k i
    by_cases hk : k ∈ I
    · simp [kerVec, hk]
    · have hsum : ∑ j : Fin n, M i.1 j * kerVec M I k j =
          M i.1 k * minorDet M I + ∑ j : I, M i.1 j.1 *
            (-(∑ r : I, (minorMat M I).adjugate j r * M r.1 k)) := by
        have hsub : ∑ j : Fin n, M i.1 j * kerVec M I k j =
            ∑ j ∈ insert k I, M i.1 j * kerVec M I k j := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hjk : j ≠ k := fun h => hj (h ▸ Finset.mem_insert_self k I)
          have hjI : j ∉ I := fun h => hj (Finset.mem_insert_of_mem h)
          simp [kerVec, hk, hjk, hjI]
        rw [hsub, Finset.sum_insert hk, ← Finset.sum_coe_sort I]
        congr 1
        · simp [kerVec, hk]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hjk : j.1 ≠ k := fun h => hk (h ▸ j.2)
          simp [kerVec, hk, hjk, j.2]
      rw [hsum]
      have hmul : ∑ j : I, M i.1 j.1 * (∑ r : I, (minorMat M I).adjugate j r * M r.1 k) =
          minorDet M I * M i.1 k := by
        calc ∑ j : I, M i.1 j.1 * (∑ r : I, (minorMat M I).adjugate j r * M r.1 k)
            = ∑ r : I, (∑ j : I, (minorMat M I) i j * (minorMat M I).adjugate j r) * M r.1 k := by
              simp only [Finset.mul_sum, Finset.sum_mul, minorMat]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ r : I, ((minorMat M I * (minorMat M I).adjugate) i r) * M r.1 k := rfl
          _ = ∑ r : I, (if i = r then minorDet M I else 0) * M r.1 k := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
              split_ifs <;> simp [minorDet]
          _ = minorDet M I * M i.1 k := by simp
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith
  have hΔQ : (minorDet M I : ℚ) ≠ 0 := by exact_mod_cast hI_det
  have hdiag : ∀ k : Fin n, k ∉ I → ∑ j : Fin n, M k j * kerVec M I k j = 0 := by
    intro k hk
    by_contra hne0
    let w : Fin n → ℚ := fun j => (kerVec M I k j : ℚ) / (minorDet M I : ℚ)
    have hdet' := det_insert_ne_zero hMQ_sym I k hk hI_detQ w
      (by simp [w, kerVec, hk, hΔQ])
      (fun j hjI hjk => by simp [w, kerVec, hk, hjk, hjI])
      (fun i => by
        have hi := congrArg (Int.cast (R := ℚ)) (hkerI k i)
        push_cast at hi
        have : ∑ j : Fin n, MQ i.1 j * w j = (∑ j : Fin n, (M i.1 j : ℚ) * (kerVec M I k j : ℚ)) / (minorDet M I : ℚ) := by
          simp only [w, MQ, Matrix.of_apply, Finset.sum_div, mul_div_assoc]
        rw [this, hi, zero_div])
      (by
        have : ∑ j : Fin n, MQ k j * w j = (∑ j : Fin n, (M k j : ℚ) * (kerVec M I k j : ℚ)) / (minorDet M I : ℚ) := by
          simp only [w, MQ, Matrix.of_apply, Finset.sum_div, mul_div_assoc]
        rw [this]
        exact div_ne_zero (by exact_mod_cast hne0) hΔQ)
    have hdetZ : minorDet M (insert k I) ≠ 0 := by
      intro h0
      apply hdet'
      rw [minorDet_cast, h0, Int.cast_zero]
    have hmem' : insert k I ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdetZ⟩
    have hle := hI_max (insert k I) hmem'
    rw [Finset.card_insert_of_notMem hk] at hle
    omega
  refine ⟨I, hI_det, fun k l => ?_⟩
  by_cases hk : k ∈ I
  · simp [kerVec, hk]
  by_cases hl : l ∈ I
  · exact hkerI k ⟨l, hl⟩
  by_cases hkl : k = l
  · subst hkl; exact hdiag k hk
  by_contra hne0
  let wk : Fin n → ℚ := fun j => (kerVec M I k j : ℚ) / (minorDet M I : ℚ)
  let wl : Fin n → ℚ := fun j => (kerVec M I l j : ℚ) / (minorDet M I : ℚ)
  have hdet' := det_insert_two_ne_zero hMQ_sym I k l hk hl hkl hI_detQ wk wl
    (by simp [wk, kerVec, hk, hΔQ])
    (fun j hjI hjk => by simp [wk, kerVec, hk, hjk, hjI])
    (fun i => by
      have hi := congrArg (Int.cast (R := ℚ)) (hkerI k i)
      push_cast at hi
      have : ∑ j : Fin n, MQ i.1 j * wk j = (∑ j : Fin n, (M i.1 j : ℚ) * (kerVec M I k j : ℚ)) / (minorDet M I : ℚ) := by
        simp only [wk, MQ, Matrix.of_apply, Finset.sum_div, mul_div_assoc]
      rw [this, hi, zero_div])
    (by simp [wl, kerVec, hl, hΔQ])
    (fun j hjI hjl => by simp [wl, kerVec, hl, hjl, hjI])
    (fun i => by
      have hi := congrArg (Int.cast (R := ℚ)) (hkerI l i)
      push_cast at hi
      have : ∑ j : Fin n, MQ i.1 j * wl j = (∑ j : Fin n, (M i.1 j : ℚ) * (kerVec M I l j : ℚ)) / (minorDet M I : ℚ) := by
        simp only [wl, MQ, Matrix.of_apply, Finset.sum_div, mul_div_assoc]
      rw [this, hi, zero_div])
    (by
      have hi := congrArg (Int.cast (R := ℚ)) (hdiag k hk)
      push_cast at hi
      have : ∑ j : Fin n, MQ k j * wk j = (∑ j : Fin n, (M k j : ℚ) * (kerVec M I k j : ℚ)) / (minorDet M I : ℚ) := by
        simp only [wk, MQ, Matrix.of_apply, Finset.sum_div, mul_div_assoc]
      rw [this, hi, zero_div])
    (by
      have hi := congrArg (Int.cast (R := ℚ)) (hdiag l hl)
      push_cast at hi
      have : ∑ j : Fin n, MQ l j * wl j = (∑ j : Fin n, (M l j : ℚ) * (kerVec M I l j : ℚ)) / (minorDet M I : ℚ) := by
        simp only [wl, MQ, Matrix.of_apply, Finset.sum_div, mul_div_assoc]
      rw [this, hi, zero_div])
    (by
      have : ∑ j : Fin n, MQ l j * wk j = (∑ j : Fin n, (M l j : ℚ) * (kerVec M I k j : ℚ)) / (minorDet M I : ℚ) := by
        simp only [wk, MQ, Matrix.of_apply, Finset.sum_div, mul_div_assoc]
      rw [this]
      exact div_ne_zero (by exact_mod_cast hne0) hΔQ)
  have hdetZ : minorDet M (insert k (insert l I)) ≠ 0 := by
    intro h0
    apply hdet'
    rw [minorDet_cast, h0, Int.cast_zero]
  have hmem' : insert k (insert l I) ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdetZ⟩
  have hle := hI_max (insert k (insert l I)) hmem'
  have hk_not : k ∉ insert l I := by simp [hkl, hk]
  rw [Finset.card_insert_of_notMem hk_not, Finset.card_insert_of_notMem hl] at hle
  omega

/-- Completing the square vector `u₀` for `ℓ ∈ col(M)`: `M * u₀ = -Δ • ℓ`. -/
def centerVec (M : Fin n → Fin n → ℤ) (ℓ : Fin n → ℤ) (I : Finset (Fin n)) : Fin n → ℤ :=
  fun j =>
    if hj : j ∈ I then -(∑ r : I, (minorMat M I).adjugate ⟨j, hj⟩ r * ℓ r.1) else 0

lemma mat_mul_centerVec {M : Fin n → Fin n → ℤ} (hMsym : ∀ i j, M i j = M j i)
    (ℓ : Fin n → ℤ) (I : Finset (Fin n))
    (hker : ∀ k : Fin n, ∀ i : Fin n, ∑ j : Fin n, M i j * kerVec M I k j = 0)
    (hin : ∀ k : Fin n, ∑ j : Fin n, ℓ j * kerVec M I k j = 0) :
    ∀ i : Fin n, ∑ j : Fin n, M i j * centerVec M ℓ I j = -(minorDet M I * ℓ i) := by
  intro i
  by_cases hi : i ∈ I
  · have hsum : ∑ j : Fin n, M i j * centerVec M ℓ I j =
        -(∑ j : I, M i j.1 * (∑ r : I, (minorMat M I).adjugate j r * ℓ r.1)) := by
      have hsub : ∑ j : Fin n, M i j * centerVec M ℓ I j =
          ∑ j ∈ I, M i j * centerVec M ℓ I j := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; simp [centerVec, hj]
      rw [hsub, ← Finset.sum_coe_sort I, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [centerVec, j.2]
    rw [hsum]
    have hmul : ∑ j : I, M i j.1 * (∑ r : I, (minorMat M I).adjugate j r * ℓ r.1) =
        minorDet M I * ℓ i := by
      calc ∑ j : I, M i j.1 * (∑ r : I, (minorMat M I).adjugate j r * ℓ r.1)
          = ∑ r : I, (∑ j : I, (minorMat M I) ⟨i, hi⟩ j * (minorMat M I).adjugate j r) * ℓ r.1 := by
            simp only [Finset.mul_sum, Finset.sum_mul, minorMat]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ r : I, ((minorMat M I * (minorMat M I).adjugate) ⟨i, hi⟩ r) * ℓ r.1 := rfl
        _ = ∑ r : I, (if (⟨i, hi⟩ : I) = r then minorDet M I else 0) * ℓ r.1 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            split_ifs <;> simp [minorDet]
        _ = minorDet M I * ℓ i := by simp
    rw [hmul]
  · -- For i ∉ I, use hin i: ∑ j, ℓ j * kerVec M I i j = 0
    have h0 := hin i
    have hsub : ∑ j : Fin n, ℓ j * kerVec M I i j =
        minorDet M I * ℓ i - ∑ r : I, (∑ j : I, (minorMat M I).adjugate j r * ℓ j.1) * M r.1 i := by
      have h1 : ∑ j : Fin n, ℓ j * kerVec M I i j =
          ∑ j ∈ insert i I, ℓ j * kerVec M I i j := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj
        have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i I)
        have hjI : j ∉ I := fun h => hj (Finset.mem_insert_of_mem h)
        simp [kerVec, hi, hji, hjI]
      rw [h1, Finset.sum_insert hi, ← Finset.sum_coe_sort I]
      have hfst : ℓ i * kerVec M I i i = minorDet M I * ℓ i := by simp [kerVec, hi]; ring
      rw [hfst]
      have hsnd : ∑ j : I, ℓ j.1 * kerVec M I i j.1 =
          -(∑ r : I, (∑ j : I, (minorMat M I).adjugate j r * ℓ j.1) * M r.1 i) := by
        have : ∀ j : I, ℓ j.1 * kerVec M I i j.1 =
            -(∑ r : I, (minorMat M I).adjugate j r * M r.1 i * ℓ j.1) := by
          intro j
          have hji : j.1 ≠ i := fun h => hi (h ▸ j.2)
          simp only [kerVec, hi, hji, j.2, ↓reduceIte, ↓reduceDIte, mul_neg, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun r _ => by ring
        simp_rw [this, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsnd]; ring
    -- Since minorMat M I is symmetric, adjugate is symmetric!
    have hadj_sym : ∀ j r : I, (minorMat M I).adjugate j r = (minorMat M I).adjugate r j := by
      intro j r
      have htr : (minorMat M I)ᵀ = minorMat M I := by
        ext a b; exact hMsym b.1 a.1
      have h := congrArg (fun A => A j r) (Matrix.adjugate_transpose (minorMat M I))
      rw [htr] at h
      exact h.symm
    have hsum : ∑ j : Fin n, M i j * centerVec M ℓ I j =
        -(∑ r : I, (∑ j : I, (minorMat M I).adjugate j r * ℓ j.1) * M r.1 i) := by
      have h1 : ∑ j : Fin n, M i j * centerVec M ℓ I j =
          ∑ j ∈ I, M i j * centerVec M ℓ I j := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; simp [centerVec, hj]
      rw [h1, ← Finset.sum_coe_sort I, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [centerVec, r.2, ↓reduceDIte, mul_neg, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hMsym i r.1, hadj_sym j r]; ring
    rw [hsum]
    linarith

lemma two_mul_quadEval_complete_square (p : QuadInput) (I : Finset (Fin p.1))
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (x : Fin p.1 → ℚ) :
    let Δ : ℤ := minorDet (quadMat p) I
    let u₀ : Fin p.1 → ℤ := centerVec (quadMat p) (quadLin p) I
    let N : ℤ := matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p
    2 * (Δ : ℚ) ^ 2 * quadEval p 1 x =
      (∑ i : Fin p.1, ∑ j : Fin p.1,
        (quadMat p i j : ℚ) * ((Δ : ℚ) * x i - (u₀ i : ℚ)) * ((Δ : ℚ) * x j - (u₀ j : ℚ))) -
      (N : ℚ) := by
  intro Δ u₀ N
  have h1 := quadEval_one_eq p x
  have h2 := two_mul_quadEval_zero p x
  have hMu : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (u₀ j : ℚ) =
      -((Δ : ℚ) * (quadLin p i : ℚ)) := by
    intro i
    have hi := mat_mul_centerVec (quadMat_symm p) (quadLin p) I hker hin i
    exact_mod_cast hi
  have hcross : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x i) * (u₀ j : ℚ) =
      -((Δ : ℚ) ^ 2 * ∑ i : Fin p.1, (quadLin p i : ℚ) * x i) := by
    calc ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x i) * (u₀ j : ℚ)
        = ∑ i : Fin p.1, ((Δ : ℚ) * x i) * (∑ j : Fin p.1, (quadMat p i j : ℚ) * (u₀ j : ℚ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin p.1, ((Δ : ℚ) * x i) * (-((Δ : ℚ) * (quadLin p i : ℚ))) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hMu i]
      _ = -((Δ : ℚ) ^ 2 * ∑ i : Fin p.1, (quadLin p i : ℚ) * x i) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  have hcross2 : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (u₀ i : ℚ) * ((Δ : ℚ) * x j) =
      ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((Δ : ℚ) * x i) * (u₀ j : ℚ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [quadMat_symm p j i]; ring
  have hexp : ∑ i : Fin p.1, ∑ j : Fin p.1,
      (quadMat p i j : ℚ) * ((Δ : ℚ) * x i - (u₀ i : ℚ)) * ((Δ : ℚ) * x j - (u₀ j : ℚ)) =
      (Δ : ℚ) ^ 2 * (∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * x i * x j) +
      2 * (Δ : ℚ) ^ 2 * (∑ i : Fin p.1, (quadLin p i : ℚ) * x i) +
      (matQ (quadMat p) u₀ : ℚ) := by
    have hsplit : ∀ i j : Fin p.1,
        (quadMat p i j : ℚ) * ((Δ : ℚ) * x i - (u₀ i : ℚ)) * ((Δ : ℚ) * x j - (u₀ j : ℚ)) =
        (Δ : ℚ) ^ 2 * ((quadMat p i j : ℚ) * x i * x j) -
        (quadMat p i j : ℚ) * ((Δ : ℚ) * x i) * (u₀ j : ℚ) -
        (quadMat p i j : ℚ) * (u₀ i : ℚ) * ((Δ : ℚ) * x j) +
        (quadMat p i j : ℚ) * (u₀ i : ℚ) * (u₀ j : ℚ) := fun i j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcross2, hcross]
    have hQ : (matQ (quadMat p) u₀ : ℚ) =
        ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (u₀ i : ℚ) * (u₀ j : ℚ) := by
      unfold matQ matB; push_cast; rfl
    rw [hQ]; ring
  rw [hexp]
  have hN : (N : ℚ) = (matQ (quadMat p) u₀ : ℚ) - 2 * (Δ : ℚ) ^ 2 * (quadConst p : ℚ) := by
    dsimp [N]; push_cast; rfl
  rw [hN, h1]
  linear_combination (Δ : ℚ) ^ 2 * h2

end PrincipalMinor

section ElementaryCases

/-- `quadEval p 1` evaluated in `ZMod M` via integer coordinates. -/
def quadEvalInt (p : QuadInput) (x : Fin p.1 → ℤ) : ℤ :=
  (p.2.map (fun t =>
    t.1 * (if t.2.1 = 0 then 1 else if h : t.2.1 - 1 < p.1 then x ⟨t.2.1 - 1, h⟩ else 0) *
          (if t.2.2 = 0 then 1 else if h : t.2.2 - 1 < p.1 then x ⟨t.2.2 - 1, h⟩ else 0))).sum

lemma quadEvalInt_cast (p : QuadInput) (x : Fin p.1 → ℤ) :
    (quadEvalInt p x : ℚ) = quadEval p 1 (fun i => (x i : ℚ)) := by
  unfold quadEvalInt quadEval evalY
  rw [Int.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Int.cast_mul]
  congr 1
  · congr 1
    split_ifs <;> simp
  · split_ifs <;> simp

lemma quadEval_shift_ker (p : QuadInput) (w : Fin p.1 → ℤ)
    (hw : ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * w j = 0)
    (x₀ : Fin p.1 → ℚ) (s : ℚ) :
    quadEval p 1 (fun i => x₀ i + s * (w i : ℚ)) =
      quadEval p 1 x₀ + s * (∑ i : Fin p.1, (quadLin p i : ℚ) * (w i : ℚ)) := by
  have h1 := quadEval_one_eq p (fun i => x₀ i + s * (w i : ℚ))
  have h2 := two_mul_quadEval_zero p (fun i => x₀ i + s * (w i : ℚ))
  have h3 := quadEval_one_eq p x₀
  have h4 := two_mul_quadEval_zero p x₀
  have hMw : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (w j : ℚ) = 0 := by
    intro i; exact_mod_cast hw i
  have hq_shift : ∑ i : Fin p.1, ∑ j : Fin p.1,
      (quadMat p i j : ℚ) * (x₀ i + s * (w i : ℚ)) * (x₀ j + s * (w j : ℚ)) =
      ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * x₀ i * x₀ j := by
    have hsp : ∀ i j : Fin p.1,
        (quadMat p i j : ℚ) * (x₀ i + s * (w i : ℚ)) * (x₀ j + s * (w j : ℚ)) =
        (quadMat p i j : ℚ) * x₀ i * x₀ j +
        s * x₀ i * ((quadMat p i j : ℚ) * (w j : ℚ)) +
        s * x₀ j * ((quadMat p j i : ℚ) * (w i : ℚ)) +
        s ^ 2 * (w i : ℚ) * ((quadMat p i j : ℚ) * (w j : ℚ)) := fun i j => by
      rw [quadMat_symm p j i]; ring
    simp_rw [hsp, Finset.sum_add_distrib]
    have ht1 : ∑ i : Fin p.1, ∑ j : Fin p.1, s * x₀ i * ((quadMat p i j : ℚ) * (w j : ℚ)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.mul_sum, hMw i, mul_zero]
    have ht2 : ∑ i : Fin p.1, ∑ j : Fin p.1, s * x₀ j * ((quadMat p j i : ℚ) * (w i : ℚ)) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      rw [← Finset.mul_sum, hMw j, mul_zero]
    have ht3 : ∑ i : Fin p.1, ∑ j : Fin p.1, s ^ 2 * (w i : ℚ) * ((quadMat p i j : ℚ) * (w j : ℚ)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.mul_sum, hMw i, mul_zero]
    rw [ht1, ht2, ht3]; ring
  have hl_shift : ∑ i : Fin p.1, (quadLin p i : ℚ) * (x₀ i + s * (w i : ℚ)) =
      (∑ i : Fin p.1, (quadLin p i : ℚ) * x₀ i) + s * (∑ i : Fin p.1, (quadLin p i : ℚ) * (w i : ℚ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- If `M w = 0` and `Δ := ℓ · w ≠ 0`, then `quadSol L p ↔ ∃ x : Fin p.1 → ℤ, M₁ ∣ quadEvalInt p x`
where `M₁ = nonSPart inS Δ.natAbs`. -/
lemma not_in_col_sol_iff {S : Set ℕ} {inS : ℕ → Bool}
    (hinS : ∀ q, inS q = true ↔ q ∈ S)
    (hSpr : ∀ q ∈ S, Nat.Prime q)
    (p : QuadInput) (w : Fin p.1 → ℤ)
    (hw : ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * w j = 0)
    (hΔ : ∑ i : Fin p.1, quadLin p i * w i ≠ 0) :
    let L := Algebra.adjoin ℤ ((fun q : ℕ => (q : ℚ)⁻¹) '' S)
    let M₁ := nonSPart inS (∑ i : Fin p.1, quadLin p i * w i).natAbs
    quadSol L p ↔ ∃ x : Fin p.1 → ℤ, (M₁ : ℤ) ∣ quadEvalInt p x := by
  intro L M₁
  let Δ : ℤ := ∑ i : Fin p.1, quadLin p i * w i
  have hΔ_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
  have hM₁_pos : 0 < M₁ := nonSPart_pos inS Δ.natAbs
  have hM₁_cop : ∀ q ∈ S, Nat.Coprime M₁ q := nonSPart_coprime hinS hSpr Δ.natAbs
  have hmod_int : ∀ a : ℤ, modMap M₁ (a : ℚ) = (a : ZMod M₁) := fun a => by
    unfold modMap; simp
  constructor
  · rintro ⟨x, hxL, hxq⟩
    let r : Fin p.1 → ℤ := fun i => ((modMap M₁ (x i)).val : ℤ)
    have hmod_r : ∀ i, modMap M₁ (x i) = (r i : ZMod M₁) := by
      intro i
      have : NeZero M₁ := ⟨Nat.ne_of_gt hM₁_pos⟩
      simp [r, ZMod.natCast_zmod_val]
    have hzero : (quadEvalInt p r : ZMod M₁) = 0 := by
      have hterm : ∀ t ∈ p.2,
          modMap M₁ ((t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2) =
          ((t.1 * (if t.2.1 = 0 then 1 else if h : t.2.1 - 1 < p.1 then r ⟨t.2.1 - 1, h⟩ else 0) *
                  (if t.2.2 = 0 then 1 else if h : t.2.2 - 1 < p.1 then r ⟨t.2.2 - 1, h⟩ else 0) : ℤ) : ZMod M₁) := by
        intro t _
        have hY : ∀ k : ℕ, evalY p.1 1 x k ∈ L ∧
            modMap M₁ (evalY p.1 1 x k) =
              ((if k = 0 then (1 : ℤ) else if h : k - 1 < p.1 then r ⟨k - 1, h⟩ else 0 : ℤ) : ZMod M₁) := by
          intro k
          unfold evalY
          split_ifs with h0 h1
          · exact ⟨L.one_mem, by simpa using hmod_int 1⟩
          · exact ⟨hxL ⟨k - 1, h1⟩, by rw [hmod_r ⟨k - 1, h1⟩]⟩
          · exact ⟨L.zero_mem, by simpa using hmod_int 0⟩
        have h1 := hY t.2.1
        have h2 := hY t.2.2
        have hmul1 : (t.1 : ℚ) * evalY p.1 1 x t.2.1 ∈ L := L.mul_mem (L.intCast_mem t.1) h1.1
        rw [modMap_mul hSpr hM₁_cop hmul1 h2.1,
            modMap_mul hSpr hM₁_cop (L.intCast_mem t.1) h1.1,
            hmod_int t.1, h1.2, h2.2]
        push_cast; rfl
      have hsum_mem : ∀ l : List (ℤ × ℕ × ℕ),
          (∀ t ∈ l, (t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2 ∈ L) →
          (l.map (fun t => (t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2)).sum ∈ L ∧
          modMap M₁ (l.map (fun t => (t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2)).sum =
            (l.map (fun t => modMap M₁ ((t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2))).sum := by
        intro l hl
        induction l with
        | nil => exact ⟨L.zero_mem, by simpa using hmod_int 0⟩
        | cons a tl ih =>
          have ha := hl a List.mem_cons_self
          have htl := ih (fun t ht => hl t (List.mem_cons_of_mem a ht))
          simp only [List.map_cons, List.sum_cons]
          refine ⟨((⟨_, ha⟩ : L) + ⟨_, htl.1⟩).2, ?_⟩
          rw [modMap_add hSpr hM₁_cop ha htl.1, htl.2]
      have hall : ∀ t ∈ p.2, (t.1 : ℚ) * evalY p.1 1 x t.2.1 * evalY p.1 1 x t.2.2 ∈ L := by
        intro t _
        have hY : ∀ k, evalY p.1 1 x k ∈ L := by
          intro k; unfold evalY; split_ifs with h0 h1
          · exact L.one_mem
          · exact hxL ⟨k - 1, h1⟩
          · exact L.zero_mem
        exact L.mul_mem (L.mul_mem (L.intCast_mem t.1) (hY t.2.1)) (hY t.2.2)
      have hmap := (hsum_mem p.2 hall).2
      change modMap M₁ (quadEval p 1 x) = _ at hmap
      rw [hxq] at hmap
      have h0 : modMap M₁ (0 : ℚ) = 0 := by simpa using hmod_int 0
      rw [h0] at hmap
      unfold quadEvalInt
      rw [Int.cast_list_sum, List.map_map]
      rw [hmap]
      congr 1
      apply List.map_congr_left
      intro t ht
      exact (hterm t ht).symm
    exact ⟨r, (ZMod.intCast_zmod_eq_zero_iff_dvd (quadEvalInt p r) M₁).mp hzero⟩
  · rintro ⟨x₀, ⟨k, hk⟩⟩
    have hM₁_dvd : M₁ ∣ Δ.natAbs := nonSPart_dvd inS (Nat.ne_of_gt hΔ_pos)
    let u : ℕ := Δ.natAbs / M₁
    have hu_mul : M₁ * u = Δ.natAbs := Nat.mul_div_cancel' hM₁_dvd
    have hu_pos : 0 < u := Nat.div_pos (Nat.le_of_dvd hΔ_pos hM₁_dvd) hM₁_pos
    have hu_S : ∀ q : ℕ, q.Prime → q ∣ u → q ∈ S :=
      nonSPart_quot_inS hinS hSpr (Nat.ne_of_gt hΔ_pos)
    have hu_inv : (u : ℚ)⁻¹ ∈ L := inv_nat_mem_adjoin rfl hu_pos hu_S
    let s : ℚ := -(quadEvalInt p x₀ : ℚ) / (Δ : ℚ)
    have hsL : s ∈ L := by
      have hΔ_abs : (Δ : ℚ) = (Δ.natAbs : ℚ) ∨ (Δ : ℚ) = -(Δ.natAbs : ℚ) := by
        rcases Int.natAbs_eq Δ with h | h
        · left; simpa using congrArg (Int.cast (R := ℚ)) h
        · right; simpa using congrArg (Int.cast (R := ℚ)) h
      have hM₁0 : (M₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM₁_pos)
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu_pos)
      have hprod : (Δ.natAbs : ℚ) = (M₁ : ℚ) * (u : ℚ) := by exact_mod_cast hu_mul.symm
      have hkQ : (quadEvalInt p x₀ : ℚ) = (M₁ : ℚ) * (k : ℚ) := by exact_mod_cast hk
      rcases hΔ_abs with h | h
      · have hs_eq : s = -(k : ℚ) * (u : ℚ)⁻¹ := by
          dsimp [s]; rw [hkQ, h, hprod]; field_simp [hM₁0, hu0]
        rw [hs_eq]
        exact L.mul_mem (L.neg_mem (L.intCast_mem k)) hu_inv
      · have hs_eq : s = (k : ℚ) * (u : ℚ)⁻¹ := by
          dsimp [s]; rw [hkQ, h, hprod]; field_simp [hM₁0, hu0]
        rw [hs_eq]
        exact L.mul_mem (L.intCast_mem k) hu_inv
    refine ⟨fun i => (x₀ i : ℚ) + s * (w i : ℚ), ?_, ?_⟩
    · intro i
      exact ((⟨_, L.intCast_mem (x₀ i)⟩ : L) + ⟨_, L.mul_mem hsL (L.intCast_mem (w i))⟩).2
    · rw [quadEval_shift_ker p w hw (fun i => (x₀ i : ℚ)) s, ← quadEvalInt_cast]
      have hΔQ : (∑ i : Fin p.1, (quadLin p i : ℚ) * (w i : ℚ)) = (Δ : ℚ) := by
        dsimp [Δ]; push_cast; rfl
      have hΔne : (Δ : ℚ) ≠ 0 := by exact_mod_cast hΔ
      rw [hΔQ]
      dsimp [s]
      field_simp [hΔne]
      ring

/-- Rational solvability equivalence for `r ≥ 2, ℓ ∈ col(M), N ≠ 0`:
`∃ x ∈ ℚ^n, quadEval p 1 x = 0 ↔ ∃ y : Fin (I.card + 1) → ℚ, y ≠ 0 ∧ y^T augMat y = 0`. -/
noncomputable def augMinorMat (p : QuadInput) (I : Finset (Fin p.1)) (N : ℤ) :
    Fin (I.card + 1) → Fin (I.card + 1) → ℤ :=
  let e := I.equivFin
  fun a b =>
    if ha : a.1 < I.card then
      if hb : b.1 < I.card then
        quadMat p (e.symm ⟨a.1, ha⟩).1 (e.symm ⟨b.1, hb⟩).1
      else 0
    else
      if b.1 < I.card then 0 else -N

lemma augMinorMat_symm (p : QuadInput) (I : Finset (Fin p.1)) (N : ℤ) (a b : Fin (I.card + 1)) :
    augMinorMat p I N a b = augMinorMat p I N b a := by
  unfold augMinorMat
  split_ifs with ha hb hb2
  · exact quadMat_symm p _ _
  · rfl
  · rfl
  · rfl

lemma rat_sol_iff_augMinor (p : QuadInput) (I : Finset (Fin p.1))
    (hI_det : minorDet (quadMat p) I ≠ 0)
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0) :
    let Δ := minorDet (quadMat p) I
    let u₀ := centerVec (quadMat p) (quadLin p) I
    let N := matQ (quadMat p) u₀ - 2 * Δ ^ 2 * quadConst p
    N ≠ 0 →
    ((∃ x : Fin p.1 → ℚ, quadEval p 1 x = 0) ↔
      ∃ y : Fin (I.card + 1) → ℚ, y ≠ 0 ∧
        ∑ a, ∑ b, (augMinorMat p I N a b : ℚ) * y a * y b = 0) := by
  intro Δ u₀ N hN
  let e := I.equivFin
  have hΔQ : (Δ : ℚ) ≠ 0 := by exact_mod_cast hI_det
  -- Helper: any vector v : Fin p.1 → ℚ has v^T M v = (v_proj)^T M_I (v_proj)
  -- where v_proj_i = (M v)_i solved against M_I, i.e. M_I * v_proj = (M v)_I!
  have hproj : ∀ v : Fin p.1 → ℚ, ∃ z : Fin I.card → ℚ,
      ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v i * v j =
      ∑ a : Fin I.card, ∑ b : Fin I.card,
        (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * z a * z b := by
    intro v
    -- Define z : Fin I.card → ℚ by z a = v (e.symm a) + ... wait:
    -- Subtract (v k / Δ) * kerVec M I k for each k ∉ I!
    let v' : Fin p.1 → ℚ := fun j =>
      v j - ∑ k : Fin p.1, if k ∈ I then 0 else (v k / (Δ : ℚ)) * (kerVec (quadMat p) I k j : ℚ)
    have hv'_out : ∀ j : Fin p.1, j ∉ I → v' j = 0 := by
      intro j hj
      dsimp [v']
      rw [Finset.sum_eq_single j]
      · simp only [hj, kerVec, ↓reduceIte]
        change v j - v j / (Δ : ℚ) * (Δ : ℚ) = 0
        rw [div_mul_cancel₀ _ hΔQ, sub_self]
      · intro k _ hkj
        by_cases hk : k ∈ I
        · simp [hk]
        · simp [hk, kerVec, hkj.symm, hj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hMv' : ∀ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' j =
        ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := by
      intro i
      dsimp [v']
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      suffices ∑ j : Fin p.1, (quadMat p i j : ℚ) *
          (∑ k : Fin p.1, if k ∈ I then 0 else (v k / (Δ : ℚ)) * (kerVec (quadMat p) I k j : ℚ)) = 0 by
        linarith
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro k _
      by_cases hk : k ∈ I
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have h1 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * (v k / (Δ : ℚ) * (kerVec (quadMat p) I k j : ℚ)) =
            (v k / (Δ : ℚ)) * ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) I k j : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        have hk0 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * (kerVec (quadMat p) I k j : ℚ) = 0 := by
          exact_mod_cast hker k i
        rw [hk0, mul_zero]
    have hQeq : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v i * v j =
        ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' i * v' j := by
      calc ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v i * v j
          = ∑ i : Fin p.1, v i * ∑ j : Fin p.1, (quadMat p i j : ℚ) * v j := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin p.1, v i * ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' j := by
            refine Finset.sum_congr rfl fun i _ => by rw [hMv' i]
        _ = ∑ j : Fin p.1, v' j * ∑ i : Fin p.1, (quadMat p j i : ℚ) * v i := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [quadMat_symm p i j]; ring
        _ = ∑ j : Fin p.1, v' j * ∑ i : Fin p.1, (quadMat p j i : ℚ) * v' i := by
            refine Finset.sum_congr rfl fun j _ => by rw [hMv' j]
        _ = ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * v' i * v' j := by
            simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨fun a => v' (e.symm a).1, ?_⟩
    rw [hQeq]
    have hsub1 : ∀ f : Fin p.1 → ℚ, (∀ j, j ∉ I → f j = 0) →
        ∑ j : Fin p.1, f j = ∑ a : Fin I.card, f (e.symm a).1 := by
      intro f hf
      have h1 : ∑ j : Fin p.1, f j = ∑ j ∈ I, f j := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; exact hf j hj
      rw [h1, ← Finset.sum_coe_sort I]
      exact (Equiv.sum_comp e.symm (fun j : I => f j.1)).symm
    rw [hsub1 _ (fun i hi => by simp [hv'_out i hi])]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact hsub1 _ (fun j hj => by simp [hv'_out j hj])
  have haug_eval : ∀ y : Fin (I.card + 1) → ℚ,
      ∑ a, ∑ b, (augMinorMat p I N a b : ℚ) * y a * y b =
      (∑ a : Fin I.card, ∑ b : Fin I.card,
        (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * y a.castSucc * y b.castSucc) -
      (N : ℚ) * (y (Fin.last I.card)) ^ 2 := by
    intro y
    rw [Fin.sum_univ_castSucc]
    have htop : ∑ b : Fin (I.card + 1), (augMinorMat p I N (Fin.last I.card) b : ℚ) * y (Fin.last I.card) * y b =
        -(N : ℚ) * (y (Fin.last I.card)) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have h0 : ∑ b : Fin I.card, (augMinorMat p I N (Fin.last I.card) b.castSucc : ℚ) * y (Fin.last I.card) * y b.castSucc = 0 := by
        apply Finset.sum_eq_zero; intro b _
        simp [augMinorMat, b.isLt]
      rw [h0, zero_add]
      simp [augMinorMat]; ring
    rw [htop]
    have hbody : ∑ a : Fin I.card, ∑ b : Fin (I.card + 1),
        (augMinorMat p I N a.castSucc b : ℚ) * y a.castSucc * y b =
        ∑ a : Fin I.card, ∑ b : Fin I.card,
          (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * y a.castSucc * y b.castSucc := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hlast : (augMinorMat p I N a.castSucc (Fin.last I.card) : ℚ) * y a.castSucc * y (Fin.last I.card) = 0 := by
        simp [augMinorMat, a.isLt]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [augMinorMat, a.isLt, b.isLt, e]
    rw [hbody]; ring
  constructor
  · rintro ⟨x, hxq⟩
    have hcs := two_mul_quadEval_complete_square p I hker hin x
    change 2 * (Δ : ℚ) ^ 2 * quadEval p 1 x =
      (∑ i : Fin p.1, ∑ j : Fin p.1,
        (quadMat p i j : ℚ) * ((Δ : ℚ) * x i - (u₀ i : ℚ)) * ((Δ : ℚ) * x j - (u₀ j : ℚ))) -
      (N : ℚ) at hcs
    rw [hxq, mul_zero] at hcs
    obtain ⟨z, hz⟩ := hproj (fun i => (Δ : ℚ) * x i - (u₀ i : ℚ))
    let y : Fin (I.card + 1) → ℚ := fun a => if h : a.1 < I.card then z ⟨a.1, h⟩ else 1
    refine ⟨y, ?_, ?_⟩
    · intro hy0
      have h1 : y (Fin.last I.card) = 0 := congrFun hy0 (Fin.last I.card)
      simp [y] at h1
    · rw [haug_eval]
      have hlast : y (Fin.last I.card) = 1 := by simp [y]
      have hcast : ∀ a : Fin I.card, y a.castSucc = z a := fun a => by simp [y, a.isLt]
      simp_rw [hcast, hlast]
      linarith
  · rintro ⟨y, hy_ne, hy_q⟩
    rw [haug_eval] at hy_q
    by_cases ht : y (Fin.last I.card) = 0
    · -- Isotropic vector on nondegenerate M_I!
      let z : Fin I.card → ℚ := fun a => y a.castSucc
      have hz_ne : z ≠ 0 := by
        intro hz0; apply hy_ne; funext a
        by_cases ha : a.1 < I.card
        · exact congrFun hz0 ⟨a.1, ha⟩
        · have : a = Fin.last I.card := Fin.ext (by simp [Fin.last]; omega)
          rw [this, ht]; rfl
      have hz_q : ∑ a : Fin I.card, ∑ b : Fin I.card,
          (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * z a * z b = 0 := by
        simpa [z, ht] using hy_q
      -- Since M_I has det ≠ 0, M_I * z ≠ 0, so some coordinate a₀ has (M_I * z)_{a₀} ≠ 0
      have hMz_ne : ∃ a₀ : Fin I.card,
          ∑ b : Fin I.card, (quadMat p (e.symm a₀).1 (e.symm b).1 : ℚ) * z b ≠ 0 := by
        by_contra hall
        push Not at hall
        let zI : I → ℚ := fun i => z (e i)
        have hker_zI : (Matrix.of (fun i j : I => (quadMat p i.1 j.1 : ℚ))).mulVec zI = 0 := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, zI]
          rw [← Equiv.sum_comp e.symm]
          simpa using hall (e i)
        have hdetQ : (Matrix.of (fun i j : I => (quadMat p i.1 j.1 : ℚ))).det ≠ 0 := by
          have hcast : (Matrix.of (fun i j : I => (quadMat p i.1 j.1 : ℚ))).det = (minorDet (quadMat p) I : ℚ) := by
            exact minorDet_cast (quadMat p) I
          rw [hcast]; exact hΔQ
        have hzI0 : zI = 0 := by
          by_contra hne
          exact hdetQ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨zI, hne, hker_zI⟩)
        apply hz_ne; funext a
        have := congrFun hzI0 (e.symm a)
        simpa [zI] using this
      obtain ⟨a₀, ha₀⟩ := hMz_ne
      let B0 : ℚ := ∑ b : Fin I.card, (quadMat p (e.symm a₀).1 (e.symm b).1 : ℚ) * z b
      let s : ℚ := ((N : ℚ) - (quadMat p (e.symm a₀).1 (e.symm a₀).1 : ℚ)) / (2 * B0)
      let w : Fin I.card → ℚ := fun a => s * z a + if a = a₀ then 1 else 0
      have hw_q : ∑ a : Fin I.card, ∑ b : Fin I.card,
          (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * w a * w b = (N : ℚ) := by
        have hsp : ∀ a b : Fin I.card,
            (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * w a * w b =
            s ^ 2 * ((quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * z a * z b) +
            s * (if a = a₀ then (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * z b else 0) +
            s * (if b = a₀ then (quadMat p (e.symm b).1 (e.symm a).1 : ℚ) * z a else 0) +
            (if a = a₀ ∧ b = a₀ then (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) else 0) := by
          intro a b
          by_cases ha : a = a₀ <;> by_cases hb : b = a₀
          · subst ha hb; simp [w]; ring
          · subst ha; simp [w, hb]; ring
          · subst hb; simp [w, ha]; rw [quadMat_symm p (e.symm a).1 (e.symm b).1]; ring
          · simp [w, ha, hb]; ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hz_q, mul_zero, zero_add]
        have ht1 : ∑ a : Fin I.card, ∑ b : Fin I.card,
            (if a = a₀ then (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * z b else 0) = B0 := by
          rw [Finset.sum_eq_single a₀]
          · simp [B0]
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ a₀) h
        have ht2 : ∑ a : Fin I.card, ∑ b : Fin I.card,
            (if b = a₀ then (quadMat p (e.symm b).1 (e.symm a).1 : ℚ) * z a else 0) = B0 := by
          rw [Finset.sum_comm, Finset.sum_eq_single a₀]
          · simp [B0]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ a₀) h
        have ht3 : ∑ a : Fin I.card, ∑ b : Fin I.card,
            (if a = a₀ ∧ b = a₀ then (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) else 0) =
            (quadMat p (e.symm a₀).1 (e.symm a₀).1 : ℚ) := by
          rw [Finset.sum_eq_single a₀]
          · simp
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ a₀) h
        rw [ht1, ht2, ht3]
        dsimp [s]
        have hB0 : B0 ≠ 0 := ha₀
        field_simp [hB0]; ring
      let x : Fin p.1 → ℚ := fun i =>
        ((if hi : i ∈ I then w (e ⟨i, hi⟩) else 0) + (u₀ i : ℚ)) / (Δ : ℚ)
      refine ⟨x, ?_⟩
      have hcs := two_mul_quadEval_complete_square p I hker hin x
      change 2 * (Δ : ℚ) ^ 2 * quadEval p 1 x =
        (∑ i : Fin p.1, ∑ j : Fin p.1,
          (quadMat p i j : ℚ) * ((Δ : ℚ) * x i - (u₀ i : ℚ)) * ((Δ : ℚ) * x j - (u₀ j : ℚ))) -
        (N : ℚ) at hcs
      have hdx : ∀ i : Fin p.1, (Δ : ℚ) * x i - (u₀ i : ℚ) =
          if hi : i ∈ I then w (e ⟨i, hi⟩) else 0 := fun i => by
        dsimp [x]; field_simp [hΔQ]; ring
      simp_rw [hdx] at hcs
      have hsum_I : ∑ i : Fin p.1, ∑ j : Fin p.1,
          (quadMat p i j : ℚ) * (if hi : i ∈ I then w (e ⟨i, hi⟩) else 0) *
            (if hj : j ∈ I then w (e ⟨j, hj⟩) else 0) =
          ∑ a : Fin I.card, ∑ b : Fin I.card,
            (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * w a * w b := by
        have hsub : ∀ f : Fin p.1 → ℚ, (∀ j, j ∉ I → f j = 0) →
            ∑ j : Fin p.1, f j = ∑ a : Fin I.card, f (e.symm a).1 := by
          intro f hf
          rw [show ∑ j : Fin p.1, f j = ∑ j ∈ I, f j from
            (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hf j hj)).symm,
            ← Finset.sum_coe_sort I]
          exact (Equiv.sum_comp e.symm (fun j : I => f j.1)).symm
        rw [hsub _ (fun i hi => by simp [hi])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsub _ (fun j hj => by simp [hj])]
        refine Finset.sum_congr rfl fun b _ => by simp [(e.symm a).2, (e.symm b).2]
      rw [hsum_I, hw_q, sub_self] at hcs
      have h2Δ : 2 * (Δ : ℚ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔQ)
      exact (mul_eq_zero.mp hcs).resolve_left h2Δ
    · -- t ≠ 0: divide by t
      let w : Fin I.card → ℚ := fun a => y a.castSucc / y (Fin.last I.card)
      have hw_q : ∑ a : Fin I.card, ∑ b : Fin I.card,
          (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * w a * w b = (N : ℚ) := by
        have h1 : (∑ a : Fin I.card, ∑ b : Fin I.card,
            (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * y a.castSucc * y b.castSucc) =
            (N : ℚ) * (y (Fin.last I.card)) ^ 2 := by linarith
        have h2 : ∑ a : Fin I.card, ∑ b : Fin I.card,
            (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * w a * w b =
            (∑ a : Fin I.card, ∑ b : Fin I.card,
              (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * y a.castSucc * y b.castSucc) /
              (y (Fin.last I.card)) ^ 2 := by
          simp only [w, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [h2, h1, mul_div_cancel_right₀ _ (pow_ne_zero 2 ht)]
      let x : Fin p.1 → ℚ := fun i =>
        ((if hi : i ∈ I then w (e ⟨i, hi⟩) else 0) + (u₀ i : ℚ)) / (Δ : ℚ)
      refine ⟨x, ?_⟩
      have hcs := two_mul_quadEval_complete_square p I hker hin x
      change 2 * (Δ : ℚ) ^ 2 * quadEval p 1 x =
        (∑ i : Fin p.1, ∑ j : Fin p.1,
          (quadMat p i j : ℚ) * ((Δ : ℚ) * x i - (u₀ i : ℚ)) * ((Δ : ℚ) * x j - (u₀ j : ℚ))) -
        (N : ℚ) at hcs
      have hdx : ∀ i : Fin p.1, (Δ : ℚ) * x i - (u₀ i : ℚ) =
          if hi : i ∈ I then w (e ⟨i, hi⟩) else 0 := fun i => by
        dsimp [x]; field_simp [hΔQ]; ring
      simp_rw [hdx] at hcs
      have hsum_I : ∑ i : Fin p.1, ∑ j : Fin p.1,
          (quadMat p i j : ℚ) * (if hi : i ∈ I then w (e ⟨i, hi⟩) else 0) *
            (if hj : j ∈ I then w (e ⟨j, hj⟩) else 0) =
          ∑ a : Fin I.card, ∑ b : Fin I.card,
            (quadMat p (e.symm a).1 (e.symm b).1 : ℚ) * w a * w b := by
        have hsub : ∀ f : Fin p.1 → ℚ, (∀ j, j ∉ I → f j = 0) →
            ∑ j : Fin p.1, f j = ∑ a : Fin I.card, f (e.symm a).1 := by
          intro f hf
          rw [show ∑ j : Fin p.1, f j = ∑ j ∈ I, f j from
            (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hf j hj)).symm,
            ← Finset.sum_coe_sort I]
          exact (Equiv.sum_comp e.symm (fun j : I => f j.1)).symm
        rw [hsub _ (fun i hi => by simp [hi])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hsub _ (fun j hj => by simp [hj])]
        refine Finset.sum_congr rfl fun b _ => by simp [(e.symm a).2, (e.symm b).2]
      rw [hsum_I, hw_q, sub_self] at hcs
      have h2Δ : 2 * (Δ : ℚ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔQ)
      exact (mul_eq_zero.mp hcs).resolve_left h2Δ

end ElementaryCases

end PrimeQuadraticDecision
