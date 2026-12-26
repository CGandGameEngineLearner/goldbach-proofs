import Conjectures.Erdos.P388.Part057
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.ElimCas
section FileElimCas
section
namespace Consecutive.Elim

open Matrix Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

theorem consecutive_kernel (σ : R ≃+* R) {n : ℕ} (v : ℕ → Fin n → R)
    (hv : ∀ i j, σ (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → R, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax

  let ann (x : Fin n → R) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → R) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz : y i = 0
      · rw [hz, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
    · simp
  have move (i : ℕ) (x : Fin n → R) :
      σ (v i ⬝ᵥ (σ.symm ∘ x)) = v (i + 1) ⬝ᵥ x := by
    simp [dotProduct, hv]
  have stable (x : Fin n → R) (h : ann x) : ann (σ.symm ∘ x) := by
    apply dep
    intro i hi
    apply σ.injective
    rw [move, h (i+1) hi, map_zero]
  have all (i : ℕ) (x : Fin n → R) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih => rw [← move, ih _ (stable x h), map_zero]
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩

noncomputable def casoratian {n : ℕ} (v : Fin n → R[X]) : Matrix (Fin n) (Fin n) R[X] :=
  Matrix.of fun i j => taylor (i.val : R) (v j)

theorem casoratian_ne_zero {n D : ℕ} (v : Fin n → R[X]) (hli : LinearIndependent R v)
    (hdeg : ∀ j, (v j).natDegree ≤ D)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : R))) :
    (casoratian v).det ≠ 0 := by
  classical
  intro hz
  let w (i : ℕ) (j : Fin n) := taylor (i : R) (v j)
  have move (i : ℕ) (j : Fin n) : (taylorEquiv (1:R)).toRingEquiv (w i j) = w (i+1) j := by
    change taylor 1 (taylor (i : R) (v j)) = taylor ((↑(i+1 : ℕ)) : R) (v j)
    rw [taylor_taylor, Nat.cast_add, Nat.cast_one, add_comm]
  obtain ⟨x, hx, hall⟩ := consecutive_kernel _ w move hz
  have kill (a : ℕ) (j : Fin n) : (x j).coeff a = 0 := by
    induction a using Nat.strong_induction_on generalizing j with
    | ind a ih =>
      let c (j : Fin n) := (x j).coeff a
      have low (i : ℕ) (j : Fin n) :
          (w i j * x j).coeff a = c j * (v j).eval (i:R) := by
        rw [coeff_mul, Finset.sum_eq_single (0, a)]
        · simp [w, taylor_coeff_zero, c, mul_comm]
        · rintro ⟨u, b⟩ hb hne
          simp only [Finset.mem_antidiagonal] at hb
          rw [ih b (by simp only [ne_eq, Prod.mk.injEq] at hne; omega), mul_zero]
        · simp
      apply Fintype.linearIndependent_iff.mp hli c _ j
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hchar
      · intro i
        rw [eval_finsetSum]
        have h := congrArg (fun P : R[X] => P.coeff a) (hall i.val)
        simpa only [dotProduct, finsetSum_coeff, low, coeff_zero, eval_smul, smul_eq_mul] using h
      · rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _
          (fun j _ => (natDegree_smul_le _ _).trans (hdeg j)))
  apply hx
  funext j
  ext a
  exact (kill a j).trans (coeff_zero a).symm

end Consecutive.Elim
end
end FileElimCas

-- Runs.ElimBounds
section FileElimBounds
section
namespace Consecutive.Elim
open Matrix Polynomial

variable {R : Type*} [CommRing R]

lemma det_degree {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (M : Matrix ι ι R[X]) (hM : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ => hM (g i) i)

lemma adjugate_degree {r D : ℕ} (M : Matrix (Fin (r+1)) (Fin (r+1)) R[X])
    (hM : ∀ i j, (M i j).natDegree ≤ D) (i j) :
    (M.adjugate i j).natDegree ≤ r * D := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  apply (natDegree_mul_le).trans
  have b := det_degree (M.submatrix j.succAbove i.succAbove) (fun u v => hM _ _)
  simp only [Fintype.card_fin] at b
  exact (Nat.add_le_add natDegree_pow_le b).trans (by simp)

variable {F : Type*} [Field F] {r m D : ℕ}

theorem extract_coeff (v : Fin (r+1) → F[X]) (i : Fin (r+1))
    (c : Fin (r+1) → F) :
    (∑ j : Fin (r+1), (casoratian v).adjugate i j *
      taylor (j.val : F) (∑ k, c k • v k)) = c i • (casoratian v).det := by
  let M := casoratian v
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  have e (k : Fin (r+1)) :
      (∑ j : Fin (r+1), M.adjugate i j * taylor (j.val : F) (v k)) =
        if i = k then M.det else 0 := by
    change (∑ j, M.adjugate i j * M j k) = _
    rw [← Matrix.mul_apply, adjugate_mul]
    simp [Matrix.one_apply]
  change (∑ k, ∑ j : Fin (r+1), c k • (M.adjugate i j * taylor (j.val : F) (v k))) = _
  simp only [← Finset.smul_sum, e, smul_ite, smul_zero, Fintype.sum_ite_eq]
  rfl

noncomputable def pad (h : r ≤ m) (u : Fin r → F[X]) (j : Fin m) : F[X] :=
  ∑ i : Fin r, if Fin.castLE h i = j then u i else 0

lemma pad_degree (h : r ≤ m) (u : Fin r → F[X]) (hu : ∀ i, (u i).natDegree ≤ D)
    (j : Fin m) : (pad h u j).natDegree ≤ D := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  split
  · exact hu i
  · simp

lemma pad_apply (h : r ≤ m) (u : Fin r → F[X]) (b : F[X]) :
    (∑ j : Fin m, pad h u j * taylor (j.val : F) b) =
      ∑ i : Fin r, u i * taylor (i.val : F) b := by
  simp only [pad, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

end Consecutive.Elim
end
end FileElimBounds

-- Runs.ElimExtract
section FileElimExtract
section
namespace Consecutive.Elim
open Matrix Polynomial

variable {F : Type*} [Field F] {m D : ℕ}

theorem basis_columns (v : Fin (m+1) → F[X]) (hv : ∃ i, v i ≠ 0) :
    ∃ r ≤ m, ∃ a : Fin (r+1) → Fin (m+1), LinearIndependent F (v ∘ a) ∧
      ∀ i, ∃ c : Fin (r+1) → F, (∑ j, c j • v (a j)) = v i := by
  classical
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' F v
  let := Fintype.ofInjective a ha
  have hbound := Fintype.card_le_of_injective a ha
  rw [Fintype.card_fin] at hbound
  have pos : 0 < Fintype.card κ := by
    obtain ⟨i, hi⟩ := hv
    have hmem : v i ∈ Submodule.span F (Set.range (v ∘ a)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    by_contra! h
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
    exact hi (by rw [← hc]; simp)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let e := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨r, by omega, a ∘ e, hlin.comp e e.injective, fun i => ?_⟩
  apply (Submodule.mem_span_range_iff_exists_fun F (v := (v ∘ a) ∘ e)).mp
  rw [e.surjective.range_comp, hspan]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem vector_extraction (v : Fin (m+1) → F[X]) (hv : ∃ i, v i ≠ 0)
    (hdeg : ∀ j, (v j).natDegree ≤ D)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F))) :
    ∃ P : F[X], ∃ c : Fin (m+1) → F, ∃ Q : Fin (m+1) → F[X],
      P ≠ 0 ∧ (∃ i, c i ≠ 0) ∧ P.natDegree ≤ (m+1)*D ∧
      (∀ i, (Q i).natDegree ≤ m*D) ∧
      ∀ i, (∑ j, Q j * taylor (j.val : F) (v i)) = c i • P := by
  classical
  obtain ⟨r, hr, a, hlin, hb⟩ := basis_columns v hv
  choose c hc using hb
  let w := v ∘ a
  let M := casoratian w
  have hM : M.det ≠ 0 := casoratian_ne_zero w hlin (fun i => hdeg _) hchar
  have hMd (i j) : (M i j).natDegree ≤ D := by
    change (taylor (i.val : F) (w j)).natDegree ≤ D
    rw [natDegree_taylor]
    exact hdeg _
  let Q := pad (Nat.succ_le_succ hr) (M.adjugate 0)
  have extract (i) : (∑ j, Q j * taylor (j.val : F) (v i)) = c i 0 • M.det := by
    rw [← hc i]
    unfold Q
    rw [pad_apply]
    exact extract_coeff w 0 (c i)
  refine ⟨M.det, fun i => c i 0, Q, hM, ⟨a 0, ?_⟩, ?_, ?_, extract⟩
  · intro he
    change c (a 0) 0 = 0 at he
    have e := extract (a 0)
    rw [he, zero_smul] at e
    unfold Q at e
    rw [pad_apply] at e
    apply hM
    change (∑ j, M.adjugate 0 j * M j 0) = 0 at e
    rw [← Matrix.mul_apply, adjugate_mul] at e
    simpa using e
  · apply (det_degree M hMd).trans
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hr)
  · exact pad_degree _ _ (fun i => (adjugate_degree M hMd 0 i).trans (Nat.mul_le_mul_right _ hr))

end Consecutive.Elim
end
end FileElimExtract

-- Runs.ElimFixed
section FileElimFixed
section
namespace Consecutive.Elim
open Polynomial

variable {F : Type*} [Field F] {m D : ℕ}

noncomputable def shiftX (u : F) (B : Polynomial F[X]) : Polynomial F[X] :=
  B.map (taylorAlgHom u).toRingHom

@[simp] lemma coeff_shiftX (u : F) (B : Polynomial F[X]) (n : ℕ) :
    (shiftX u B).coeff n = taylor u (B.coeff n) := by
  rw [shiftX, coeff_map]
  rfl

theorem fixed_raw (B : Polynomial F[X]) (hB : B ≠ 0)
    (hX : ∀ j, (B.coeff j).natDegree ≤ D) (hY : B.natDegree ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F))) :
    ∃ PX PY : F[X], ∃ Q : Fin (m+1) → F[X],
      PX ≠ 0 ∧ PY ≠ 0 ∧ PX.natDegree ≤ (m+1)*D ∧ PY.natDegree ≤ m ∧
      (∀ i, (Q i).natDegree ≤ m*D) ∧
      C PX * PY.map C = ∑ j, C (Q j) * shiftX (j.val : F) B := by
  classical
  let v (i : Fin (m+1)) := B.coeff i.val
  have hv : ∃ i, v i ≠ 0 := ⟨⟨B.natDegree, by omega⟩, leadingCoeff_ne_zero.mpr hB⟩
  obtain ⟨PX, c, Q, hPX, ⟨i, hi⟩, hdx, hq, ht⟩ :=
    vector_extraction v hv (fun j => hX _) hchar
  refine ⟨PX, ofFn _ c, Q, hPX, ?_, hdx,
    Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) c), hq, ?_⟩
  · intro hz
    apply hi
    simpa [ofFn_coeff_eq_val_of_lt c i.isLt] using
      congrArg (fun a : F[X] => a.coeff i.val) hz
  · apply Polynomial.ext
    intro j
    rw [coeff_C_mul, coeff_map, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_shiftX]
    by_cases hj : j < m+1
    · rw [ofFn_coeff_eq_val_of_lt c hj, mul_comm, C_mul']
      exact (ht ⟨j, hj⟩).symm
    · rw [ofFn_coeff_eq_zero_of_ge c (by omega), coeff_eq_zero_of_natDegree_lt
        (p := B) (by omega : B.natDegree < j)]
      simp

theorem fixed (B : Polynomial F[X]) (hB : B ≠ 0)
    (hX : ∀ j, (B.coeff j).natDegree ≤ D) (hY : B.natDegree ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F))) :
    ∃ PX PY : F[X], ∃ Q : Fin (m+1) → F[X],
      PX.Monic ∧ PY.Monic ∧ PX.natDegree ≤ (m+1)*D ∧ PY.natDegree ≤ m ∧
      (∀ i, (Q i).natDegree ≤ m*D) ∧
      C PX * PY.map C = ∑ j, C (Q j) * shiftX (j.val : F) B := by
  obtain ⟨PX, PY, Q, hPX, hPY, hdx, hdy, hq, heq⟩ := fixed_raw B hB hX hY hchar
  let a := PX.leadingCoeff⁻¹
  let b := PY.leadingCoeff⁻¹
  refine ⟨PX * C a, PY * C b, fun i => Q i * C (a*b),
    monic_mul_leadingCoeff_inv hPX, monic_mul_leadingCoeff_inv hPY, ?_, ?_, ?_, ?_⟩
  · exact natDegree_mul_le.trans (by simpa using hdx)
  · exact natDegree_mul_le.trans (by simpa using hdy)
  · intro i
    exact natDegree_mul_le.trans (by simpa only [natDegree_C, add_zero] using hq i)
  · rw [map_mul, Polynomial.map_mul, map_C]
    calc
      _ = C (C (a*b)) * (C PX * PY.map C) := by rw [map_mul, map_mul]; ring
      _ = _ := by
        rw [heq, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_mul]
        ring

end Consecutive.Elim
end
end FileElimFixed

-- Runs.ElimMv
section FileElimMv
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

noncomputable def tower : MvPolynomial Bool F →ₐ[F] Polynomial F[X] :=
  aeval fun i => if i then Polynomial.X else Polynomial.C Polynomial.X

noncomputable def idx (i j : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false i + Finsupp.single true j

@[simp] lemma idx_false (i j) : idx i j false = i := by simp [idx]
@[simp] lemma idx_true (i j) : idx i j true = j := by simp [idx]

lemma idx_eq_iff (i j : ℕ) (d : Bool →₀ ℕ) : idx i j = d ↔ i = d false ∧ j = d true := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl⟩
    ext b
    cases b <;> simp

@[simp] lemma tower_X : tower (X false : MvPolynomial Bool F) =
    Polynomial.C Polynomial.X := by simp [tower]
@[simp] lemma tower_Y : tower (X true : MvPolynomial Bool F) =
    Polynomial.X := by simp [tower]
@[simp] lemma tower_C (a : F) : tower (C a : MvPolynomial Bool F) =
    Polynomial.C (Polynomial.C a) := by simp [tower, Polynomial.algebraMap_apply]

lemma tower_monomial (d : Bool →₀ ℕ) (c : F) :
    tower (monomial d c) =
    Polynomial.C (Polynomial.C c * Polynomial.X ^ d false) * Polynomial.X ^ d true := by
  rw [tower, aeval_monomial, Finsupp.prod_fintype]
  · simp [Polynomial.algebraMap_apply]
    ring
  · simp

lemma tower_coeff (B : MvPolynomial Bool F) (i j : ℕ) :
    ((tower B).coeff j).coeff i = B.coeff (idx i j) := by
  induction B using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial d c =>
    rw [tower_monomial, Polynomial.coeff_C_mul_X_pow, coeff_monomial]
    simp only [eq_comm (a := d) (b := idx i j), idx_eq_iff]
    by_cases h : j = d true <;> simp [h]

lemma tower_injective : Function.Injective (tower (F := F)) := by
  intro p q h
  apply MvPolynomial.ext
  intro d
  have e := congrArg (fun Q : Polynomial F[X] => (Q.coeff (d true)).coeff (d false)) h
  simpa only [tower_coeff, (idx_eq_iff _ _ _).mpr (And.intro rfl rfl)] using e

lemma tower_Y_le (B : MvPolynomial Bool F) {m : ℕ} :
    (tower B).natDegree ≤ m ↔ degreeOf true B ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero, degreeOf_le_iff]
  constructor
  · intro h d hd
    by_contra! hn
    apply mem_support_iff.mp hd
    have e : idx (d false) (d true) = d := (idx_eq_iff _ _ _).mpr ⟨rfl, rfl⟩
    rw [← e, ← tower_coeff, h _ hn, Polynomial.coeff_zero]
  · intro h j hj
    apply Polynomial.ext
    intro i
    rw [tower_coeff, Polynomial.coeff_zero]
    by_contra hn
    have := h _ (mem_support_iff.mpr hn)
    exact hj.not_ge (by simpa using this)

lemma tower_X_le (B : MvPolynomial Bool F) {D : ℕ} :
    (∀ j, ((tower B).coeff j).natDegree ≤ D) ↔ degreeOf false B ≤ D := by
  simp only [Polynomial.natDegree_le_iff_coeff_eq_zero, degreeOf_le_iff, tower_coeff]
  constructor
  · intro h d hd
    by_contra! hn
    apply mem_support_iff.mp hd
    have e : idx (d false) (d true) = d := (idx_eq_iff _ _ _).mpr ⟨rfl, rfl⟩
    rw [← e, h _ _ hn]
  · intro h j i hi
    by_contra hn
    have := h _ (mem_support_iff.mpr hn)
    exact hi.not_ge (by simpa using this)

lemma tower_Y_degree (B : MvPolynomial Bool F) :
    (tower B).natDegree = degreeOf true B :=
  le_antisymm ((tower_Y_le B).mpr le_rfl) ((tower_Y_le B).mp le_rfl)

end Consecutive.Elim
end
end FileElimMv

-- Runs.ElimMove
section FileElimMove
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

noncomputable def move (u v : F) : MvPolynomial Bool F →ₐ[F] MvPolynomial Bool F :=
  aeval fun b => X b + C (if b then v else u)

@[simp] lemma move_X (u v : F) (b : Bool) :
    move u v (X b) = X b + C (if b then v else u) := by simp [move]

@[simp] lemma move_C (u v c : F) : move u v (C c) = C c := by
  simp [move, algebraMap_eq]

@[simp] lemma move_zero (B : MvPolynomial Bool F) : move 0 0 B = B := by
  suffices move (0 : F) 0 = AlgHom.id F (MvPolynomial Bool F) by rw [this]; rfl
  apply algHom_ext
  intro i
  simp

lemma move_move (u v w z : F) (B : MvPolynomial Bool F) :
    move u v (move w z B) = move (u+w) (v+z) B := by
  suffices (move u v).comp (move w z) = move (u+w) (v+z) by
    exact DFunLike.congr_fun this B
  apply algHom_ext
  intro i
  cases i <;> simp [add_assoc]

@[simp] lemma move_move_neg (u v : F) (B : MvPolynomial Bool F) :
    move (-u) (-v) (move u v B) = B := by rw [move_move]; simp

lemma move_injective (u v : F) : Function.Injective (move u v) :=
  Function.LeftInverse.injective (move_move_neg u v)

@[simp] lemma move_eq_zero (u v : F) (B : MvPolynomial Bool F) :
    move u v B = 0 ↔ B = 0 := by
  rw [← map_zero (move u v)]
  exact (move_injective u v).eq_iff

lemma move_degree_le (u v : F) (i : Bool) (B : MvPolynomial Bool F) :
    degreeOf i (move u v B) ≤ degreeOf i B := by
  conv_lhs => rw [B.as_sum, map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [move, aeval_monomial, Finsupp.prod_fintype, Fintype.prod_bool, algebraMap_eq]
  · apply (degreeOf_C_mul_le _ _ _).trans
    apply (degreeOf_mul_le _ _ _).trans
    apply (Nat.add_le_add (degreeOf_pow_le _ _ _) (degreeOf_pow_le _ _ _)).trans
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (degreeOf_add_le _ _ _))
      (Nat.mul_le_mul_left _ (degreeOf_add_le _ _ _))).trans
    have b := le_degreeOf_of_mem_support i hd
    cases i <;> simpa [degreeOf_X_of_ne] using b
  · simp

@[simp] lemma move_degree (u v : F) (i : Bool) (B : MvPolynomial Bool F) :
    degreeOf i (move u v B) = degreeOf i B := by
  refine le_antisymm (move_degree_le u v i B) ?_
  simpa using move_degree_le (-u) (-v) i (move u v B)

lemma tower_move (u v : F) (B : MvPolynomial Bool F) :
    tower (move u v B) =
      Polynomial.taylor (Polynomial.C v) (shiftX u (tower B)) := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [shiftX]
  | add p q hp hq => simp only [map_add, hp, hq, shiftX, Polynomial.map_add]
  | mul_X p b hp =>
    rw [map_mul, map_mul, hp, map_mul, shiftX, shiftX, Polynomial.map_mul,
      Polynomial.taylor_mul]
    cases b <;> simp [Polynomial.taylor_X]

@[simp] lemma tower_move_X (u : F) (B : MvPolynomial Bool F) :
    tower (move u 0 B) = shiftX u (tower B) := by simp [tower_move]

@[simp] lemma shiftX_zero (B : Polynomial F[X]) : shiftX 0 B = B := by
  apply Polynomial.ext
  intro i
  simp

@[simp] lemma tower_move_Y (v : F) (B : MvPolynomial Bool F) :
    tower (move 0 v B) = Polynomial.taylor (Polynomial.C v) (tower B) := by
  simp [tower_move]

end Consecutive.Elim
end
end FileElimMove

-- Runs.ElimBool
section FileElimBool
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

noncomputable def atX : F[X] →ₐ[F] MvPolynomial Bool F := Polynomial.aeval (X false)

noncomputable def atY : F[X] →ₐ[F] MvPolynomial Bool F := Polynomial.aeval (X true)

@[simp] lemma tower_atX (P : F[X]) : tower (atX P) = Polynomial.C P := by
  induction P using Polynomial.induction_on with
  | C a => simp [atX, algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [atX, algebraMap_eq]

@[simp] lemma tower_atY (P : F[X]) : tower (atY P) = P.map Polynomial.C := by
  induction P using Polynomial.induction_on with
  | C a => simp [atY, algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp [atY, algebraMap_eq]

theorem fixed_mv {m D : ℕ} (B : MvPolynomial Bool F) (hB : B ≠ 0)
    (hX : B.degreeOf false ≤ D) (hY : B.degreeOf true ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F))) :
    ∃ PX PY : F[X], ∃ Q : Fin (m+1) → F[X],
      PX.Monic ∧ PY.Monic ∧ PX.natDegree ≤ (m+1)*D ∧ PY.natDegree ≤ m ∧
      (∀ i, (Q i).natDegree ≤ m*D) ∧
      atX PX * atY PY = ∑ j, atX (Q j) * move (j.val : F) 0 B := by
  have hne : tower B ≠ 0 := by
    intro hz
    exact hB (tower_injective (hz.trans (map_zero tower).symm))
  obtain ⟨PX,PY,Q,a,b,c,d,e,f⟩ :=
    fixed (tower B) hne ((tower_X_le B).mpr hX) ((tower_Y_le B).mpr hY) hchar
  refine ⟨PX,PY,Q,a,b,c,d,e,?_⟩
  apply tower_injective
  simpa only [map_mul, tower_atX, tower_atY, map_sum, tower_move_X] using f

end Consecutive.Elim
end
end FileElimBool

-- Runs.ElimRect
section FileElimRect
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

def box (a b : ℕ) : Set (Bool →₀ ℕ) := {d | d false ≤ a ∧ d true ≤ b}

noncomputable def rect (F : Type*) [Field F] (a b : ℕ) : Submodule F (MvPolynomial Bool F) :=
  restrictSupport F (box a b)

@[simp] lemma mem_rect {a b : ℕ} {P : MvPolynomial Bool F} :
    P ∈ rect F a b ↔ degreeOf false P ≤ a ∧ degreeOf true P ≤ b := by
  simp only [rect, mem_restrictSupport_iff, box, Set.subset_def,
    Finset.mem_coe, Set.mem_ofPred_eq, degreeOf_le_iff]
  aesop

noncomputable def boxEquiv (a b : ℕ) : box a b ≃ Fin (a+1) × Fin (b+1) where
  toFun d := (⟨d.val false, Nat.lt_succ_of_le d.property.1⟩,
    ⟨d.val true, Nat.lt_succ_of_le d.property.2⟩)
  invFun i := ⟨idx i.1.val i.2.val, by simp [box]; omega⟩
  left_inv d := Subtype.ext ((idx_eq_iff _ _ _).mpr ⟨rfl,rfl⟩)
  right_inv i := by ext <;> simp

noncomputable def basisRect (F : Type*) [Field F] (a b : ℕ) :
    Module.Basis (Fin (a+1) × Fin (b+1)) F (rect F a b) :=
  (basisRestrictSupport F (box a b)).reindex (boxEquiv a b)

instance rectFinite (a b : ℕ) : Module.Finite F (rect F a b) :=
  Module.Finite.of_basis (basisRect F a b)

@[simp] lemma finrank_rect (a b : ℕ) :
    Module.finrank F (rect F a b) = (a+1)*(b+1) := by
  rw [Module.finrank_eq_card_basis (basisRect F a b)]
  simp

lemma rect_mono {a b d e : ℕ} (ha : a ≤ d) (hb : b ≤ e) :
    rect F a b ≤ rect F d e := by
  intro p hp
  exact mem_rect.mpr ⟨(mem_rect.mp hp).1.trans ha, (mem_rect.mp hp).2.trans hb⟩

lemma rect_mul {a b d e : ℕ} {P Q : MvPolynomial Bool F}
    (hp : P ∈ rect F a b) (hq : Q ∈ rect F d e) : P*Q ∈ rect F (a+d) (b+e) :=
  mem_rect.mpr ⟨(degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add (mem_rect.mp hp).1 (mem_rect.mp hq).1),
    (degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add (mem_rect.mp hp).2 (mem_rect.mp hq).2)⟩

lemma rect_move {a b : ℕ} {P : MvPolynomial Bool F}
    (hp : P ∈ rect F a b) (u v : F) : move u v P ∈ rect F a b := by
  simpa using hp

lemma rect_cancel {a b d e : ℕ} {P Q : MvPolynomial Bool F}
    (hp : P ≠ 0) (hx : degreeOf false P = a) (hy : degreeOf true P = b)
    (h : P*Q ∈ rect F (a+d) (b+e)) : Q ∈ rect F d e := by
  by_cases hq : Q = 0
  · simp [hq]
  simpa [degreeOf_mul_eq hp hq, hx, hy] using h

end Consecutive.Elim
end
end FileElimRect

-- Runs.ElimSyz
section FileElimSyz
section
namespace Consecutive.Elim
open MvPolynomial Module

variable {F : Type*} [Field F] {a b d e : ℕ} {P Q : MvPolynomial Bool F}

noncomputable def combine (P Q : MvPolynomial Bool F) (d e : ℕ) :
    (rect F d e × rect F d e) →ₗ[F] MvPolynomial Bool F :=
  ((LinearMap.mulLeft F P).domRestrict _).coprod ((LinearMap.mulLeft F Q).domRestrict _)

@[simp] lemma combine_apply (A : rect F d e × rect F d e) :
    combine P Q d e A = P * A.1.val + Q * A.2.val := rfl

noncomputable def syzygy (hP : P ∈ rect F a b) (hQ : Q ∈ rect F a b) (d e : ℕ) :
    rect F d e →ₗ[F] (rect F (a+d) (b+e) × rect F (a+d) (b+e)) :=
  (LinearMap.codRestrict _ ((LinearMap.mulLeft F (-Q)).domRestrict (rect F d e))
    (fun t => rect_mul ((rect F a b).neg_mem hQ) t.property)).prod
  (LinearMap.codRestrict _ ((LinearMap.mulLeft F P).domRestrict (rect F d e))
    (fun t => rect_mul hP t.property))

lemma syzygy_bound (h : IsRelPrime P Q) (hp : P ≠ 0)
    (hx : degreeOf false P = a) (hy : degreeOf true P = b)
    (hQ : Q ∈ rect F a b) (d e : ℕ) :
    finrank F (LinearMap.ker (combine P Q (a+d) (b+e))) ≤ (d+1)*(e+1) := by
  have hP : P ∈ rect F a b := mem_rect.mpr ⟨hx.le,hy.le⟩
  let J := syzygy hP hQ d e
  have hs : LinearMap.ker (combine P Q (a+d) (b+e)) ≤ LinearMap.range J := by
    rintro ⟨u,v⟩ huv
    change P*u.val + Q*v.val = 0 at huv
    have hdvd : P ∣ Q*v.val := by
      refine ⟨-u.val, ?_⟩
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans huv)
    obtain ⟨t,ht⟩ := h.dvd_of_dvd_mul_left hdvd
    have tmem : t ∈ rect F d e := rect_cancel hp hx hy (ht ▸ v.property)
    refine ⟨⟨t,tmem⟩, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      change -Q*t = u.val
      apply mul_left_cancel₀ hp
      rw [ht] at huv
      calc
        _ = -(Q*(P*t)) := by ring
        _ = _ := (eq_neg_of_add_eq_zero_left huv).symm
    · exact Subtype.ext ht.symm
  exact (Submodule.finrank_mono hs).trans ((LinearMap.finrank_range_le J).trans
    (finrank_rect _ _).le)

lemma combine_le (hP : P ∈ rect F a b) (hQ : Q ∈ rect F a b) (d e : ℕ) :
    LinearMap.range (combine P Q d e) ≤ rect F (a+d) (b+e) := by
  rintro _ ⟨⟨u,v⟩,rfl⟩
  exact (rect F _ _).add_mem (rect_mul hP u.property) (rect_mul hQ v.property)

theorem small_relation (h : IsRelPrime P Q) (hp : P ≠ 0)
    (hx : degreeOf false P = a) (hy : degreeOf true P = b)
    (hQ : Q ∈ rect F a b) (hsize : 2*a*b < (d+1)*(e+1)) :
    ∃ U V : MvPolynomial Bool F, U ∈ rect F (a+d) (b+e) ∧ V ∈ rect F (a+d) (b+e) ∧
      P*U + Q*V ≠ 0 ∧ P*U + Q*V ∈ rect F d e := by
  let S := combine P Q (a+d) (b+e)
  have hP : P ∈ rect F a b := mem_rect.mpr ⟨hx.le,hy.le⟩
  have hs : LinearMap.range S ⊔ rect F d e ≤ rect F (a+(a+d)) (b+(b+e)) :=
    sup_le (combine_le hP hQ _ _) (rect_mono (by omega) (by omega))
  have ht : LinearMap.range S ⊓ rect F d e ≠ ⊥ := by
    intro hz
    have h1 := Submodule.finrank_mono hs
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range S) (rect F d e)
    have h3 := LinearMap.finrank_range_add_finrank_ker S
    have h4 : finrank F (LinearMap.ker S) ≤ (d+1)*(e+1) := syzygy_bound h hp hx hy hQ d e
    rw [hz, finrank_bot] at h2
    simp only [finrank_rect, finrank_prod] at h1 h2 h3
    have hdim :
        2 * ((a+d+1)*(b+e+1)) + (d+1)*(e+1) >
        (a+(a+d)+1)*(b+(b+e)+1) + (d+1)*(e+1) := by
      linarith
    omega
  obtain ⟨A, ⟨⟨⟨U,V⟩,rfl⟩, hA⟩, hn⟩ := Submodule.ne_bot_iff _ |>.mp ht
  exact ⟨U.val,V.val,U.property,V.property,hn,hA⟩

end Consecutive.Elim
end
end FileElimSyz

-- Runs.ElimTop
section FileElimTop
section
namespace Consecutive.Elim
open MvPolynomial Finset
open scoped Polynomial

variable {F : Type*} [Field F]

lemma as_sum_Y (B : MvPolynomial Bool F) {n : ℕ} (hb : degreeOf true B < n) :
    B = ∑ j ∈ range n, atX ((tower B).coeff j) * X true ^ j := by
  apply tower_injective
  simp only [map_sum, map_mul, map_pow, tower_atX, tower_Y]
  exact Polynomial.as_sum_range_C_mul_X_pow' (tower B) (by rwa [tower_Y_degree])

lemma move_atX (v : F) (P : F[X]) : move 0 v (atX P) = atX P := by
  apply tower_injective
  simp

lemma move_atY (v : F) (P : F[X]) :
    move 0 v (atY P) = atY (Polynomial.taylor v P) := by
  apply tower_injective
  simp only [tower_move_Y, tower_atY, Polynomial.taylor_apply, Polynomial.map_comp,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]

lemma weight_top {n : ℕ} {v : Fin n → F} (hv : Function.Injective v)
    {a : ℕ} (ha : a < n) :
    (∑ i, C (Consecutive.Detect.weight univ v i) * (X true + C (v i)) ^ a) =
      if n - 1 = a then 1 else 0 := by
  have h := congrArg (atY (F := F)) (Consecutive.Detect.weight_shifted_moment
    (s := univ) (a := a) hv.injOn (by simpa using ha))
  simpa [atY, algebraMap_eq, apply_ite] using h

theorem top_coeff {n : ℕ} (B : MvPolynomial Bool F)
    (hd : B.degreeOf true = n) {v : Fin (n+1) → F} (hv : Function.Injective v) :
    (∑ i, C (Consecutive.Detect.weight univ v i) * move 0 (v i) B) =
      atX ((tower B).coeff n) := by
  conv_lhs => rw [as_sum_Y B (n := n+1) (by omega)]
  simp only [map_sum, map_mul, map_pow, move_atX, move_X, ite_true, mul_sum]
  rw [sum_comm]
  have H (a : ℕ) (ha : a ∈ range (n+1)) :
      (∑ i, C (Consecutive.Detect.weight univ v i) *
        (atX ((tower B).coeff a) * (X true + C (v i)) ^ a)) =
      if n = a then atX ((tower B).coeff a) else 0 := by
    simp_rw [mul_left_comm (C _) (atX _) _, ← mul_sum, weight_top hv (mem_range.mp ha)]
    split <;> simp_all
  rw [sum_congr rfl H]
  simp

lemma weights_pad {l r : ℕ} (h : r ≤ l) (u : Fin r → F) :
    ∃ c : Fin l → F, ∀ B : MvPolynomial Bool F,
      (∑ i, C (c i) * move 0 (i.val : F) B) =
        ∑ j, C (u j) * move 0 (j.val : F) B := by
  refine ⟨fun i => ∑ j, if Fin.castLE h j = i then u j else 0, fun B => ?_⟩
  simp only [map_sum, Finset.sum_mul, apply_ite, map_zero, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem isolate_X {d l : ℕ} {B : MvPolynomial Bool F} (hB : B ≠ 0)
    (hX : degreeOf false B ≤ d) (hY : degreeOf true B < l)
    (hchar : Function.Injective (fun i : Fin l => (i.val : F))) :
    ∃ R : F[X], ∃ c : Fin l → F, R.Monic ∧ R.natDegree ≤ d ∧
      atX R = ∑ i, C (c i) * move 0 (i.val : F) B := by
  let n := B.degreeOf true
  let h : n+1 ≤ l := hY
  let v (i : Fin (n+1)) := (i.val : F)
  have hv : Function.Injective v := by
    intro i j e
    exact Fin.ext (congrArg (@Fin.val l) (hchar (a₁ := Fin.castLE h i) (a₂ := Fin.castLE h j) e))
  let P := (tower B).coeff n
  have hp : P ≠ 0 := by
    have ne : tower B ≠ 0 := fun hz => hB (tower_injective (hz.trans (map_zero _).symm))
    simpa only [Polynomial.leadingCoeff, tower_Y_degree] using
      Polynomial.leadingCoeff_ne_zero.mpr ne
  let b := P.leadingCoeff⁻¹
  obtain ⟨w,hw⟩ := weights_pad h (Consecutive.Detect.weight univ v)
  refine ⟨P * Polynomial.C b, fun i => b * w i, Polynomial.monic_mul_leadingCoeff_inv hp,
    Polynomial.natDegree_mul_le.trans ?_, ?_⟩
  · rw [Polynomial.natDegree_C, add_zero]
    exact (tower_X_le B).mpr hX _
  · have e : (∑ i, C (w i) * move 0 (i.val : F) B) = atX P :=
      (hw B).trans (top_coeff B rfl hv)
    have eb : atX (Polynomial.C b) = (C b : MvPolynomial Bool F) := by
      simp [atX, algebraMap_eq]
    rw [map_mul, eb, ← e, mul_comm, mul_sum]
    simp only [map_mul, mul_assoc]

end Consecutive.Elim
end
end FileElimTop

-- Runs.ElimPair
section FileElimPair
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {a b d e : ℕ} {P Q : MvPolynomial Bool F}

theorem residual_pair (h : IsRelPrime P Q) (hp : P ≠ 0)
    (hx : degreeOf false P = a) (hy : degreeOf true P = b)
    (hQ : Q ∈ rect F a b) (hsize : 2*a*b < (d+1)*(e+1))
    (hchar : Function.Injective (fun i : Fin (e+1) => (i.val : F))) :
    ∃ R : F[X], ∃ U V : Fin (e+1) → MvPolynomial Bool F, R.Monic ∧ R.natDegree ≤ d ∧
      (∀ i, U i ∈ rect F (a+d) (b+e)) ∧ (∀ i, V i ∈ rect F (a+d) (b+e)) ∧
      atX R = ∑ i, (U i * move 0 (i.val : F) P + V i * move 0 (i.val : F) Q) := by
  obtain ⟨U,V,hU,hV,hne,hrect⟩ := small_relation h hp hx hy hQ hsize
  obtain ⟨R,c,hR,hd,h⟩ := isolate_X hne (mem_rect.mp hrect).1
    (Nat.lt_succ_of_le (mem_rect.mp hrect).2) hchar
  refine ⟨R, fun i => C (c i) * move 0 (i.val : F) U,
    fun i => C (c i) * move 0 (i.val : F) V, hR, hd, ?_, ?_, ?_⟩
  · intro i
    simpa only [Algebra.smul_def, algebraMap_eq] using
      (rect F _ _).smul_mem (c i) (rect_move hU 0 (i.val : F))
  · intro i
    simpa only [Algebra.smul_def, algebraMap_eq] using
      (rect F _ _).smul_mem (c i) (rect_move hV 0 (i.val : F))
  · rw [h]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,map_add]
    ring

end Consecutive.Elim
end
end FileElimPair

-- Runs.ElimFactors
section FileElimFactors
section
namespace Consecutive.Elim
open MvPolynomial UniqueFactorizationMonoid

variable {F : Type*} [Field F] {P Q : MvPolynomial Bool F}

noncomputable def bideg (B : MvPolynomial Bool F) : ℕ :=
  B.degreeOf false + B.degreeOf true

lemma degree_le_of_dvd (i : Bool) (h : P ∣ Q) (hq : Q ≠ 0) :
    degreeOf i P ≤ degreeOf i Q := by
  obtain ⟨T,rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

lemma bideg_mul (hp : P ≠ 0) (hq : Q ≠ 0) : bideg (P*Q) = bideg P + bideg Q := by
  simp only [bideg, degreeOf_mul_eq hp hq]
  omega

lemma bideg_le_of_dvd (h : P ∣ Q) (hq : Q ≠ 0) : bideg P ≤ bideg Q :=
  Nat.add_le_add (degree_le_of_dvd false h hq) (degree_le_of_dvd true h hq)

lemma bideg_zero (hp : P ≠ 0) (hd : bideg P = 0) : IsUnit P := by
  have hY : (tower P).natDegree = 0 := by rw [tower_Y_degree]; unfold bideg at hd; omega
  have hX : degreeOf false P ≤ 0 := by unfold bideg at hd; omega
  have h0 := (tower_X_le P).mpr hX 0
  let a := ((tower P).coeff 0).coeff 0
  have e : P = C a := by
    apply tower_injective
    rw [tower_C]
    exact (Polynomial.eq_C_of_natDegree_eq_zero hY).trans
      (congrArg Polynomial.C (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)))
  have ha : a ≠ 0 := by intro hz; exact hp (e.trans (by rw [hz, map_zero]))
  rw [e]
  exact IsUnit.map C (isUnit_iff_ne_zero.mpr ha)

lemma bideg_prime (hp : Prime P) : 1 ≤ bideg P :=
  Nat.pos_of_ne_zero (fun hz => hp.not_isUnit (bideg_zero hp.ne_zero hz))

lemma bideg_prod_ge (s : Multiset (MvPolynomial Bool F)) (h : ∀ p ∈ s, Prime p) :
    s.prod ≠ 0 ∧ s.card ≤ bideg s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := h p (by simp)
    obtain ⟨hs,hb⟩ := ih (fun x hx => h x (by simp [hx]))
    rw [Multiset.prod_cons, Multiset.card_cons, bideg_mul hp.ne_zero hs]
    exact ⟨mul_ne_zero hp.ne_zero hs, by have := bideg_prime hp; omega⟩

lemma factors_le (hp : P ≠ 0) : (factors P).card ≤ bideg P :=
  (bideg_prod_ge (factors P) prime_of_factor).2.trans (bideg_le_of_dvd (factors_prod hp).dvd hp)

lemma prime_member (hp : Prime P) (s : Multiset (MvPolynomial Bool F)) (hd : P ∣ s.prod) :
    ∃ p ∈ s, P ∣ p := by
  induction s using Multiset.induction_on with
  | empty => exact (hp.not_isUnit (isUnit_iff_dvd_one.mpr (by simpa using hd))).elim
  | cons p s ih =>
    rw [Multiset.prod_cons] at hd
    rcases hp.dvd_or_dvd hd with h | h
    · exact ⟨p, by simp, h⟩
    · obtain ⟨q,hq,hqd⟩ := ih h
      exact ⟨q,by simp [hq],hqd⟩

lemma factor_associated (hq : Q ≠ 0) (hp : Prime P) (hd : P ∣ Q) :
    ∃ p ∈ factors Q, Associated P p := by
  obtain ⟨p,hm,h⟩ := prime_member hp (factors Q) (hd.trans (factors_prod hq).symm.dvd)
  exact ⟨p,hm,hp.irreducible.associated_of_dvd (irreducible_of_factor p hm) h⟩

lemma coprime_of_avoid (hp : P ≠ 0) (h : ∀ t ∈ factors P, ¬ t ∣ Q) : IsRelPrime P Q := by
  apply (isRelPrime_iff_no_prime_factors hp).mpr
  intro t h1 h2 ht
  obtain ⟨p,hm,e⟩ := factor_associated hp ht h1
  exact h p hm (e.symm.dvd.trans h2)

end Consecutive.Elim
end
end FileElimFactors

-- Runs.ElimAvoid
section FileElimAvoid
section
namespace Consecutive.Elim
open MvPolynomial UniqueFactorizationMonoid

variable {F : Type*} [Field F] {N : ℕ} {P Q : MvPolynomial Bool F}

lemma bad_line {d : MvPolynomial Bool F} {x y : F} (hne : x ≠ y)
    (hx : d ∣ P + C x * Q) (hy : d ∣ P + C y * Q) : d ∣ P ∧ d ∣ Q := by
  have hl := dvd_sub hx hy
  rw [add_sub_add_left_eq_sub, ← sub_mul, ← map_sub] at hl
  have hunit : IsUnit (C (x-y) : MvPolynomial Bool F) :=
    IsUnit.map C (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hq : d ∣ Q := hunit.dvd_mul_left.mp hl
  have h := dvd_sub hx (dvd_mul_of_dvd_right hq (C x))
  exact ⟨by simpa using h,hq⟩

lemma avoid_line (s : Finset (MvPolynomial Bool F))
    (h : ∀ p ∈ s, ¬ (p ∣ P ∧ p ∣ Q)) (hcard : s.card < N)
    {v : Fin N → F} (hv : Function.Injective v) :
    ∃ i, ∀ p ∈ s, ¬ p ∣ P + C (v i) * Q := by
  classical
  by_contra! hn
  choose d hd hdiv using hn
  let f (i : Fin N) : s := ⟨d i,hd i⟩
  have hlt : Fintype.card s < Fintype.card (Fin N) := by simpa using hcard
  obtain ⟨i,j,hij,hij'⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have e : d i = d j := congrArg Subtype.val hij'
  exact h (d i) (hd i) (bad_line (hv.ne hij) (hdiv i) (e.symm ▸ hdiv j))

theorem avoid_finite (V : Submodule F (MvPolynomial Bool F)) (s : Finset (MvPolynomial Bool F))
    (h : ∀ p ∈ s, ∃ R ∈ V, ¬ p ∣ R) (hcard : s.card < N)
    {v : Fin N → F} (hv : Function.Injective v) :
    ∃ Q ∈ V, ∀ p ∈ s, ¬ p ∣ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, V.zero_mem, by simp⟩
  | @insert p s hps ih =>
    obtain ⟨P,hP,hgood⟩ := ih (fun q hq => h q (by simp [hq]))
      (lt_of_le_of_lt (Finset.card_le_card (Finset.subset_insert p s)) hcard)
    obtain ⟨Q,hQ,hq⟩ := h p (by simp)
    have hboth : ∀ d ∈ insert p s, ¬ (d ∣ P ∧ d ∣ Q) := by
      intro d hd hdvd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact hq hdvd.2
      · exact hgood d hd hdvd.1
    obtain ⟨i,hi⟩ := avoid_line _ hboth hcard hv
    exact ⟨P + C (v i)*Q, V.add_mem hP (by
      simpa [Algebra.smul_def, algebraMap_eq] using V.smul_mem (v i) hQ),hi⟩

theorem coprime_combination {ι : Type*} [Fintype ι] (B : ι → MvPolynomial Bool F)
    (hp : P ≠ 0) (h : ∀ d, (∀ j, d ∣ B j) → IsUnit d)
    (hcard : bideg P < N) {v : Fin N → F} (hv : Function.Injective v) :
    ∃ c : ι → F, IsRelPrime P (∑ j, C (c j) * B j) := by
  classical
  let V := Submodule.span F (Set.range B)
  let s := (factors P).toFinset
  have hs : ∀ d ∈ s, ∃ R ∈ V, ¬ d ∣ R := by
    intro d hd
    have hne : ¬ (∀ j, d ∣ B j) :=
      fun hz => (prime_of_factor d (Multiset.mem_toFinset.mp hd)).not_isUnit (h d hz)
    obtain ⟨j,hj⟩ := not_forall.mp hne
    exact ⟨B j, Submodule.subset_span ⟨j,rfl⟩, hj⟩
  have hc := (Multiset.toFinset_card_le (factors P)).trans_lt ((factors_le hp).trans_lt hcard)
  obtain ⟨Q,hQ,hgood⟩ := avoid_finite V s hs hc hv
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hQ
  simp only [Algebra.smul_def, algebraMap_eq] at hc
  refine ⟨c, ?_⟩
  rw [hc]
  exact coprime_of_avoid hp (fun d hd => hgood d (Multiset.mem_toFinset.mpr hd))

end Consecutive.Elim
end
end FileElimAvoid

-- Runs.ElimResidual
section FileElimResidual
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {a b d e N l : ℕ} {ι : Type*} [Fintype ι]

lemma rect_Cmul {a b : ℕ} (c : F) {P : MvPolynomial Bool F} (hp : P ∈ rect F a b) :
    C c * P ∈ rect F a b := by
  simpa only [Algebra.smul_def, algebraMap_eq] using (rect F _ _).smul_mem c hp

lemma distribute_pair (B : ι → MvPolynomial Bool F) (j₀ : ι) (c : ι → F)
    (U V : MvPolynomial Bool F) (hU : U ∈ rect F a b) (hV : V ∈ rect F a b) (v : F) :
    ∃ Q : ι → MvPolynomial Bool F, (∀ i, Q i ∈ rect F a b) ∧
      U * move 0 v (B j₀) + V * move 0 v (∑ i, C (c i) * B i) =
        ∑ i, Q i * move 0 v (B i) := by
  classical
  refine ⟨fun i => (if j₀ = i then U else 0) + C (c i) * V, ?_, ?_⟩
  · intro i
    exact (rect F _ _).add_mem (by split <;> simp [hU]) (rect_Cmul _ hV)
  · simp only [map_sum, map_mul, move_C, Finset.mul_sum, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Fintype.sum_ite_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem residual_size (B : ι → MvPolynomial Bool F) (j₀ : ι)
    (hne : B j₀ ≠ 0) (hX : (B j₀).degreeOf false = a) (hY : (B j₀).degreeOf true = b)
    (hr : ∀ i, B i ∈ rect F a b)
    (h : ∀ u, (∀ j, u ∣ B j) → IsUnit u)
    (hsize : 2*a*b < (d+1)*(e+1))
    (hchar : Function.Injective (fun i : Fin (e+1) => (i.val : F)))
    (hcard : a+b < N) {v : Fin N → F} (hv : Function.Injective v) :
    ∃ R : F[X], ∃ Q : Fin (e+1) → ι → MvPolynomial Bool F,
      R.Monic ∧ R.natDegree ≤ d ∧ (∀ i j, Q i j ∈ rect F (a+d) (b+e)) ∧
      atX R = ∑ i, ∑ j, Q i j * move 0 (i.val : F) (B j) := by
  have hb : bideg (B j₀) < N := by simp [bideg,hX,hY,hcard]
  obtain ⟨c,hc⟩ := coprime_combination B hne h hb hv
  have sum_mem : (∑ j, C (c j) * B j) ∈ rect F a b :=
    Submodule.sum_mem _ (fun i _ => rect_Cmul _ (hr i))
  obtain ⟨R,U,V,hR,hdeg,hU,hV,hrep⟩ := residual_pair hc hne hX hY sum_mem hsize hchar
  choose Q hQ he using fun i => distribute_pair B j₀ c (U i) (V i) (hU i) (hV i) (i.val : F)
  exact ⟨R,Q,hR,hdeg,hQ,hrep.trans (Finset.sum_congr rfl (fun i _ => he i))⟩

theorem residual (B : ι → MvPolynomial Bool F) (j₀ : ι)
    (hne : B j₀ ≠ 0) (hX : ∀ j, (B j).degreeOf false = a) (hY : ∀ j, (B j).degreeOf true = b)
    (h : ∀ u, (∀ j, u ∣ B j) → IsUnit u) (hl : 0 < l)
    (hchar : Function.Injective (fun i : Fin l => (i.val : F)))
    (hcard : a+b < N) {v : Fin N → F} (hv : Function.Injective v) :
    ∃ R : F[X], ∃ Q : Fin l → ι → MvPolynomial Bool F,
      R.Monic ∧ R.natDegree ≤ 2*a*b/l ∧
      (∀ i j, Q i j ∈ rect F (a+2*a*b/l) (b+(l-1))) ∧
      atX R = ∑ i, ∑ j, Q i j * move 0 (i.val : F) (B j) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  exact residual_size B j₀ hne (hX _) (hY _)
    (fun j => mem_rect.mpr ⟨(hX j).le,(hY j).le⟩) h
    ((Nat.div_lt_iff_lt_mul hl).mp (Nat.lt_succ_self _)) hchar hcard hv

end Consecutive.Elim
end
end FileElimResidual

-- Runs.ElimLine
section FileElimLine
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F]

noncomputable def line (a b : F) : MvPolynomial Bool F := C a * X false + C b * X true

@[simp] lemma line_X : line (1:F) 0 = X false := by simp [line]
@[simp] lemma line_Y : line (0:F) 1 = X true := by simp [line]

noncomputable def cut (i : Bool) : MvPolynomial Bool F →ₐ[F] F[X] :=
  aeval (fun j => if i = j then Polynomial.X else 0)

@[simp] lemma cut_C (i : Bool) (c : F) : cut i (C c) = Polynomial.C c := by
  simp [cut, Polynomial.algebraMap_eq]

@[simp] lemma cut_X (i j : Bool) :
    cut i (X j : MvPolynomial Bool F) = if i = j then Polynomial.X else 0 := by
  simp [cut]

lemma cut_degree (i : Bool) (P : MvPolynomial Bool F) :
    (cut i P).natDegree ≤ P.degreeOf i := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [cut, aeval_monomial, Finsupp.prod_fintype, Fintype.prod_bool, Polynomial.algebraMap_eq]
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    apply (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le).trans
    have h := le_degreeOf_of_mem_support i hd
    cases i <;> simpa using h
  · simp

lemma line_degree_le (a b : F) (i : Bool) : degreeOf i (line a b) ≤ 1 := by
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · apply (degreeOf_C_mul_le _ _ _).trans
    cases i <;> simp [degreeOf_X_of_ne]
  · apply (degreeOf_C_mul_le _ _ _).trans
    cases i <;> simp [degreeOf_X_of_ne]

lemma eval_degree_le (L : MvPolynomial Bool F) (f : F[X]) (i : Bool) :
    degreeOf i (Polynomial.aeval L f) ≤ f.natDegree * degreeOf i L := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro j hj
  apply (degreeOf_C_mul_le _ _ _).trans
  exact (degreeOf_pow_le _ _ _).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

lemma eval_line_le (a b : F) (f : F[X]) (i : Bool) :
    degreeOf i (Polynomial.aeval (line a b) f) ≤ f.natDegree :=
  (eval_degree_le _ f i).trans ((Nat.mul_le_mul_left _ (line_degree_le a b i)).trans
    (Nat.mul_one _).le)

lemma cut_line (a b : F) (i : Bool) (f : F[X]) :
    cut i (Polynomial.aeval (line a b) f) =
      f.comp (Polynomial.C (if i then b else a) * Polynomial.X) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_def, Polynomial.algebraMap_eq]
  unfold Polynomial.comp
  cases i <;> simp [line]

lemma degree_line (a b : F) (i : Bool) (h : (if i then b else a) ≠ 0) (f : F[X]) :
    degreeOf i (Polynomial.aeval (line a b) f) = f.natDegree := by
  refine le_antisymm (eval_line_le _ _ _ _) ?_
  have e := cut_degree i (Polynomial.aeval (line a b) f)
  rwa [cut_line, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ h, mul_one] at e

lemma line_injective {a b : F} (h : a ≠ 0 ∨ b ≠ 0) :
    Function.Injective (Polynomial.aeval (R := F) (line a b)) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro f hf
  have hz : f.natDegree = 0 := by
    rcases h with ha | hb
    · rw [← degree_line a b false ha, hf, degreeOf_zero]
    · rw [← degree_line a b true hb, hf, degreeOf_zero]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hz] at hf ⊢
  rw [Polynomial.aeval_C, algebraMap_eq] at hf
  rw [(C_injective Bool F) (hf.trans (map_zero _).symm), map_zero]

lemma move_line (a b u v : F) :
    move u v (line a b) = line a b + C (a*u + b*v) := by
  simp [line]
  ring

lemma move_eval_line (a b u v : F) (f : F[X]) :
    move u v (Polynomial.aeval (line a b) f) =
      Polynomial.aeval (line a b) (Polynomial.taylor (a*u + b*v) f) := by
  rw [← Polynomial.aeval_algHom_apply, move_line, Polynomial.taylor_apply, Polynomial.aeval_comp]
  simp [algebraMap_eq]

end Consecutive.Elim
end
end FileElimLine

-- Runs.ElimInertia
section FileElimInertia
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P Q : MvPolynomial Bool F}

lemma eq_C_of_bideg_zero (h : bideg P = 0) : ∃ c : F, P = C c := by
  unfold bideg at h
  have hY : (tower P).natDegree = 0 := by rw [tower_Y_degree]; omega
  have hX : degreeOf false P ≤ 0 := by omega
  have h0 := (tower_X_le P).mpr hX 0
  refine ⟨((tower P).coeff 0).coeff 0, tower_injective ?_⟩
  rw [tower_C]
  exact (Polynomial.eq_C_of_natDegree_eq_zero hY).trans
    (congrArg Polynomial.C (Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)))

lemma move_dvd_scalar (u v : F) (hp : P ≠ 0) (h : P ∣ move u v P) :
    ∃ c : F, move u v P = C c * P := by
  obtain ⟨Q,hQ⟩ := h
  have hne : Q ≠ 0 := right_ne_zero_of_mul (by rwa [← hQ, ne_eq, move_eq_zero])
  have hdeg : bideg (move u v P) = bideg P := by simp [bideg]
  rw [hQ,bideg_mul hp hne] at hdeg
  obtain ⟨c,hc⟩ := eq_C_of_bideg_zero (show bideg Q = 0 by omega)
  exact ⟨c,by rw [hQ,hc,mul_comm]⟩

lemma move_dvd_eq (u v : F) (h : P ∣ move u v P) : move u v P = P := by
  by_cases hp : P = 0
  · simp [hp]
  obtain ⟨c,hc⟩ := move_dvd_scalar u v hp h
  have ne : tower P ≠ 0 := fun e => hp (tower_injective (e.trans (map_zero _).symm))
  have hdeg : (shiftX u (tower P)).natDegree = (tower P).natDegree := by
    rw [← tower_move_X, tower_Y_degree, move_degree, tower_Y_degree]
  have hh := congrArg (fun B => (tower B).coeff (shiftX u (tower P)).natDegree) hc
  simp only [tower_move, Polynomial.coeff_taylor_natDegree, map_mul, tower_C,
    Polynomial.coeff_C_mul] at hh
  rw [Polynomial.leadingCoeff, hdeg, coeff_shiftX] at hh
  let p := (tower P).leadingCoeff
  have hpn : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ne
  change Polynomial.taylor u p = Polynomial.C c * p at hh
  have e := congrArg (fun f : F[X] => f.coeff p.natDegree) hh
  simp only [Polynomial.coeff_taylor_natDegree, Polynomial.coeff_C_mul] at e
  have hd : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpn
  have hone : c = 1 := mul_right_cancel₀ hd (e.symm.trans (one_mul _).symm)
  rw [hc, hone, map_one, one_mul]

lemma associated_move_sub (u v w z : F)
    (h : Associated (move u v P) (move w z P)) : move (w-u) (z-v) P = P := by
  apply move_dvd_eq
  have he := map_dvd (move (-u) (-v)) h.dvd
  simpa [move_move,sub_eq_add_neg,add_comm] using he

end Consecutive.Elim
end
end FileElimInertia

-- Runs.ElimProfile
section FileElimProfile
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P : MvPolynomial Bool F} {u v : F} {N : ℕ}

noncomputable def profile (u v : F) :
    MvPolynomial Bool F →ₐ[F] Polynomial (MvPolynomial Bool F) :=
  aeval (fun i => Polynomial.C (X i) +
    Polynomial.C (C (if i then v else u)) * Polynomial.X)

noncomputable def along (u v : F) (z : MvPolynomial Bool F) :
    MvPolynomial Bool F →ₐ[F] MvPolynomial Bool F :=
  aeval (fun i => X i + C (if i then v else u) * z)

lemma eval_profile (u v : F) (z B : MvPolynomial Bool F) :
    (profile u v B).eval z = along u v z B := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [profile,along,Polynomial.algebraMap_apply,algebraMap_eq]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul]
    simp [profile,along]

lemma profile_constant (u v c : F) (B : MvPolynomial Bool F) :
    (profile u v B).eval (C c) = move (c*u) (c*v) B := by
  rw [eval_profile]
  suffices along u v (C c) = move (c*u) (c*v) by rw [this]
  apply algHom_ext
  intro i
  cases i <;> simp [along, mul_comm]

lemma profile_degree (u v : F) (B : MvPolynomial Bool F) :
    (profile u v B).natDegree ≤ bideg B := by
  conv_lhs => rw [B.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [profile, aeval_monomial, Finsupp.prod_fintype, Fintype.prod_bool,
    Polynomial.algebraMap_apply]
  · apply (Polynomial.natDegree_C_mul_le _ _).trans
    apply Polynomial.natDegree_mul_le.trans
    apply (Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le).trans
    have e (i : Bool) (a : F) :
        (Polynomial.C (X i) + Polynomial.C (C a) * Polynomial.X :
          Polynomial (MvPolynomial Bool F)).natDegree ≤ 1 :=
      Polynomial.natDegree_add_le_of_degree_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (e _ _))
      (Nat.mul_le_mul_left _ (e _ _))).trans
    have hX := le_degreeOf_of_mem_support false hd
    have hY := le_degreeOf_of_mem_support true hd
    simp only [mul_one,bideg]
    omega
  · simp

lemma move_iterate (h : move u v P = P) (i : ℕ) :
    move ((i:F)*u) ((i:F)*v) P = P := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,← move_move,h,ih]

lemma invariant_along (h : move u v P = P) (hd : bideg P < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (z : MvPolynomial Bool F) : along u v z P = P := by
  have hi : Function.Injective (fun i : Fin N => (C (i.val : F) : MvPolynomial Bool F)) :=
    (C_injective Bool F).comp hchar
  have hz : profile u v P - Polynomial.C P = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi (fun i => ?_) ?_
    · rw [Polynomial.eval_sub, profile_constant, move_iterate h, Polynomial.eval_C, sub_self]
    · rw [Fintype.card_fin]
      apply lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans _) hd
      exact max_le (profile_degree _ _ _) (by simp)
  rw [← eval_profile, sub_eq_zero.mp hz, Polynomial.eval_C]

end Consecutive.Elim
end
end FileElimProfile
