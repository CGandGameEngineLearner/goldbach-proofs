import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.RowSpaces

noncomputable section

namespace PaleyClass.Pencil

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

section Matrices

variable {I J : Type*} {n t H : ℕ}

def pencil (A B : I → J → K[X]) : Matrix I J K[X][Y] :=
  Matrix.of fun i j => C (B i j) - Y * C (A i j)

lemma det_degree [Fintype I] {R : Type*} [CommRing R] [DecidableEq I] (M : Matrix I I R[X])
    (e : I → ℕ) (h : ∀ i j, (M i j).natDegree ≤ e i) :
    M.det.natDegree ≤ ∑ i, e i := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  exact Finset.sum_le_sum fun i _ => h i (σ i)

lemma pencil_x {A B : I → J → K[X]} {e : I → ℕ}
    (hA : ∀ i j, (A i j).natDegree ≤ e i)
    (hB : ∀ i j, (B i j).natDegree ≤ e i) (i : I) (j : J) :
    xdeg (pencil A B i j) ≤ e i := by
  rw [xdeg, pencil, Matrix.of_apply, map_sub, map_mul, swap_Y, swap_C, swap_C]
  apply (natDegree_sub_le _ _).trans
  apply max_le (natDegree_map_le.trans (hB _ _))
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  exact natDegree_map_le.trans (hA _ _)

lemma pencil_y (A B : I → J → K[X]) (i : I) (j : J) :
    (pencil A B i j).natDegree ≤ 1 := by
  rw [pencil, Matrix.of_apply]
  apply (natDegree_sub_le _ _).trans
  apply max_le (by simp)
  exact natDegree_mul_le.trans (by simp)

lemma det_xdeg [Fintype I] [DecidableEq I] (M : Matrix I I K[X][Y]) (e : I → ℕ)
    (h : ∀ i j, xdeg (M i j) ≤ e i) : xdeg M.det ≤ ∑ i, e i := by
  rw [xdeg, AlgEquiv.map_det]
  exact det_degree _ e h

lemma minor_x [Fintype I] {A B : I → J → K[X]} {e : I → ℕ}
    (hsum : ∑ i, e i ≤ H)
    (hA : ∀ i j, (A i j).natDegree ≤ e i)
    (hB : ∀ i j, (B i j).natDegree ≤ e i)
    {u : Fin n → I} (hu : Function.Injective u) (v : Fin n → J) :
    xdeg ((pencil A B).submatrix u v).det ≤ H := by
  classical
  have hx := det_xdeg ((pencil A B).submatrix u v) (e ∘ u)
    (fun i j => pencil_x hA hB (u i) (v j))
  apply hx.trans
  simp only [Function.comp_apply]
  rw [← sum_image hu.injOn]
  exact (sum_le_sum_of_subset (subset_univ _)).trans hsum

lemma minor_y (A B : I → J → K[X]) (u : Fin n → I) (v : Fin n → J) :
    ((pencil A B).submatrix u v).det.natDegree ≤ n := by
  have h := det_degree ((pencil A B).submatrix u v) (fun _ => 1)
    (fun i j => pencil_y A B (u i) (v j))
  simpa using h

lemma minor_row {R : Type*} [CommRing R] {M : Matrix I J R}
    {u : Fin n → I} {v : Fin n → J} (h : (M.submatrix u v).det ≠ 0) :
    Function.Injective u := by
  intro i j hij
  by_contra hn
  exact h (Matrix.det_zero_of_row_eq hn (by ext k; simp [hij]))

lemma minor_col {R : Type*} [CommRing R] {M : Matrix I J R}
    {u : Fin n → I} {v : Fin n → J} (h : (M.submatrix u v).det ≠ 0) :
    Function.Injective v := by
  intro i j hij
  by_contra hn
  exact h (Matrix.det_zero_of_column_eq hn (by intro k; simp [hij]))

lemma permCols {R : Type*} [CommRing R] {M : Matrix I (Fin t) R}
    {F : R} (hall : ∀ u : Fin t → I, F ∣ (M.submatrix u id).det)
    (u : Fin t → I) (v : Fin t → Fin t) : F ∣ (M.submatrix u v).det := by
  by_cases hz : (M.submatrix u v).det = 0
  · rw [hz]; exact dvd_zero _
  let σ := Equiv.ofBijective _ (minor_col hz).bijective_of_finite
  change F ∣ ((M.submatrix u id).submatrix id σ).det
  rw [Matrix.det_permute']
  exact dvd_mul_of_dvd_right (hall u) _

private lemma maximalMinor {R : Type*} [CommRing R] {M : Matrix I (Fin t) R}
    {F : R} (hn : ¬ F ∣ 1) (hall : ∀ u : Fin t → I, F ∣ (M.submatrix u id).det) :
    ∃ n, n < t ∧ (∃ u : Fin n → I, ∃ v : Fin n → Fin t,
       ¬ F ∣ (M.submatrix u v).det) ∧
      ∀ u : Fin (n+1) → I, ∀ v : Fin (n+1) → Fin t, F ∣ (M.submatrix u v).det := by
  classical
  let s := (range (t+1)).filter fun n => ∃ u : Fin n → I, ∃ v : Fin n → Fin t,
    ¬ F ∣ (M.submatrix u v).det
  have hz : 0 ∈ s := by
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Fin.elim0, Fin.elim0, by
      rw [Matrix.det_fin_zero]; exact hn⟩
  obtain ⟨n, hm, hmax⟩ := exists_max_image s id ⟨0, hz⟩
  obtain ⟨hn', hminor⟩ := mem_filter.mp hm
  have ht : n < t := by
    have hh := mem_range.mp hn'
    by_contra hn
    have he : n = t := by omega
    subst n
    obtain ⟨u, v, h⟩ := hminor
    exact h (permCols hall u v)
  refine ⟨n, ht, hminor, fun u v => ?_⟩
  by_contra hu
  have h := hmax (n+1) (mem_filter.mpr ⟨mem_range.mpr (by omega), u, v, hu⟩)
  exact Nat.not_succ_le_self n h

lemma missingCol {n t : ℕ} (v : Fin n → Fin t) (ht : n < t) :
    ∃ j, ∀ i, v i ≠ j := by
  by_contra! h
  have hc := Fintype.card_le_of_surjective v h
  simp at hc
  exact ht.not_ge hc

private lemma sign_deg {R : Type*} [CommRing R] (n : ℕ) (P : R[X]) :
    ((-1) ^ n * P).natDegree ≤ P.natDegree := by
  have h : ((-1 : R[X]) ^ n).natDegree = 0 := by
    exact Nat.eq_zero_of_le_zero (natDegree_pow_le.trans (by simp))
  exact natDegree_mul_le.trans (by simp [h])

def shortKernel (A B : I → Fin t → K[X]) (H : ℕ) (F : K[X][Y]) : Prop :=
  ∃ h : Fin t → K[X][Y], (∃ j, ¬ F ∣ h j) ∧ (∀ j, xdeg (h j) ≤ H) ∧
    (∀ j, (h j).natDegree < t) ∧
    (∀ i, F ∣ ∑ j, (C (B i j) - Y * C (A i j)) * h j)

/-- A maximal surviving minor and one further column give a right kernel
with the polynomial degrees of the original minors. -/
theorem shortKernel_of_minors [Fintype I] {A B : I → Fin t → K[X]} {e : I → ℕ}
    (hsum : ∑ i, e i ≤ H) (hA : ∀ i j, (A i j).natDegree ≤ e i)
    (hB : ∀ i j, (B i j).natDegree ≤ e i)
    {F : K[X][Y]} (hn : ¬ F ∣ 1)
    (hall : ∀ u : Fin t → I, F ∣ ((pencil A B).submatrix u id).det) :
    shortKernel A B H F := by
  classical
  obtain ⟨n, ht, ⟨u, v, hm⟩, hmax⟩ := maximalMinor hn hall
  have hu := minor_row (M := pencil A B) (u := u) (v := v)
    (fun h => hm (by rw [h]; exact dvd_zero _))
  obtain ⟨j, hj⟩ := missingCol v ht
  let w : Fin (n+1) → Fin t := Fin.cons j v
  let r (l : Fin (n+1)) :=
    (-1 : K[X][Y]) ^ l.val * ((pencil A B).submatrix u (w ∘ l.succAbove)).det
  let h (a : Fin t) := ∑ l, if w l = a then r l else 0
  refine ⟨h, ⟨j, ?_⟩, fun a => ?_, fun a => ?_, fun i => ?_⟩
  · have he : w ∘ Fin.succ = v := by
      ext b
      simp [w]
    have hr : h j = ((pencil A B).submatrix u v).det := by
      unfold h
      rw [Fin.sum_univ_succ]
      have hz (i : Fin n) : w i.succ ≠ j := by simpa [w] using hj i
      simp only [hz, ↓reduceIte, sum_const_zero, add_zero]
      have hw : w 0 = j := rfl
      simp [hw, r, he]
    rwa [hr]
  · unfold h xdeg
    rw [map_sum]
    apply natDegree_sum_le_of_forall_le
    intro l _
    split
    · unfold r
      rw [map_mul, map_pow, map_neg, map_one]
      exact (sign_deg _ _).trans (minor_x hsum hA hB hu _)
    · simp
  · apply lt_of_le_of_lt _ ht
    unfold h
    apply natDegree_sum_le_of_forall_le
    intro l _
    split
    · exact (sign_deg _ _).trans (minor_y A B u _)
    · simp
  · let U : Fin (n+1) → I := Fin.cons i u
    change F ∣ ∑ a, pencil A B i a * h a
    have hu' : U ∘ Fin.succ = u := by ext; simp [U]
    have hdet := hmax U w
    rw [Matrix.det_succ_row_zero] at hdet
    unfold h
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    convert hdet using 1
    apply sum_congr rfl
    intro l _
    rw [Matrix.submatrix_submatrix, hu']
    change pencil A B i (w l) * r l = (-1) ^ l.val * pencil A B i (w l) * _
    unfold r
    ring

theorem pencil_minor [Fintype I] {A B : I → Fin t → K[X]} {e : I → ℕ}
    (hAdeg : ∀ i j, (A i j).natDegree ≤ e i)
    (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    (hA : LinearIndependent K[X] (fun j i => A i j)) :
    ∃ u : Fin t → I, ((pencil A B).submatrix u id).det ≠ 0 := by
  classical
  by_contra! hz
  obtain ⟨h, ⟨j, hj⟩, _, _, hk⟩ := shortKernel_of_minors (F := 0)
    (le_refl _) hAdeg hBdeg (by simp) (fun u => by rw [hz])
  have hj' : h j ≠ 0 := fun h' => hj (by rw [h'])
  let s := univ.filter fun a => h a ≠ 0
  obtain ⟨l, hl, hmax⟩ := exists_max_image s (fun a => (h a).natDegree)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj'⟩⟩
  let m := (h l).natDegree
  have htop (a) : (h a).coeff (m+1) = 0 := by
    by_cases h' : h a = 0
    · rw [h', coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le
      (hmax a (mem_filter.mpr ⟨mem_univ _, h'⟩)))
  have hh : ∑ a, (h a).coeff m • (fun i => A i a) = 0 := by
    funext i
    have hv := congrArg (fun P : K[X][Y] => P.coeff (m+1)) (zero_dvd_iff.mp (hk i))
    simp only [finsetSum_coeff, sub_mul, coeff_sub, mul_assoc, coeff_C_mul, htop, mul_zero,
      coeff_X_mul, zero_sub, sum_neg_distrib, coeff_zero, neg_eq_zero] at hv
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [mul_comm] using hv
  have heq := Fintype.linearIndependent_iff.mp hA _ hh l
  exact (leadingCoeff_ne_zero.mpr (mem_filter.mp hl).2) heq

theorem indep_minor [Fintype I] {A : I → Fin t → K[X]} {e : I → ℕ}
    (hAdeg : ∀ i j, (A i j).natDegree ≤ e i)
    (hA : LinearIndependent K[X] (fun j i => A i j)) :
    ∃ u : Fin t → I, (Matrix.of fun i j => A (u i) j).det ≠ 0 := by
  obtain ⟨u, hu⟩ := pencil_minor (B := fun _ _ => 0) hAdeg (by simp) hA
  refine ⟨u, fun h => hu ?_⟩
  let M := Matrix.of fun i j => A (u i) j
  have he : ((pencil A (fun _ _ => 0)).submatrix u id) =
      (-(Y : K[X][Y])) • C.mapMatrix M := by
    ext i j : 1
    simp [pencil, M]
    ring
  rw [he, Matrix.det_smul, ← RingHom.map_det, show M.det = 0 from h, map_zero, mul_zero]

lemma det_zero_of_kernel {R : Type*} [CommRing R] [IsDomain R]
    {M : Matrix (Fin t) (Fin t) R} {w : Fin t → R}
    (hw : w ≠ 0) (he : ∀ i, ∑ j, M i j * w j = 0) : M.det = 0 := by
  by_contra hn
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero hn
  apply hw
  have h : ∑ j, w j • (fun i => M i j) = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [mul_comm] using he i
  exact funext (Fintype.linearIndependent_iff.mp hi w h)

lemma permRows {R : Type*} [CommRing R] (M : Matrix (Fin t) (Fin t) R)
    (u : Fin t → Fin t) : M.det ∣ (M.submatrix u id).det := by
  by_cases hz : (M.submatrix u id).det = 0
  · rw [hz]; exact dvd_zero _
  let σ := Equiv.ofBijective _ (minor_row hz).bijective_of_finite
  change M.det ∣ (M.submatrix σ id).det
  rw [Matrix.det_permute]
  exact dvd_mul_left _ _

end Matrices

end PaleyClass.Pencil

end

noncomputable section

namespace PaleyClass.Pencil

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

section Counts

variable {I ι : Type*} [Fintype ι] [DecidableEq K]
  {t H c : ℕ} {x y : ι → K}

lemma factorCard [Fintype I] (hc : 1 ≤ c)
    (hx : Function.Injective x) (hy : Function.Injective y)
    {A B : I → Fin t → K[X]} {e : I → ℕ}
    (hsum : ∑ i, e i ≤ H) (hAdeg : ∀ i j, (A i j).natDegree ≤ e i)
    (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    {d : ℕ}
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ d → shortKernel A B H F →
      (univ.filter (fun i => F.evalEval (x i) (y i) = 0)).card ≤ xdeg F + c * F.natDegree)
    {G : K[X][Y]} (hG : G ≠ 0) (hgy : G.natDegree ≤ d)
    (hm : ∀ u : Fin t → I, G ∣ ((pencil A B).submatrix u id).det) :
    (PaleyRows.rowZeros univ x y G).card ≤ xdeg G + c * G.natDegree := by
  rw [← one_mul (xdeg G)]
  apply PaleyRows.card_rowZeros hG
  intro F hF hd
  rw [one_mul]
  by_cases hv : F.natDegree = 0
  · exact (PaleyRows.card_rowZeros_x hx.injOn hF.ne_zero hv).trans (Nat.le_add_right _ _)
  by_cases hu : xdeg F = 0
  · have h := PaleyRows.card_rowZeros_y (x := x) (S := univ) hy.injOn hF.ne_zero hu
    have hv' := Nat.mul_le_mul_right F.natDegree hc
    rw [one_mul] at hv'
    exact h.trans (hv'.trans (Nat.le_add_left _ _))
  have hs := shortKernel_of_minors hsum hAdeg hBdeg (mt isUnit_iff_dvd_one.mpr hF.not_isUnit)
    (fun u => dvd_trans hd (hm u))
  have he := hfactor F hF (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv)
    ((natDegree_le_of_dvd hd hG).trans hgy) hs
  have he' : PaleyRows.rowZeros univ x y F =
      (univ.filter (fun i => F.evalEval (x i) (y i) = 0)) := by
    ext
    rw [PaleyRows.mem_rowZeros, mem_filter]
  rw [he']
  exact he

omit [DecidableEq K] [Fintype ι] in
lemma minor_mark {A B : I → Fin t → K[X]}
    {a b : K} (h : ∃ w : Fin t → K, w ≠ 0 ∧ ∀ i, ∑ j,
        ((B i j).eval a - b * (A i j).eval a) * w j = 0) (u : Fin t → I) :
    ((pencil A B).submatrix u id).det.evalEval a b = 0 := by
  obtain ⟨w, hw, he⟩ := h
  change evalEvalRingHom a b ((pencil A B).submatrix u id).det = 0
  rw [RingHom.map_det]
  apply det_zero_of_kernel hw
  intro i
  change ∑ j, (C (B (u i) j) - Y * C (A (u i) j)).evalEval a b * w j = 0
  simp only [evalEval_sub, evalEval_mul, evalEval_X, evalEval_C]
  exact he (u i)

end Counts

end PaleyClass.Pencil

namespace PaleyClass

open Pencil Polynomial Polynomial.Bivariate Finset PaleyCurve

theorem pencil₀ {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    {x y : ι → K} {t H c : ℕ}
    (hc : 1 ≤ c) (_ht : 0 < t) (hx : Function.Injective x) (hy : Function.Injective y)
    {A B : Fin t → Fin t → K[X]} {e : Fin t → ℕ}
    (hsum : ∑ i, e i ≤ H) (hAdeg : ∀ i j, (A i j).natDegree ≤ e i)
    (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    (hA : LinearIndependent K[X] (fun j i => A i j))
    (_hAB : LinearIndependent K[X] (fun i => (A i, B i)))
    (hmarks : ∀ z, ∃ w : Fin t → K, w ≠ 0 ∧ ∀ i, ∑ j,
        ((B i j).eval (x z) - y z * (A i j).eval (x z)) * w j = 0)
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ t → shortKernel A B H F →
      (univ.filter (fun i => F.evalEval (x i) (y i) = 0)).card ≤ xdeg F + c * F.natDegree) :
    Fintype.card ι ≤ H + c*t := by
  obtain ⟨u, hu⟩ := pencil_minor hAdeg hBdeg hA
  have hn : (pencil A B).det ≠ 0 := by
    intro h
    exact hu (zero_dvd_iff.mp (h ▸ permRows (pencil A B) u))
  have hx' := (det_xdeg _ e (pencil_x hAdeg hBdeg)).trans hsum
  have hy' : (pencil A B).det.natDegree ≤ t := minor_y A B id id
  have hcard := factorCard hc hx hy hsum hAdeg hBdeg hfactor hn hy' (permRows (pencil A B))
  have hall : PaleyRows.rowZeros univ x y (pencil A B).det = univ := by
    apply eq_univ_of_forall
    intro z
    exact PaleyRows.mem_rowZeros.mpr ⟨mem_univ _, minor_mark (hmarks z) id⟩
  rw [hall, card_univ] at hcard
  exact hcard.trans (Nat.add_le_add hx' (Nat.mul_le_mul_left _ hy'))

end PaleyClass

end

noncomputable section

namespace PaleyClass.Pencil

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

section Cofactor

variable {R : Type*} [CommRing R] {t : ℕ}

def cofactor (M : Matrix (Fin (t+1)) (Fin t) R) (i : Fin (t+1)) :=
  (-1 : R) ^ i.val * (M.submatrix i.succAbove id).det

def prependCol (M : Matrix (Fin (t+1)) (Fin t) R) (v : Fin (t+1) → R) :
    Matrix (Fin (t+1)) (Fin (t+1)) R :=
  Matrix.of fun i => Fin.cons (v i) (M i)

lemma prepend_det (M : Matrix (Fin (t+1)) (Fin t) R) (v : Fin (t+1) → R) :
    (prependCol M v).det = ∑ i, cofactor M i * v i := by
  rw [Matrix.det_succ_column_zero]
  apply sum_congr rfl
  intro i _
  have h : (prependCol M v).submatrix i.succAbove Fin.succ = M.submatrix i.succAbove id := by
    ext a b
    simp [prependCol]
  rw [h, cofactor]
  change (-1 : R) ^ i.val * v i * _ = _
  ring

def isKernel (M : Matrix (Fin (t+1)) (Fin t) R) (w : Fin (t+1) → R) : Prop :=
  ∀ j, ∑ i, w i * M i j = 0

lemma cofactor_kernel (M : Matrix (Fin (t+1)) (Fin t) R) : isKernel M (cofactor M) := by
  intro j
  rw [← prepend_det M (fun i => M i j)]
  apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j)
  intro i
  simp [prependCol]

lemma cofactor_single (M : Matrix (Fin (t+1)) (Fin t) R) (j : Fin (t+1)) :
    (prependCol M (Pi.single j 1)).det = cofactor M j := by
  rw [prepend_det]
  simp [Pi.single_apply]

omit [CommRing R] in
lemma prepend_update (M : Matrix (Fin (t+1)) (Fin t) R) (u v : Fin (t+1) → R) :
    (prependCol M u).updateCol 0 v = prependCol M v := by
  ext i j
  cases j using Fin.cases <;> simp [prependCol]

/-- Cramer's rule on the matrix with one coordinate column adjoined. -/
lemma cofactor_relation (M : Matrix (Fin (t+1)) (Fin t) R)
    {w : Fin (t+1) → R} (hw : isKernel M w) (i j : Fin (t+1)) :
    cofactor M i * w j = cofactor M j * w i := by
  let N := prependCol M (Pi.single i 1)
  let v : Fin (t+1) → R := Pi.single j 1
  have hwN : Matrix.vecMul w N = Pi.single 0 (w i) := by
    funext a
    cases a using Fin.cases with
    | zero => simp [Matrix.vecMul, dotProduct, N, prependCol, Pi.single_apply]
    | succ l =>
      simpa [Matrix.vecMul, dotProduct, N, prependCol] using hw l
  have he := Matrix.dotProduct_mulVec w N (N.cramer v)
  rw [Matrix.mulVec_cramer, hwN] at he
  simp only [N, v, cofactor_single, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte, Matrix.cramer_apply, prepend_update] at he
  simpa only [mul_comm] using he

lemma all_minors_of_cofactor {M : Matrix (Fin (t+1)) (Fin t) R}
    {G : R} (hd : ∀ i, G ∣ cofactor M i) (u : Fin t → Fin (t+1)) :
    G ∣ (M.submatrix u id).det := by
  obtain ⟨i, hi⟩ := missingCol u (Nat.lt_succ_self _)
  choose v hv using fun l => Fin.exists_succAbove_eq_iff.mpr (hi l)
  have he : i.succAbove ∘ v = u := funext hv
  have h := dvd_mul_of_dvd_right (hd i) ((-1 : R) ^ i.val)
  rw [cofactor, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at h
  rw [← he]
  exact dvd_trans h (permRows (M.submatrix i.succAbove id) v)

theorem primitive_cofactor [IsDomain R] [NormalizedGCDMonoid R]
    {M : Matrix (Fin (t+1)) (Fin t) R}
    (hn : ∃ u : Fin t → Fin (t+1), (M.submatrix u id).det ≠ 0) :
    ∃ (G : R) (q : Fin (t+1) → R), G ≠ 0 ∧ (∃ i, q i ≠ 0) ∧ isKernel M q ∧
      (∀ i, cofactor M i = G * q i) ∧ (∀ u : Fin t → Fin (t+1), G ∣ (M.submatrix u id).det) ∧
      ∀ w, isKernel M w → ∀ i, q i ∣ w i := by
  classical
  obtain ⟨u, hu⟩ := hn
  let G := univ.gcd (cofactor M)
  have hd (i) : G ∣ cofactor M i := Finset.gcd_dvd (mem_univ _)
  have hall := all_minors_of_cofactor hd
  have hG : G ≠ 0 := by
    intro hz
    have h := hall u
    rw [hz, zero_dvd_iff] at h
    exact hu h
  choose q hq using hd
  refine ⟨G, q, hG, ?_, ?_, hq, hall, ?_⟩
  · by_contra! hh
    apply hu
    rw [← zero_dvd_iff]
    exact all_minors_of_cofactor (fun i => by rw [hq, hh, mul_zero]) u
  · intro j
    apply mul_left_cancel₀ hG
    simp only [Finset.mul_sum, ← mul_assoc, ← hq, mul_zero]
    exact cofactor_kernel M j
  · intro w hw i
    have hh : cofactor M i ∣ univ.gcd (fun j => cofactor M j * w i) := by
      apply Finset.dvd_gcd
      intro j _
      rw [← cofactor_relation M hw i j]
      exact dvd_mul_right _ _
    have he : cofactor M i ∣ G * w i :=
      (Finset.gcd_mul_right' _ _ (w i)).dvd_iff_dvd_right.mp hh
    rw [hq, mul_dvd_mul_iff_left hG] at he
    exact he

end Cofactor


end PaleyClass.Pencil

end

noncomputable section

namespace PaleyClass.Pencil

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

section Tails

variable {R : Type*} [CommRing R] {d : ℕ}

def tail : ℕ → R[X] → R[X]
  | 0, P => P
  | n+1, P => (tail n P).divX

lemma tail_coeff (n k : ℕ) (P : R[X]) :
    (tail n P).coeff k = P.coeff (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [tail, coeff_divX, ih]
    congr 1
    omega

def weighted (a : Fin d → R) (P : R[X]) :=
  ∑ n, C (a n) * tail (n.val + 1) P

lemma weighted_coeff (a : Fin d → R) (P : R[X]) (k : ℕ) :
    (weighted a P).coeff k = ∑ n, a n * P.coeff (k + n.val + 1) := by
  simp only [weighted, finsetSum_coeff, coeff_C_mul, tail_coeff, add_assoc]

lemma weighted_X (a : Fin d → R) (P : R[X])
    (h : ∑ n, a n * P.coeff n.val = 0) :
    weighted a (X * P) = X * weighted a P := by
  ext k
  cases k with
  | zero =>
    simpa only [weighted_coeff, coeff_X_mul, zero_add, coeff_X_mul_zero] using h
  | succ k =>
    rw [weighted_coeff, coeff_X_mul, weighted_coeff]
    apply sum_congr rfl
    intro n _
    rw [coeff_X_mul, show k + 1 + n.val = k + n.val + 1 by omega]

lemma weighted_zero_of_dvd [IsDomain R] {P : R[X]} (hd : P.natDegree = d)
    (a : Fin d → R) (hv : P ∣ weighted a P) : weighted a P = 0 := by
  by_contra hn
  have h := natDegree_le_of_dvd hv hn
  apply leadingCoeff_ne_zero.mpr hn
  rw [leadingCoeff, weighted_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < (weighted a P).natDegree +
    i.val + 1 by omega), mul_zero]

lemma weighted_inj [IsDomain R] {P : R[X]} (hp : P ≠ 0) (hd : P.natDegree = d)
    (a : Fin d → R) (hv : weighted a P = 0) : ∀ i, a i = 0 := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h := congrArg (fun Q : R[X] => Q.coeff (d-1-i.val)) hv
    simp only [weighted_coeff, coeff_zero] at h
    rw [sum_eq_single i] at h
    · rw [show d-1-i.val+i.val+1 = P.natDegree by omega] at h
      exact (mul_eq_zero.mp h).resolve_right (leadingCoeff_ne_zero.mpr hp)
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j hlt, zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < d-1-i.val+j.val+1 by omega),
          mul_zero]
    · simp

end Tails

section Projection

variable {t d : ℕ}

def projection (A : Fin (t+1) → Fin t → K[X]) (q : Fin (t+1) → K[X][Y]) (j : Fin t) :=
  ∑ i, C (A i j) * q i

lemma coeff_projection (A : Fin (t+1) → Fin t → K[X])
    (q : Fin (t+1) → K[X][Y]) (j : Fin t) (k : ℕ) :
    (projection A q j).coeff k = ∑ i, A i j * (q i).coeff k := by
  simp only [projection, finsetSum_coeff, coeff_C_mul]

lemma projection_weighted (A : Fin (t+1) → Fin t → K[X])
    (q : Fin (t+1) → K[X][Y]) (j : Fin t) (a : Fin d → K[X]) :
    projection A (fun i => weighted a (q i)) j = weighted a (projection A q j) := by
  ext k : 2
  simp only [coeff_projection, weighted_coeff, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro i _
  ring

lemma kernel_iff (A B : Fin (t+1) → Fin t → K[X]) (q : Fin (t+1) → K[X][Y]) :
    isKernel (pencil A B) q ↔ ∀ j, projection B q j = Y * projection A q j := by
  unfold isKernel
  apply forall_congr'
  intro j
  conv_rhs => rw [← sub_eq_zero, projection, projection, Finset.mul_sum, ← sum_sub_distrib]
  apply iff_of_eq
  apply congrArg (fun P : K[X][Y] => P = 0)
  apply sum_congr rfl
  intro i _
  rw [pencil, Matrix.of_apply]
  ring

/-- The projected coefficients of a primitive left kernel vector are
independent. A relation would yield a shorter vector by linear combinations
of successive polynomial tails. -/
theorem independent_coefficients {A B : Fin (t+1) → Fin t → K[X]}
    {q : Fin (t+1) → K[X][Y]}
    (hk : isKernel (pencil A B) q)
    (hmin : ∀ w, isKernel (pencil A B) w → ∀ i, q i ∣ w i)
    {i : Fin (t+1)} (hn : q i ≠ 0) (hd : (q i).natDegree = d) :
    LinearIndependent K[X]
      (fun n : Fin d => fun j => (projection A q j).coeff n.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  have hrel (j : Fin t) : ∑ n, a n * (projection A q j).coeff n.val = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun ha j
  have hs : isKernel (pencil A B) (fun l => weighted a (q l)) := by
    rw [kernel_iff]
    intro j
    rw [projection_weighted, projection_weighted, (kernel_iff A B q).mp hk j,
      weighted_X _ _ (hrel j)]
  have hi := hmin _ hs i
  exact weighted_inj hn hd a (weighted_zero_of_dvd hd a hi)

lemma projection_high {A B : Fin (t+1) → Fin t → K[X]}
    {q : Fin (t+1) → K[X][Y]} (hk : isKernel (pencil A B) q)
    (hdeg : ∀ i, (q i).natDegree ≤ d) (j : Fin t) (k : ℕ) (hdk : d ≤ k) :
    (projection A q j).coeff k = 0 := by
  rw [← coeff_X_mul, ← (kernel_iff A B q).mp hk, coeff_projection]
  apply sum_eq_zero
  intro i _
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ((hdeg i).trans hdk)), mul_zero]

lemma positive_degree {A B : Fin (t+1) → Fin t → K[X]}
    (hAB : LinearIndependent K[X] (fun i => (A i, B i)))
    {q : Fin (t+1) → K[X][Y]} (hk : isKernel (pencil A B) q)
    (hdeg : ∀ i, (q i).natDegree ≤ d) (hn : ∃ i, q i ≠ 0) : 0 < d := by
  by_contra! h
  have hsum : ∑ i, (q i).coeff 0 • (A i, B i) = 0 := by
    apply Prod.ext
    · funext j
      have he := projection_high hk hdeg j 0 h
      rw [coeff_projection] at he
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Prod.fst_zero, Pi.zero_apply]
      simpa only [mul_comm] using he
    · funext j
      have he : (projection B q j).coeff 0 = 0 := by
        rw [(kernel_iff A B q).mp hk, coeff_X_mul_zero]
      rw [coeff_projection] at he
      simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Prod.snd_zero, Pi.zero_apply]
      simpa only [mul_comm] using he
  obtain ⟨i,hi⟩ := hn
  have hv := Fintype.linearIndependent_iff.mp hAB _ hsum i
  exact (leadingCoeff_ne_zero.mpr hi) (by rw [leadingCoeff,
    Nat.eq_zero_of_le_zero ((hdeg i).trans h)]; exact hv)

end Projection

end PaleyClass.Pencil

end

noncomputable section

namespace PaleyClass.Pencil

open Polynomial Polynomial.Bivariate Finset PaleyCurve

variable {K : Type*} [Field K]

variable {t d H : ℕ}

lemma projection_bound {A B : Fin (t+1) → Fin t → K[X]}
    {e : Fin (t+1) → ℕ}
    (hsum : ∑ i, e i ≤ H)
    (hA : ∀ i j, (A i j).natDegree ≤ e i)
    (hB : ∀ i j, (B i j).natDegree ≤ e i)
    {G : K[X][Y]} (hG : G ≠ 0) {q : Fin (t+1) → K[X][Y]}
    (hq : ∀ i, cofactor (pencil A B) i = G * q i)
    (j : Fin t) : xdeg (projection A q j) ≤ H - xdeg G := by
  by_cases hp : projection A q j = 0
  · simp [hp, xdeg]
  let M := prependCol (pencil A B) (fun i => C (A i j))
  have he : G * projection A q j = M.det := by
    rw [show M = prependCol _ _ from rfl, prepend_det, projection, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hq]
    ring
  have hdet : xdeg M.det ≤ H := by
    apply le_trans _ hsum
    apply det_xdeg
    intro i k
    cases k using Fin.cases with
    | zero =>
      change xdeg (C (A i j)) ≤ _
      rw [xdeg, swap_C]
      exact natDegree_map_le.trans (hA _ _)
    | succ k => exact pencil_x hA hB i k
  rw [← he, xdeg, map_mul, natDegree_mul (by simpa using hG) (by simpa using hp), add_comm] at hdet
  exact Nat.le_sub_of_add_le hdet

lemma projection_degree {A B : Fin (t+1) → Fin t → K[X]}
    {q : Fin (t+1) → K[X][Y]} (hk : isKernel (pencil A B) q)
    (hdeg : ∀ i, (q i).natDegree ≤ d) (hd : 0 < d) (j : Fin t) :
    (projection A q j).natDegree < d := by
  by_cases hv : projection A q j = 0
  · rwa [hv, natDegree_zero]
  by_contra! hh
  exact (leadingCoeff_ne_zero.mpr hv) (projection_high hk hdeg j _ hh)

lemma projected_eval (P : K[X][Y]) (hd : P.natDegree < d) (a b : K) :
    ∑ i : Fin d, (P.coeff i.val).eval a * b^i.val = P.evalEval a b := by
  change _ = eval a (P.eval (C b))
  rw [eval_eq_sum_range' hd, eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_C]
  rw [Finset.sum_range]

lemma projection_mark {A B : Fin (t+1) → Fin t → K[X]}
    {G : K[X][Y]} {q : Fin (t+1) → K[X][Y]}
    (hq : ∀ i, cofactor (pencil A B) i = G * q i)
    {a b : K} (hg : G.evalEval a b ≠ 0)
    (hm : ∀ u : Fin t → Fin (t+1), ((pencil A B).submatrix u id).det.evalEval a b = 0)
    (j : Fin t) : (projection A q j).evalEval a b = 0 := by
  change evalEvalRingHom a b (projection A q j) = 0
  rw [projection, map_sum]
  apply sum_eq_zero
  intro i _
  have hh : (q i).evalEval a b = 0 := by
    apply (mul_eq_zero.mp (show G.evalEval a b * (q i).evalEval a b = 0 by
      rw [← evalEval_mul, ← hq, cofactor, evalEval_mul, hm, mul_zero])).resolve_left hg
  rw [map_mul, show evalEvalRingHom a b (q i) = 0 from hh, mul_zero]

/-- A nonzero coefficient minor bounds the number of marks where all
entries vanish, as long as their coefficients remain independent. -/
theorem coefficient_bound {ι : Type*} {s : Finset ι} {x y : ι → K}
    (hx : Function.Injective x) (hd : 0 < d)
    (P : Fin t → K[X][Y]) (hb : ∀ j, xdeg (P j) ≤ H)
    (hp : ∀ j, (P j).natDegree < d)
    (hi : LinearIndependent K[X] (fun n : Fin d => fun j => (P j).coeff n.val))
    (he : ∀ i ∈ s, ∀ j, (P j).evalEval (x i) (y i) = 0) :
    s.card ≤ d * H := by
  classical
  let A (j : Fin t) (n : Fin d) := (P j).coeff n.val
  have hdeg (j : Fin t) (n : Fin d) : (A j n).natDegree ≤ H :=
    (coeff_bound (P j) n.val).trans (hb j)
  obtain ⟨u, hu⟩ := indep_minor (e := fun _ => H) hdeg hi
  let M := Matrix.of fun i j => A (u i) j
  have hM : M.det.natDegree ≤ d * H := by
    have hh := det_degree M (fun _ => H) (fun i j => hdeg (u i) j)
    simpa using hh
  by_contra! hg
  apply hu
  change M.det = 0
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (hx.injOn (s := ↑s)).injective
  · intro z
    let a := x z.val
    let b := y z.val
    change evalRingHom a M.det = 0
    rw [RingHom.map_det]
    apply det_zero_of_kernel (w := fun n => b^n.val)
    · intro hz
      have h := congrFun hz ⟨0,hd⟩
      simp at h
    · intro j
      change ∑ n : Fin d, ((P (u j)).coeff n.val).eval a * b^n.val = 0
      exact (projected_eval _ (hp (u j)) _ _).trans (he z.val z.property (u j))
  · simpa using hM.trans_lt hg


end PaleyClass.Pencil

end

noncomputable section

namespace PaleyClass

open Pencil Polynomial Polynomial.Bivariate Finset PaleyCurve

private lemma pencilOne_arithmetic {t d c H u v : ℕ}
    (hd : 0 < d) (hu : u ≤ H) (hv : v + d ≤ t) :
    d * (H - u) + (u + c * v) ≤ max (t * H) (H + c * (t-1)) := by
  have h₁ : d * (H-u) + u ≤ d * H := by
    have h₂ : u ≤ d*u := Nat.le_mul_of_pos_left _ hd
    have h₃ : d * H = d * (H-u) + d*u := by rw [← Nat.mul_add, Nat.sub_add_cancel hu]
    omega
  rw [← add_assoc]
  apply (Nat.add_le_add_right h₁ _).trans
  rcases le_total c H with hc | hc
  · apply le_max_of_le_left
    calc
      _ ≤ d * H + H * v := Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
      _ = (v + d) * H := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hv
  · apply le_max_of_le_right
    have h' := Nat.mul_le_mul_left (d - 1) hc
    have hh : d * H = H + (d - 1) * H := by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hd)]
    rw [hh, add_assoc]
    apply Nat.add_le_add_left
    calc
      _ ≤ (d - 1) * c + c * v := Nat.add_le_add_right h' _
      _ = c * (d - 1 + v) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
private lemma xdeg_le_divisor {K : Type*} [Field K] {P Q : K[X][Y]}
    (hd : P ∣ Q) (hn : Q ≠ 0) : xdeg P ≤ xdeg Q := by
  obtain ⟨T, rfl⟩ := hd
  obtain ⟨hp, ht⟩ := mul_ne_zero_iff.mp hn
  have hh : xdeg (P * T) = xdeg P + xdeg T := PaleyRows.xdeg_mul hp ht
  rw [hh]
  exact Nat.le_add_right _ _

private lemma primitive_pencil {K : Type*} [Field K] {t : ℕ}
    {A B : Fin (t+1) → Fin t → K[X]}
    (hm : ∃ u : Fin t → Fin (t+1), ((pencil A B).submatrix u id).det ≠ 0) :
    ∃ (G : K[X][Y]) (q : Fin (t+1) → K[X][Y]), G ≠ 0 ∧ (∃ i, q i ≠ 0) ∧
      isKernel (pencil A B) q ∧ (∀ i, cofactor (pencil A B) i = G * q i) ∧
      (∀ u : Fin t → Fin (t+1), G ∣ ((pencil A B).submatrix u id).det) ∧
      ∀ w, isKernel (pencil A B) w → ∀ i, q i ∣ w i := by
  classical
  exact primitive_cofactor hm

theorem pencil₁_sharp {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    {x y : ι → K} {t H c : ℕ}
    (hc : 1 ≤ c) (_ht : 0 < t) (hx : Function.Injective x) (hy : Function.Injective y)
    {A B : Fin (t+1) → Fin t → K[X]} {e : Fin (t+1) → ℕ}
    (hsum : ∑ i, e i ≤ H) (hAdeg : ∀ i j, (A i j).natDegree ≤ e i)
    (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    (hA : LinearIndependent K[X] (fun j i => A i j))
    (hAB : LinearIndependent K[X] (fun i => (A i, B i)))
    (hmarks : ∀ z, ∃ w : Fin t → K, w ≠ 0 ∧ ∀ i, ∑ j,
        ((B i j).eval (x z) - y z * (A i j).eval (x z)) * w j = 0)
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ t-1 → shortKernel A B H F →
      (univ.filter (fun i => F.evalEval (x i) (y i) = 0)).card ≤ xdeg F + c * F.natDegree) :
    Fintype.card ι ≤ max (t*H) (H + c*(t-1)) := by
  classical
  have hm := pencil_minor hAdeg hBdeg hA
  obtain ⟨G, q, hG, hq, hk, hco, hall, hmin⟩ := primitive_pencil hm
  obtain ⟨j, hj⟩ := hq
  let s := univ.filter fun i => q i ≠ 0
  obtain ⟨l, hl, hmax⟩ := exists_max_image s (fun i => (q i).natDegree)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hn : q l ≠ 0 := (mem_filter.mp hl).2
  let d := (q l).natDegree
  have hdeg (i) : (q i).natDegree ≤ d := by
    by_cases h : q i = 0
    · simp [h]
    exact hmax i (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hd : 0 < d := positive_degree hAB hk hdeg ⟨j, hj⟩
  have hgy : G.natDegree + d ≤ t := by
    rw [show d = (q l).natDegree from rfl, ← natDegree_mul hG hn, ← hco, cofactor]
    have hs : ((-1 : K[X][Y]) ^ l.val).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_pow_le.trans (by simp))
    apply natDegree_mul_le.trans
    rw [hs, zero_add]
    exact minor_y A B _ _
  have hgx : xdeg G ≤ H := by
    obtain ⟨u, hu⟩ := hm
    apply le_trans _ (minor_x hsum hAdeg hBdeg (minor_row hu) id)
    exact xdeg_le_divisor (hall u) hu
  have hin := factorCard hc hx hy hsum hAdeg hBdeg hfactor hG (by omega) hall
  let Z := PaleyRows.rowZeros univ x y G
  have hout : (univ \ Z).card ≤ d * (H - xdeg G) := by
    apply coefficient_bound (y := y) hx hd (projection A q)
      (projection_bound hsum hAdeg hBdeg hG hco)
      (projection_degree hk hdeg hd) (independent_coefficients hk hmin hn rfl)
    intro i hi
    have hh : G.evalEval (x i) (y i) ≠ 0 := fun hz =>
      (mem_sdiff.mp hi).2 (PaleyRows.mem_rowZeros.mpr ⟨mem_univ _, hz⟩)
    exact projection_mark hco hh (minor_mark (hmarks i))
  rw [← card_univ, ← card_sdiff_add_card_eq_card (subset_univ Z)]
  exact (Nat.add_le_add hout hin).trans (pencilOne_arithmetic hd hgx hgy)

theorem pencil₁ {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι]
    {x y : ι → K} {t H c : ℕ}
    (hc : 1 ≤ c) (ht : 0 < t) (hx : Function.Injective x) (hy : Function.Injective y)
    {A B : Fin (t+1) → Fin t → K[X]} {e : Fin (t+1) → ℕ}
    (hsum : ∑ i, e i ≤ H) (hAdeg : ∀ i j, (A i j).natDegree ≤ e i)
    (hBdeg : ∀ i j, (B i j).natDegree ≤ e i)
    (hA : LinearIndependent K[X] (fun j i => A i j))
    (hAB : LinearIndependent K[X] (fun i => (A i, B i)))
    (hmarks : ∀ z, ∃ w : Fin t → K, w ≠ 0 ∧ ∀ i, ∑ j,
        ((B i j).eval (x z) - y z * (A i j).eval (x z)) * w j = 0)
    (hfactor : ∀ F : K[X][Y], Irreducible F → 0 < xdeg F → 0 < F.natDegree →
      F.natDegree ≤ t-1 → shortKernel A B H F →
      (univ.filter (fun i => F.evalEval (x i) (y i) = 0)).card ≤ xdeg F + c * F.natDegree) :
    Fintype.card ι ≤ max (t*H) (c*t) := by
  apply (pencil₁_sharp hc ht hx hy hsum hAdeg hBdeg hA hAB hmarks hfactor).trans
  apply max_le (le_max_left _ _)
  rcases le_total c H with hh | hh
  · apply le_max_of_le_left
    have h := Nat.mul_le_mul_right (t-1) hh
    have h' : H + H*(t-1) = t*H := by
      rw [mul_comm H, Nat.sub_mul, one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ ht)]
    exact (Nat.add_le_add_left h H).trans h'.le
  · apply le_max_of_le_right
    have h' : c + c*(t-1) = c*t := by
      rw [Nat.mul_sub, mul_one, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ ht)]
    exact (Nat.add_le_add_right hh _).trans h'.le

end PaleyClass

end
