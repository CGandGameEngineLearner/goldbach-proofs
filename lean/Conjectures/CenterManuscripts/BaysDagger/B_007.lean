import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_002
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_002
import Conjectures.CenterManuscripts.BaysDagger.B_002

section BaysSec_71




 


















































































 
public section

namespace exteriorPower

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}


 
private theorem bp71_det_submatrix_eq_zero_or_eq_or_eq_neg (X : Fin k → (ι → R)) (f : Fin k → ι) :
    (Matrix.of fun i j ↦ X i (f j)).det = 0 ∨
      ∃ s : Set.powersetCard ι k, (Matrix.of fun i j ↦ X i (f j)).det = plucker k X s ∨
        (Matrix.of fun i j ↦ X i (f j)).det = -plucker k X s := by
  classical
  by_cases hf : Function.Injective f
  · right
    have hcard : (Finset.image f Finset.univ).card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    set s : Set.powersetCard ι k := ⟨Finset.image f Finset.univ, by simpa using hcard⟩ with hs
    have hmem (i : Fin k) : f i ∈ (s : Finset ι) := by simp [hs]
    let e : Fin k ≃ (s : Finset ι) :=
      Equiv.ofBijective (fun i ↦ ⟨f i, hmem i⟩)
        ⟨fun i j hij ↦ hf (congrArg Subtype.val hij), by
          rintro ⟨x, hx⟩
          simp only [hs, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨i, hi⟩ := hx
          exact ⟨i, by simp [hi]⟩⟩
    set σ : Equiv.Perm (Fin k) :=
      e.trans (Set.powersetCard.orderIsoOfFin s).symm.toEquiv with hσ
    refine ⟨s, ?_⟩
    have hcoe (j : Fin k) : Set.powersetCard.ofFinEmbEquiv.symm s j
        = ((Set.powersetCard.orderIsoOfFin s j : (s : Finset ι)) : ι) := rfl
    have hfσ (j : Fin k) : Set.powersetCard.ofFinEmbEquiv.symm s (σ j) = f j := by
      rw [hcoe, hσ]
      simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, OrderIso.apply_symm_apply, e]
      rfl
    have hsub : (Matrix.of fun i j ↦ X i (f j)) =
        (Matrix.of fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s j)).submatrix id σ := by
      ext i j
      simp [hfσ j]
    rw [hsub, Matrix.det_permute', ← plucker_apply]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  · left
    rw [Function.not_injective_iff] at hf
    obtain ⟨i, j, hfij, hij⟩ := hf
    exact Matrix.det_zero_of_column_eq hij fun l ↦ by simp [hfij]


 
theorem plucker_mul (g : Matrix (Fin k) (Fin k) R) (X : Fin k → (ι → R)) :
    plucker k (fun i ↦ (g * Matrix.of X) i) = g.det • plucker k X := by
  funext s
  rw [plucker_apply, Pi.smul_apply, smul_eq_mul, plucker_apply, ← Matrix.det_mul]
  congr 1

variable {p q : ℕ}






 
theorem plucker_append_mul (g : Matrix (Fin p) (Fin p) R) (h : Matrix (Fin q) (Fin q) R)
    (x : Matrix (Fin q) (Fin p) R) (A : Fin p → (ι → R)) (B : Fin q → (ι → R)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i)
        (fun i ↦ (x * Matrix.of A + h * Matrix.of B) i))
      = (g.det * h.det) • plucker (p + q) (Fin.append A B) := by
  classical
  set G : Matrix (Fin (p + q)) (Fin (p + q)) R :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 x h) with hG
  have hdet : G.det = g.det * h.det := by
    rw [hG, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  have hentry (i : Fin (p + q)) (j : ι) : (G * Matrix.of (Fin.append A B)) i j
      = (∑ a, Matrix.fromBlocks g 0 x h (finSumFinEquiv.symm i) (Sum.inl a) * A a j) +
        ∑ b, Matrix.fromBlocks g 0 x h (finSumFinEquiv.symm i) (Sum.inr b) * B b j := by
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp [hG]
  have hfam : Fin.append (fun i ↦ (g * Matrix.of A) i)
      (fun i ↦ (x * Matrix.of A + h * Matrix.of B) i)
      = fun i ↦ (G * Matrix.of (Fin.append A B)) i := by
    funext i j
    induction i using Fin.addCases with
    | left a => rw [Fin.append_left, hentry]; simp [Matrix.mul_apply]
    | right b =>
        rw [Fin.append_right, hentry]
        simp [Matrix.mul_apply, Matrix.add_apply]
  rw [hfam, plucker_mul, hdet]

variable {K : Type*} [Field K]



 
theorem apply_det_le_iSup_plucker (v : AbsoluteValue K ℝ) (X : Fin k → (ι → K)) (f : Fin k → ι) :
    v ((Matrix.of fun i j ↦ X i (f j)).det) ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) := by
  have hnn : (0 : ℝ) ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    Real.iSup_nonneg fun s ↦ v.nonneg _
  rcases bp71_det_submatrix_eq_zero_or_eq_or_eq_neg X f with h | ⟨s, h | h⟩
  · rw [h]
    simpa using hnn
  · rw [h]
    exact Finite.le_ciSup_of_le s le_rfl
  · rw [h, v.map_neg]
    exact Finite.le_ciSup_of_le s le_rfl

 

section Nonarchimedean

variable {v : AbsoluteValue K ℝ}

 
theorem iSup_plucker_nonneg (v : AbsoluteValue K ℝ) (X : Fin k → (ι → K)) :
    0 ≤ ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
  Real.iSup_nonneg fun _ ↦ v.nonneg _



 
private theorem bp71_apply_det_le_one (hv : IsNonarchimedean v) {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n K} (hM : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  rw [map_mul]
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, one_mul, map_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ hM _ _

 
theorem iSup_plucker_le_one (hv : IsNonarchimedean v) {X : Fin k → (ι → K)}
    (hX : ∀ i j, v (X i j) ≤ 1) : (⨆ s : Set.powersetCard ι k, v (plucker k X s)) ≤ 1 := by
  refine Real.iSup_le (fun s ↦ ?_) zero_le_one
  rw [plucker_apply]
  exact bp71_apply_det_le_one hv fun i j ↦ hX _ _









 
theorem exists_integral_basis (v : AbsoluteValue K ℝ) {X : Fin k → (ι → K)}
    (hX : plucker k X ≠ 0) :
    ∃ (g : Matrix (Fin k) (Fin k) K) (s₀ : Set.powersetCard ι k),
      (∀ i j, v ((g * Matrix.of X) i j) ≤ 1) ∧
        (Matrix.of fun i j ↦ (g * Matrix.of X) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1 ∧
          v g.det * (⨆ s : Set.powersetCard ι k, v (plucker k X s)) = 1 := by
  classical
  obtain ⟨s₁, hs₁⟩ := Function.ne_iff.mp hX
  have : Nonempty (Set.powersetCard ι k) := ⟨s₁⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s, v (plucker k X s) = ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    exists_eq_ciSup_of_finite
  set M : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hM
  have hvdet : v M.det = ⨆ s : Set.powersetCard ι k, v (plucker k X s) := by
    rw [hM, ← plucker_apply, hs₀]
  have hpos : 0 < ⨆ s : Set.powersetCard ι k, v (plucker k X s) :=
    lt_of_lt_of_le (v.pos hs₁) (Finite.le_ciSup_of_le s₁ le_rfl)
  have hne : M.det ≠ 0 := by
    intro h
    rw [h, map_zero] at hvdet
    exact hpos.ne' hvdet.symm
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hne
  refine ⟨M⁻¹, s₀, fun i j ↦ ?_, ?_, ?_⟩
  · have hmv : (M.adjugate * Matrix.of X) i j = (M.adjugate *ᵥ fun l ↦ X l j) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h1 : (M⁻¹ * Matrix.of X) i j = M.det⁻¹ * (M.updateCol i fun l ↦ X l j).det := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        hmv, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
    have h2 : M.updateCol i (fun l ↦ X l j)
        = Matrix.of fun l m ↦
            X l (Function.update (⇑(Set.powersetCard.ofFinEmbEquiv.symm s₀)) i j m) := by
      ext l m
      rcases eq_or_ne m i with rfl | hm
      · simp
      · simp [hm, hM]
    rw [h1, h2, map_mul, map_inv₀, hvdet, inv_mul_le_iff₀ hpos, mul_one]
    exact apply_det_le_iSup_plucker v X _
  · have h3 : (Matrix.of fun i j ↦
        (M⁻¹ * Matrix.of X) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = M⁻¹ * M := by
      ext i j
      simp [Matrix.mul_apply, hM]
    rw [h3, Matrix.nonsing_inv_mul _ hunit]
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, map_inv₀, hvdet,
      inv_mul_cancel₀ hpos.ne']

 

variable {p q r : ℕ}

 
private theorem bp71_plucker_append_eq_zero_left {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hB : plucker q B = 0) : plucker (q + r) (Fin.append B C) = 0 := by
  rw [plucker_eq_zero_iff] at hB ⊢
  exact fun h ↦ hB (by
    simpa [Function.comp_def] using h.comp (Fin.castAdd r) (Fin.castAdd_injective _ _))

private theorem bp71_plucker_append_eq_zero_right {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hC : plucker r C = 0) : plucker (q + r) (Fin.append B C) = 0 := by
  rw [plucker_eq_zero_iff] at hC ⊢
  exact fun h ↦ hC (by
    simpa [Function.comp_def] using h.comp (Fin.natAdd q) (Fin.natAdd_injective _ _))

private theorem bp71_iSup_plucker_eq_zero {X : Fin k → (ι → K)} (hX : plucker k X = 0) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s)) = 0 := by
  have h : ∀ s : Set.powersetCard ι k, v (plucker k X s) = 0 := by simp [hX]
  exact le_antisymm (Real.iSup_le (fun s ↦ (h s).le) le_rfl) (iSup_plucker_nonneg v X)

omit [Fintype ι] [LinearOrder ι] in
private theorem bp71_append_apply_le_one {B : Fin q → (ι → K)} {C : Fin r → (ι → K)}
    (hB : ∀ i j, v (B i j) ≤ 1) (hC : ∀ i j, v (C i j) ≤ 1) (i : Fin (q + r)) (j : ι) :
    v (Fin.append B C i j) ≤ 1 := by
  induction i using Fin.addCases with
  | left a => rw [Fin.append_left]; exact hB a j
  | right b => rw [Fin.append_right]; exact hC b j

 
theorem plucker_append_mul_left_right (g : Matrix (Fin p) (Fin p) K)
    (h : Matrix (Fin q) (Fin q) K) (A : Fin p → (ι → K)) (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i) (fun i ↦ (h * Matrix.of B) i))
      = (g.det * h.det) • plucker (p + q) (Fin.append A B) := by
  simpa using plucker_append_mul g h 0 A B


 
theorem plucker_append_add (x : Matrix (Fin q) (Fin p) K) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append A (fun i ↦ (x * Matrix.of A + Matrix.of B) i))
      = plucker (p + q) (Fin.append A B) := by
  have key := plucker_append_mul 1 1 x A B
  simp only [Matrix.det_one, one_mul, Matrix.one_mul, one_smul] at key
  exact key






 
theorem iSup_plucker_append_le (hv : IsNonarchimedean v) (B : Fin q → (ι → K))
    (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B C) s)) ≤
      (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
        (⨆ s : Set.powersetCard ι r, v (plucker r C s)) := by
  rcases eq_or_ne (plucker q B) 0 with hB0 | hB0
  · rw [bp71_iSup_plucker_eq_zero (bp71_plucker_append_eq_zero_left hB0), bp71_iSup_plucker_eq_zero hB0,
      zero_mul]
  rcases eq_or_ne (plucker r C) 0 with hC0 | hC0
  · rw [bp71_iSup_plucker_eq_zero (bp71_plucker_append_eq_zero_right hC0), bp71_iSup_plucker_eq_zero hC0,
      mul_zero]
  obtain ⟨g, -, hgint, -, hgdet⟩ := exists_integral_basis v hB0
  obtain ⟨h, -, hhint, -, hhdet⟩ := exists_integral_basis v hC0
  have hkey : (⨆ s : Set.powersetCard ι (q + r),
      v (plucker (q + r) (Fin.append (fun i ↦ (g * Matrix.of B) i)
        (fun i ↦ (h * Matrix.of C) i)) s)) ≤ 1 :=
    iSup_plucker_le_one hv (bp71_append_apply_le_one hgint hhint)
  rw [plucker_append_mul_left_right] at hkey
  have hconst : ∀ s : Set.powersetCard ι (q + r),
      v (((g.det * h.det) • plucker (q + r) (Fin.append B C)) s)
        = (v g.det * v h.det) * v (plucker (q + r) (Fin.append B C) s) := by
    intro s
    simp [smul_eq_mul, map_mul, mul_assoc]
  simp only [hconst] at hkey
  rw [← Real.mul_iSup_of_nonneg (by positivity)] at hkey
  have hab : 0 < v g.det * v h.det := by
    have h1 : v g.det ≠ 0 := left_ne_zero_of_mul_eq_one hgdet
    have h2 : v h.det ≠ 0 := left_ne_zero_of_mul_eq_one hhdet
    exact mul_pos ((v.nonneg _).lt_of_ne' h1) ((v.nonneg _).lt_of_ne' h2)
  refine le_of_mul_le_mul_right ?_ hab
  calc (⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B C) s)) *
        (v g.det * v h.det) ≤ 1 := by rw [mul_comm]; exact hkey
    _ = (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
          (⨆ s : Set.powersetCard ι r, v (plucker r C s)) * (v g.det * v h.det) := by
        rw [show (⨆ s : Set.powersetCard ι q, v (plucker q B s)) *
              (⨆ s : Set.powersetCard ι r, v (plucker r C s)) * (v g.det * v h.det)
            = (v g.det * (⨆ s : Set.powersetCard ι q, v (plucker q B s))) *
              (v h.det * (⨆ s : Set.powersetCard ι r, v (plucker r C s))) from by ring,
          hgdet, hhdet, one_mul]

 

 
theorem plucker_append_mul_left (g : Matrix (Fin p) (Fin p) K) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) :
    plucker (p + q) (Fin.append (fun i ↦ (g * Matrix.of A) i) B)
      = g.det • plucker (p + q) (Fin.append A B) := by
  have key := plucker_append_mul g 1 0 A B
  simp only [Matrix.det_one, mul_one, Matrix.zero_mul, zero_add, Matrix.one_mul] at key
  exact key

private theorem bp71_iSup_plucker_of_eq_smul {c : K} {X Y : Fin k → (ι → K)}
    (h : plucker k X = c • plucker k Y) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s))
      = v c * ⨆ s : Set.powersetCard ι k, v (plucker k Y s) := by
  rw [Real.mul_iSup_of_nonneg (v.nonneg c)]
  exact iSup_congr fun s ↦ by rw [h]; simp [smul_eq_mul, map_mul]



 
private theorem bp71_iSup_plucker_le_iSup_plucker_append {A : Fin p → (ι → K)} {B : Fin q → (ι → K)}
    {s₀ : Set.powersetCard ι p}
    (hA : (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1)
    (hB : ∀ i j, B i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0) :
    (⨆ s : Set.powersetCard ι q, v (plucker q B s)) ≤
      ⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s) := by
  have hA' (a b : Fin p) :
      A a (Set.powersetCard.ofFinEmbEquiv.symm s₀ b) = (1 : Matrix (Fin p) (Fin p) K) a b := by
    rw [← hA]
    rfl
  refine Real.iSup_le (fun s ↦ ?_) (iSup_plucker_nonneg v _)
  set f : Fin (p + q) → ι := Fin.append (⇑(Set.powersetCard.ofFinEmbEquiv.symm s₀))
      (⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) with hf
  have hblock : (Matrix.of fun i j ↦ Fin.append A B i (f j))
      = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1
          (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s j)) 0
          (Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s j))) := by
    ext i j
    induction i using Fin.addCases with
    | left a =>
        induction j using Fin.addCases with
        | left b => simp [hf, hA']
        | right b => simp [hf]
    | right a =>
        induction j using Fin.addCases with
        | left b => simp [hf, hB]
        | right b => simp [hf]
  have hdet : (Matrix.of fun i j ↦ Fin.append A B i (f j)).det
      = (Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
    rw [hblock, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [plucker_apply, ← hdet]
  exact apply_det_le_iSup_plucker v _ f

omit [Fintype ι] [LinearOrder ι] in
 
private theorem bp71_mul_le_mul_of_normalized {a nA nAB nAC nABC : ℝ} (ha : 0 < a) (hnA : a * nA = 1)
    (hnA' : 0 ≤ nA) (key : a * nABC ≤ a * nAB * (a * nAC)) : nABC * nA ≤ nAB * nAC := by
  have key2 : nABC ≤ a * (nAB * nAC) := by
    refine le_of_mul_le_mul_left ?_ ha
    calc a * nABC ≤ a * nAB * (a * nAC) := key
      _ = a * (a * (nAB * nAC)) := by ring
  calc nABC * nA ≤ a * (nAB * nAC) * nA := mul_le_mul_of_nonneg_right key2 hnA'
    _ = a * nA * (nAB * nAC) := by ring
    _ = nAB * nAC := by rw [hnA, one_mul]





 
private theorem bp71_iSup_plucker_submodular_normalized (hv : IsNonarchimedean v)
    {A : Fin p → (ι → K)} {s₀ : Set.powersetCard ι p}
    (hA : (Matrix.of fun i j ↦ A i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j)) = 1)
    (hAone : (⨆ s : Set.powersetCard ι p, v (plucker p A s)) = 1)
    (B : Fin q → (ι → K)) (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C) s)) := by
  classical
  have hA' (a b : Fin p) :
      A a (Set.powersetCard.ofFinEmbEquiv.symm s₀ b) = (1 : Matrix (Fin p) (Fin p) K) a b := by
    rw [← hA]
    rfl
  have hAmul {m : ℕ} (X : Matrix (Fin m) (Fin p) K) (i : Fin m) (j : Fin p) :
      (X * Matrix.of A) i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = X i j := by
    simp [Matrix.mul_apply, hA', Matrix.one_apply]
  set xB : Matrix (Fin q) (Fin p) K :=
    Matrix.of fun i j ↦ B i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hxB
  set xC : Matrix (Fin r) (Fin p) K :=
    Matrix.of fun i j ↦ C i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) with hxC
  set B' : Fin q → (ι → K) := fun i ↦ ((-xB) * Matrix.of A + Matrix.of B) i with hB'
  set C' : Fin r → (ι → K) := fun i ↦ ((-xC) * Matrix.of A + Matrix.of C) i with hC'
  have hB'0 (i : Fin q) (j : Fin p) :
      B' i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0 := by
    rw [hB']
    simp [Matrix.add_apply, hAmul, hxB]
  have hC'0 (i : Fin r) (j : Fin p) :
      C' i (Set.powersetCard.ofFinEmbEquiv.symm s₀ j) = 0 := by
    rw [hC']
    simp [Matrix.add_apply, hAmul, hxC]
  have hpB : plucker (p + q) (Fin.append A B') = plucker (p + q) (Fin.append A B) := by
    rw [hB']
    exact plucker_append_add (-xB) A B
  have hpC : plucker (p + r) (Fin.append A C') = plucker (p + r) (Fin.append A C) := by
    rw [hC']
    exact plucker_append_add (-xC) A C
  have hpBC : plucker (p + (q + r)) (Fin.append A (Fin.append B' C'))
      = plucker (p + (q + r)) (Fin.append A (Fin.append B C)) := by
    have hx : Fin.append B' C' = fun i ↦
        ((-(Matrix.of (Fin.append (fun i ↦ xB i) (fun i ↦ xC i)))) * Matrix.of A
          + Matrix.of (Fin.append B C)) i := by
      funext i j
      induction i using Fin.addCases with
      | left a => simp [hB', Matrix.add_apply, Matrix.mul_apply]
      | right b => simp [hC', Matrix.add_apply, Matrix.mul_apply]
    rw [hx]
    exact plucker_append_add _ A (Fin.append B C)
  calc (⨆ s : Set.powersetCard ι (p + (q + r)),
        v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s))
      = ⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B' C')) s) := by rw [hpBC]
    _ ≤ (⨆ s : Set.powersetCard ι p, v (plucker p A s)) *
          ⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B' C') s) :=
        iSup_plucker_append_le hv A (Fin.append B' C')
    _ = ⨆ s : Set.powersetCard ι (q + r), v (plucker (q + r) (Fin.append B' C') s) := by
        rw [hAone, one_mul]
    _ ≤ (⨆ s : Set.powersetCard ι q, v (plucker q B' s)) *
          ⨆ s : Set.powersetCard ι r, v (plucker r C' s) := iSup_plucker_append_le hv B' C'
    _ ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B') s)) *
          ⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C') s) :=
        mul_le_mul (bp71_iSup_plucker_le_iSup_plucker_append hA hB'0)
          (bp71_iSup_plucker_le_iSup_plucker_append hA hC'0) (iSup_plucker_nonneg v C')
          (iSup_plucker_nonneg v _)
    _ = _ := by rw [hpB, hpC]











 
theorem iSup_plucker_append_append_mul_le (hv : IsNonarchimedean v) (A : Fin p → (ι → K))
    (B : Fin q → (ι → K)) (C : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append A (Fin.append B C)) s)) *
        (⨆ s : Set.powersetCard ι p, v (plucker p A s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append A B) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append A C) s)) := by
  rcases eq_or_ne (plucker p A) 0 with hA0 | hA0
  · rw [bp71_iSup_plucker_eq_zero hA0, mul_zero]
    exact mul_nonneg (iSup_plucker_nonneg v _) (iSup_plucker_nonneg v _)
  obtain ⟨g, s₀, -, hgid, hgdet⟩ := exists_integral_basis v hA0
  have ha : 0 < v g.det := (v.nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one hgdet)
  have hAone : (⨆ s : Set.powersetCard ι p, v (plucker p (fun i ↦ (g * Matrix.of A) i) s)) = 1 := by
    rw [bp71_iSup_plucker_of_eq_smul (plucker_mul g A)]
    exact hgdet
  have key := bp71_iSup_plucker_submodular_normalized hv hgid hAone B C
  rw [bp71_iSup_plucker_of_eq_smul (plucker_append_mul_left g A B),
    bp71_iSup_plucker_of_eq_smul (plucker_append_mul_left g A C),
    bp71_iSup_plucker_of_eq_smul (plucker_append_mul_left g A (Fin.append B C))] at key
  exact bp71_mul_le_mul_of_normalized ha hgdet (iSup_plucker_nonneg v A) key

end Nonarchimedean

end exteriorPower

 

namespace NumberField.FinitePlace

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {p q r : ℕ}

omit [Fintype ι] [LinearOrder ι] in
 
theorem isNonarchimedean_val (v : FinitePlace K) : IsNonarchimedean (v.val : K → ℝ) :=
  fun x y ↦ by simpa only [← coe_apply] using v.add_le x y







 
theorem iSup_plucker_append_mul_le (v : FinitePlace K) (a : Fin p → (ι → K))
    (b : Fin q → (ι → K)) (c : Fin r → (ι → K)) :
    (⨆ s : Set.powersetCard ι (p + (q + r)),
          v (plucker (p + (q + r)) (Fin.append a (Fin.append b c)) s)) *
        (⨆ s : Set.powersetCard ι p, v (plucker p a s))
      ≤ (⨆ s : Set.powersetCard ι (p + q), v (plucker (p + q) (Fin.append a b) s)) *
          (⨆ s : Set.powersetCard ι (p + r), v (plucker (p + r) (Fin.append a c) s)) := by
  simpa only [← coe_apply] using
    exteriorPower.iSup_plucker_append_append_mul_le (isNonarchimedean_val v) a b c

end NumberField.FinitePlace

end
end BaysSec_71

section BaysSec_72




 

























































 

public section

open MeasureTheory Set



 
 def LogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ENNReal) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → ∀ x y, f x ^ a * f y ^ b ≤ f (a • x + b • y)


 
theorem LogConcave.convex_support {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ENNReal}
    (hf : LogConcave f) : Convex ℝ {x | f x ≠ 0} := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by rw [← hab, ← ha0, zero_add]
    simpa [← ha0, hb1] using hy
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by rw [← hab, ← hb0, add_zero]
    simpa [← hb0, ha1] using hx
  refine ne_of_gt (lt_of_lt_of_le ?_ (hf a b ha0 hb0 hab x y))
  refine pos_iff_ne_zero.mpr (mul_ne_zero ?_ ?_)
  · exact fun hc => hx (by simpa [ENNReal.rpow_eq_zero_iff, ha0, ha0.not_gt] using hc)
  · exact fun hc => hy (by simpa [ENNReal.rpow_eq_zero_iff, hb0, hb0.not_gt] using hc)



 
theorem LogConcave.convex_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ENNReal}
    (hf : LogConcave f) (c : ENNReal) : Convex ℝ {x | c < f x} := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by rw [← hab, ← ha0, zero_add]
    simpa [← ha0, hb1] using hy
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by rw [← hab, ← hb0, add_zero]
    simpa [← hb0, ha1] using hx
  refine (lt_min hx hy).trans_le (le_trans ?_ (hf a b ha0 hb0 hab x y))
  calc min (f x) (f y) = min (f x) (f y) ^ (a + b) := by rw [hab, ENNReal.rpow_one]
    _ = min (f x) (f y) ^ a * min (f x) (f y) ^ b :=
        ENNReal.rpow_add_of_nonneg a b ha0.le hb0.le
    _ ≤ f x ^ a * f y ^ b :=
        mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ha0.le)
          (ENNReal.rpow_le_rpow (min_le_right _ _) hb0.le)

 
theorem logConcave_indicator {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (c : ENNReal) : LogConcave (Set.indicator s (fun _ => c)) := by
  intro a b ha hb hab x y
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hs hx hy ha.le hb.le hab),
        ← ENNReal.rpow_add_of_nonneg a b ha.le hb.le, hab, ENNReal.rpow_one]
    · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
  · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]

 
theorem LogConcave.mul {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ENNReal}
    (hf : LogConcave f) (hg : LogConcave g) : LogConcave (f * g) := by
  intro a b ha hb hab x y
  have h1 : (f x * g x) ^ a = f x ^ a * g x ^ a := ENNReal.mul_rpow_of_nonneg _ _ ha.le
  have h2 : (f y * g y) ^ b = f y ^ b * g y ^ b := ENNReal.mul_rpow_of_nonneg _ _ hb.le
  simp only [Pi.mul_apply, h1, h2]
  calc f x ^ a * g x ^ a * (f y ^ b * g y ^ b)
      = f x ^ a * f y ^ b * (g x ^ a * g y ^ b) := by ring
    _ ≤ f (a • x + b • y) * g (a • x + b • y) :=
        mul_le_mul' (hf a b ha hb hab x y) (hg a b ha hb hab x y)




 
theorem LogConcave.setLIntegral_prod_right {E F : Type*} [MeasurableSpace E] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {ν : Measure F}
    (hF : HasPrekopaLeindler ν) {f : E × F → ENNReal} (hf : Measurable f) (hlc : LogConcave f)
    {A : Set F} (hA : MeasurableSet A) (hAc : Convex ℝ A) :
    LogConcave fun x => ∫⁻ y in A, f (x, y) ∂ν := by
  intro a b ha hb hab x₁ x₂
  have hind : ∀ x : E, (∫⁻ y in A, f (x, y) ∂ν)
      = ∫⁻ y, Set.indicator A (fun y => f (x, y)) y ∂ν :=
    fun x => (lintegral_indicator hA _).symm
  have hmeas : ∀ x : E, Measurable (Set.indicator A fun y => f (x, y)) :=
    fun x => (hf.comp measurable_prodMk_left).indicator hA
  simp only [hind]
  refine hF a b ha hb hab _ _ _ (hmeas x₁) (hmeas x₂) (hmeas (a • x₁ + b • x₂)) fun y₁ y₂ => ?_
  by_cases hy₁ : y₁ ∈ A
  · by_cases hy₂ : y₂ ∈ A
    · rw [Set.indicator_of_mem hy₁, Set.indicator_of_mem hy₂,
        Set.indicator_of_mem (hAc hy₁ hy₂ ha.le hb.le hab)]
      exact hlc a b ha hb hab (x₁, y₁) (x₂, y₂)
    · simp [Set.indicator_of_notMem hy₂, ENNReal.zero_rpow_of_pos hb]
  · simp [Set.indicator_of_notMem hy₁, ENNReal.zero_rpow_of_pos ha]

end
end BaysSec_72

section BaysSec_73




 





















































 

public section

open Metric Module Set Submodule

open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}

 



 
theorem gauge_smul_of_symmetric (hB₁ : ∀ x ∈ B, -x ∈ B) (r : ℝ) (x : E) :
    gauge B (r • x) = |r| * gauge B x := by
  rcases le_or_gt 0 r with hr | hr
  · rw [gauge_smul_of_nonneg hr, abs_of_nonneg hr, smul_eq_mul]
  · rw [← gauge_neg hB₁ (r • x), ← neg_smul, gauge_smul_of_nonneg (neg_nonneg.2 hr.le),
      abs_of_neg hr, smul_eq_mul]

namespace ZLattice

 







 
theorem exists_basis_gauge_le [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    {n : ℕ} (hn : n = finrank ℝ E) {a : Fin n → E} (haL : ∀ i, a i ∈ L)
    (ha : LinearIndependent ℝ a) :
    ∃ b : Basis (Fin n) ℤ L, ∀ j : Fin n,
      gauge B ((b j : L) : E) ≤
        max (gauge B (a j)) ((∑ i ∈ Finset.Iic j, gauge B (a i)) / 2) := by
  classical
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  have habs : Absorbent ℝ B := absorbent_nhds_zero h₀
  set A : ℕ → E := fun m ↦ if h : m < n then a ⟨m, h⟩ else 0 with hAdef
  have hA : ∀ (m : ℕ) (h : m < n), A m = a ⟨m, h⟩ := fun m h ↦ by simp [hAdef, h]
  set S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range m, gauge B (A i) with hSdef
  have hS : ∀ m : ℕ, S m = ∑ i ∈ Finset.range m, gauge B (A i) := fun _ ↦ rfl
  have hAmem : ∀ {m k : ℕ}, m < k → k ≤ n → A m ∈ flagPart L a k := by
    intro m k hmk hkn
    have hmn : m < n := lt_of_lt_of_le hmk hkn
    rw [hA m hmn]
    exact mem_flagPart_of_lt L a haL (i := ⟨m, hmn⟩) hmk
  have key : ∀ j, j ≤ n → ∃ b : Basis (Fin j) ℤ (flagPart L a j), ∀ k : Fin j,
      gauge B ((b k : flagPart L a j) : E) ≤
        max (gauge B (A (k : ℕ))) (S ((k : ℕ) + 1) / 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : flagPart L a 0 = ⊥ := flagPart_zero L a
      have : Subsingleton (flagPart L a 0) := by rw [h0]; infer_instance
      exact ⟨Basis.empty _, fun k ↦ k.elim0⟩
    | succ j ih =>
      intro hj
      have hjn : j < n := hj
      have hj' : j ≤ n := le_of_lt hjn
      obtain ⟨b, hb⟩ := ih hj'
      have hdisc : DiscreteTopology (flagPart L a (j + 1)) :=
        discreteTopology_of_le (flagPart_le L a (j + 1))
      have hmono : flagPart L a j ≤ flagPart L a (j + 1) := flagPart_mono L a (Nat.le_succ j)
      obtain ⟨y, hyN, hli, hsp⟩ := exists_extending hmono
        (fun c hc z hz hcz ↦ flagPart_saturated L a hc (flagPart_le L a (j + 1) hz) hcz)
        (by rw [finrank_flagPart L a ha haL hj, finrank_flagPart L a ha haL hj'])
      obtain ⟨c, hc⟩ :=
        hsp (a ⟨j, hjn⟩) (mem_flagPart_of_lt L a haL (i := ⟨j, hjn⟩) (Nat.lt_succ_self j))
      have hnotmem : a ⟨j, hjn⟩ ∉ span ℝ (a '' {i : Fin n | (i : ℕ) < j}) :=
        ha.notMem_span_image (by simp)
      have hc₀ne : -c ≠ 0 := by
        intro h
        have hc0 : c = 0 := by omega
        refine hnotmem ?_
        have hmem := ((mem_flagPart L a j).1 hc).2
        rwa [hc0, zero_smul, add_zero] at hmem
      have hnew : ∃ y₂ : E, y₂ - y ∈ flagPart L a j ∧
          gauge B y₂ ≤ max (gauge B (A j)) (S (j + 1) / 2) := by
        by_cases hunit : -c = 1 ∨ -c = -1
        · have hcval : c = -1 ∨ c = 1 := by omega
          refine ⟨(-c) • a ⟨j, hjn⟩, ?_, ?_⟩
          · have hcc : (-c) * c = -1 := by rcases hcval with h | h <;> rw [h] <;> ring
            have hstep : (-c) • a ⟨j, hjn⟩ - y = (-c) • (a ⟨j, hjn⟩ + c • y) := by
              rw [smul_add, smul_smul, hcc, neg_one_zsmul]
              abel
            rw [hstep]
            exact Submodule.smul_mem _ _ hc
          · have habs1 : |((-c : ℤ) : ℝ)| = 1 := by
              rcases hunit with h | h <;> rw [h] <;> norm_num
            have hg : gauge B ((-c) • a ⟨j, hjn⟩) = gauge B (a ⟨j, hjn⟩) := by
              rw [← Int.cast_smul_eq_zsmul ℝ, gauge_smul_of_symmetric hB₁, habs1, one_mul]
            rw [hg, hA j hjn]
            exact le_max_left _ _
        · push Not at hunit
          have h2 : (2 : ℤ) ≤ |(-c)| := by
            rcases abs_cases (-c) with ⟨he, hs⟩ | ⟨he, hs⟩ <;> rw [he] <;> omega
          have hcR : ((-c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc₀ne
          have hfun : (fun i : Fin j ↦ A (i : ℕ)) = a ∘ Fin.castLE hj' := by
            funext i
            rw [hA (i : ℕ) (lt_of_lt_of_le i.isLt hj')]
            rfl
          have hrange : a '' {i : Fin n | (i : ℕ) < j}
              = Set.range (fun i : Fin j ↦ A (i : ℕ)) := by
            rw [hfun, Set.range_comp, Fin.range_castLE hj']
          have hwspan : a ⟨j, hjn⟩ + c • y ∈ span ℝ (Set.range (fun i : Fin j ↦ A (i : ℕ))) := by
            rw [← hrange]
            exact ((mem_flagPart L a j).1 hc).2
          obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hwspan
          set t : Fin j → ℝ := fun i ↦ -(((-c : ℤ) : ℝ)⁻¹ * s i) with htdef
          have ht : ∀ i, t i = -(((-c : ℤ) : ℝ)⁻¹ * s i) := fun _ ↦ rfl
          have hyexp : y = ((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩ + ∑ i : Fin j, t i • A (i : ℕ) := by
            have h1 : ((-c : ℤ) : ℝ) • y = a ⟨j, hjn⟩ - ∑ i : Fin j, s i • A (i : ℕ) := by
              rw [hs, Int.cast_smul_eq_zsmul, neg_smul]
              abel
            have hy2 : y = ((-c : ℤ) : ℝ)⁻¹ • (((-c : ℤ) : ℝ) • y) := by
              rw [smul_smul, inv_mul_cancel₀ hcR, one_smul]
            have hsum : ∑ i : Fin j, t i • A (i : ℕ)
                = -∑ i : Fin j, ((-c : ℤ) : ℝ)⁻¹ • (s i • A (i : ℕ)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [ht i, smul_smul, neg_smul]
            rw [hsum]
            conv_lhs => rw [hy2, h1]
            rw [smul_sub, Finset.smul_sum]
            abel
          refine ⟨y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ), ?_, ?_⟩
          · have hsub : y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) - y
                = -∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) := by abel
            rw [hsub]
            exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ ↦
              Submodule.smul_mem _ _ (hAmem i.isLt hj'))
          · have hsplit : ∑ i : Fin j, (t i - (round (t i) : ℝ)) • A (i : ℕ)
                = (∑ i : Fin j, t i • A (i : ℕ))
                  - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [sub_smul, Int.cast_smul_eq_zsmul]
            have hy₂exp : y - ∑ i : Fin j, (round (t i) : ℤ) • A (i : ℕ)
                = ((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩
                  + ∑ i : Fin j, (t i - (round (t i) : ℝ)) • A (i : ℕ) := by
              rw [hsplit]
              conv_lhs => rw [hyexp]
              abel
            have habs2 : (2 : ℝ) ≤ |((-c : ℤ) : ℝ)| := by
              rw [← Int.cast_abs]
              exact_mod_cast h2
            have hκ : |(((-c : ℤ) : ℝ))⁻¹| ≤ 1 / 2 := by
              rw [abs_inv, one_div]
              exact inv_anti₀ (by norm_num) habs2
            have hfirst : gauge B (((-c : ℤ) : ℝ)⁻¹ • a ⟨j, hjn⟩) ≤ 1 / 2 * gauge B (A j) := by
              rw [gauge_smul_of_symmetric hB₁, hA j hjn]
              exact mul_le_mul_of_nonneg_right hκ (gauge_nonneg _)
            have hSj : S j = ∑ i : Fin j, gauge B (A (i : ℕ)) := by
              rw [hS]
              exact (Fin.sum_univ_eq_sum_range (fun m ↦ gauge B (A m)) j).symm
            have hsumbound : ∑ i : Fin j, gauge B ((t i - (round (t i) : ℝ)) • A (i : ℕ))
                ≤ 1 / 2 * S j := by
              rw [hSj, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [gauge_smul_of_symmetric hB₁]
              exact mul_le_mul_of_nonneg_right (abs_sub_round (t i)) (gauge_nonneg _)
            have hSsucc : S (j + 1) = S j + gauge B (A j) := by
              rw [hS, hS, Finset.sum_range_succ]
            rw [hy₂exp]
            refine le_trans (gauge_add_le hB₀ habs _ _) ?_
            refine le_trans (add_le_add hfirst
              (le_trans (gauge_sum_le hB₀ habs _ _) hsumbound)) ?_
            rw [hSsucc]
            have hmax := le_max_right (gauge B (A j)) ((S j + gauge B (A j)) / 2)
            linarith
      obtain ⟨y₂, hy₂sub, hy₂gauge⟩ := hnew
      have hy₂mem : y₂ ∈ flagPart L a (j + 1) := by
        have heq : y₂ = y + (y₂ - y) := by abel
        rw [heq]
        exact Submodule.add_mem _ hyN (hmono hy₂sub)
      obtain ⟨hli₂, hsp₂⟩ := extending_congr hy₂sub hli hsp
      refine ⟨Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂, fun k ↦ ?_⟩
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · have hlast : ((Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂ (Fin.last j) :
            flagPart L a (j + 1)) : E) = y₂ := by simp
        rw [hlast]
        simpa using hy₂gauge
      · have hcast : ((Basis.mkFinSnocOfLE b hmono y₂ hy₂mem hli₂ hsp₂ (Fin.castSucc k') :
            flagPart L a (j + 1)) : E) = ((b k' : flagPart L a j) : E) := by simp
        rw [hcast]
        simpa using hb k'
  obtain ⟨b, hb⟩ := key n le_rfl
  have hLn : flagPart L a n = L := flagPart_eq_self L a hn ha
  refine ⟨b.map (LinearEquiv.ofEq _ _ hLn), fun j ↦ ?_⟩
  have hcoe : (((b.map (LinearEquiv.ofEq _ _ hLn)) j : L) : E)
      = ((b j : flagPart L a n) : E) := by simp
  rw [hcoe]
  refine (hb j).trans ?_
  have h1 : A (j : ℕ) = a j := by rw [hA (j : ℕ) j.isLt]
  have h2 : S ((j : ℕ) + 1) = ∑ i ∈ Finset.Iic j, gauge B (a i) := by
    rw [hS, Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.valEmbedding_apply, hA (i : ℕ) i.isLt]
  rw [h1, h2]

 









 
theorem exists_basis_mem_smul_successiveMinimum [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) (hB₄ : IsClosed B) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ i : Fin (finrank ℝ E),
      ((b i : L) : E) ∈ (max 1 ((((i : ℕ) : ℝ) + 1) / 2) * successiveMinimum L B i) • B := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  obtain ⟨b, hb⟩ := exists_basis_gauge_le L hB₀ hB₁ hB₂ rfl (fun i ↦ hvL i) hvind
  refine ⟨b, fun i ↦ ?_⟩
  have hpos : 0 < successiveMinimum L B i := successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ i.isLt
  have hone : (1 : ℝ) ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) := le_max_left _ _
  rw [← gauge_le_iff_mem_smul hB₀ hB₄ (hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂) (by positivity)]
  refine (hb i).trans ?_
  have hsum : ∑ k ∈ Finset.Iic i, gauge B (v k)
      ≤ (((i : ℕ) : ℝ) + 1) * successiveMinimum L B i := by
    calc ∑ k ∈ Finset.Iic i, gauge B (v k)
        = ∑ k ∈ Finset.Iic i, successiveMinimum L B (k : ℕ) :=
          Finset.sum_congr rfl fun k _ ↦ hvg k
      _ ≤ ∑ _k ∈ Finset.Iic i, successiveMinimum L B (i : ℕ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hki : k ≤ i := Finset.mem_Iic.1 hk
          exact successiveMinimum_le_of_le (Fin.val_fin_le.2 hki) i.isLt hB₀ hB₁ hB₂
      _ = (((i : ℕ) : ℝ) + 1) * successiveMinimum L B i := by
          rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]
          push_cast
          ring
  refine max_le ?_ ?_
  · rw [hvg i]
    nlinarith [hpos.le]
  · have hhalf : (((i : ℕ) : ℝ) + 1) / 2 ≤ max 1 ((((i : ℕ) : ℝ) + 1) / 2) := le_max_right _ _
    nlinarith [hpos.le]

end ZLattice
end
end BaysSec_73

section BaysSec_74




 







































































 

public section

open Metric Module MeasureTheory Set

open scoped ENNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}

namespace ZLattice

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {L : Submodule ℤ E}

 

 
private noncomputable def bp74_crossPolytope {n : ℕ} (b : Basis (Fin n) ℝ E) : Set E :=
  b.equivFun ⁻¹' {x : Fin n → ℝ | ∑ i, |x i| < 1}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

 
private theorem bp74_crossPolytope_subset {n : ℕ} (b : Basis (Fin n) ℝ E) (hB₀ : Convex ℝ B)
    (h₀ : B ∈ 𝓝 (0 : E)) (hB₁ : ∀ x ∈ B, -x ∈ B) (hb : ∀ j, gauge B (b j) = 1) :
    bp74_crossPolytope b ⊆ B := by
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  intro x hx
  have hx' : ∑ i, |b.repr x i| < 1 := hx
  have hg : gauge B x ≤ ∑ i, |b.repr x i| := by
    conv_lhs => rw [← b.sum_repr x]
    refine (gauge_sum_le hB₀ (absorbent_nhds_zero h₀) _ _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [gauge_smul hbal, hb i, mul_one, Real.norm_eq_abs]
  simpa using mem_smul_of_gauge_lt hB₀ h₀ (hg.trans_lt hx')



 
private theorem bp74_measure_crossPolytope {n : ℕ} (b : Basis (Fin n) ℝ E) (μ : Measure E)
    [μ.IsAddHaarMeasure] :
    μ (bp74_crossPolytope b) =
      ENNReal.ofReal (2 ^ n / Nat.factorial n) * μ (ZSpan.fundamentalDomain b) := by
  classical
  set K : Set (Fin n → ℝ) := {x : Fin n → ℝ | ∑ i, |x i| < 1} with hK
  set Q : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 with hQ
  have hmK : MeasurableSet K := by
    have : Continuous fun x : Fin n → ℝ ↦ ∑ i, |x i| := by fun_prop
    exact this.measurable measurableSet_Iio
  have hmQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hmeas : Measurable (b.equivFun : E → (Fin n → ℝ)) :=
    (b.equivFun.toLinearMap.continuous_of_finiteDimensional).measurable
  obtain ⟨c, _, hc⟩ := b.equivFun.toLinearMap.exists_map_addHaar_eq_smul_addHaar μ volume
    b.equivFun.surjective
  have hpre : ∀ S : Set (Fin n → ℝ), MeasurableSet S →
      μ ((b.equivFun : E → (Fin n → ℝ)) ⁻¹' S) = c * volume S := by
    intro S hS
    rw [← Measure.map_apply hmeas hS]
    change (Measure.map (b.equivFun.toLinearMap : E → (Fin n → ℝ)) μ) S = _
    rw [hc, smul_apply, smul_eq_mul]
  have hfd : ZSpan.fundamentalDomain b = (b.equivFun : E → (Fin n → ℝ)) ⁻¹' Q := by
    ext x
    simp [ZSpan.fundamentalDomain, hQ, Basis.equivFun_apply]
  have hvolQ : volume Q = 1 := by
    rw [hQ, volume_pi_pi]
    simp
  have hvolK : volume K = ENNReal.ofReal (2 ^ n / Nat.factorial n) := by
    have hKeq : K = {x : Fin n → ℝ | ∑ i, |x i| ^ (1 : ℝ) < 1} := by
      simp only [hK, Real.rpow_one]
    have hΓ2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    rw [hKeq, MeasureTheory.volume_sum_rpow_lt_one (Fin n) (p := 1) le_rfl]
    norm_num [hΓ2, Real.Gamma_nat_eq_factorial n]
  rw [bp74_crossPolytope, hpre _ hmK, hfd, hpre _ hmQ, hvolK, hvolQ, mul_one]
  ring






 
theorem covolume_le_prod_successiveMinimum_mul_measure (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    2 ^ finrank ℝ E / (Nat.factorial (finrank ℝ E)) * covolume L μ ≤
      (∏ i ∈ Finset.range (finrank ℝ E), successiveMinimum L B i) * (μ B).toReal := by
  classical
  set n := finrank ℝ E with hn
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  have hpos : ∀ j : Fin n, 0 < successiveMinimum L B (j : ℕ) :=
    fun j ↦ successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ j.isLt
  have hcard : Fintype.card (Fin n) = finrank ℝ E := by simp [hn]
  
  set w : Fin n → E := fun j ↦ (successiveMinimum L B (j : ℕ))⁻¹ • v j with hw
  have hwind : LinearIndependent ℝ w :=
    hvind.units_smul fun j : Fin n ↦
      Units.mk0 ((successiveMinimum L B (j : ℕ))⁻¹) (inv_ne_zero (hpos j).ne')
  set b₀ : Basis (Fin n) ℝ E := basisOfLinearIndependentOfCardEqFinrank' w hwind hcard with hb₀
  have hb₀c : ⇑b₀ = w := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have hgw : ∀ j, gauge B (b₀ j) = 1 := by
    intro j
    rw [hb₀c, hw, gauge_smul_of_nonneg (inv_nonneg.2 (hpos j).le), hvg j, smul_eq_mul,
      inv_mul_cancel₀ (hpos j).ne']
  
  have hcardL : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, hn]
  set bZ : Basis (Fin n) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcardL) with hbZ
  set bR : Basis (Fin n) ℝ E := bZ.ofZLatticeBasis ℝ L with hbR
  set bv : Basis (Fin n) ℝ E := basisOfLinearIndependentOfCardEqFinrank' v hvind hcard with hbv
  have hbvc : ⇑bv = v := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  
  have hprod : b₀.det ⇑bv = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    have hsm : ⇑bv = fun j : Fin n ↦ successiveMinimum L B (j : ℕ) • b₀ j := by
      funext j
      rw [hbvc, hb₀c, hw, smul_smul, mul_inv_cancel₀ (hpos j).ne', one_smul]
    rw [hsm, b₀.det.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
  
  have hint : ∃ m : ℤ, bR.det ⇑bv = (m : ℝ) := by
    refine ⟨bZ.det fun j ↦ (⟨v j, hvL j⟩ : L), ?_⟩
    have hmat : bR.toMatrix ⇑bv
        = (bZ.toMatrix fun j ↦ (⟨v j, hvL j⟩ : L)).map ((↑) : ℤ → ℝ) := by
      ext i j
      rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply, hbvc]
      exact bZ.ofZLatticeBasis_repr_apply ℝ L ⟨v j, hvL j⟩ i
    rw [Basis.det_apply, hmat, Basis.det_apply]
    exact (RingHom.map_det (Int.castRingHom ℝ) _).symm
  obtain ⟨m, hm⟩ := hint
  have hne : bR.det ⇑bv ≠ 0 := by
    intro h
    have := Basis.det_mul_det bR bv bR
    rw [h, zero_mul, Basis.det_self] at this
    exact one_ne_zero this.symm
  have hone : (1 : ℝ) ≤ |bR.det ⇑bv| := by
    rw [hm, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (by simpa [hm] using hne)
  
  have hchain : b₀.det ⇑bR * bR.det ⇑bv = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    rw [Basis.det_mul_det, hprod]
  have hprodpos : 0 < ∏ j : Fin n, successiveMinimum L B (j : ℕ) :=
    Finset.prod_pos fun j _ ↦ hpos j
  have hdetle : |b₀.det ⇑bR| ≤ ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
    have h1 : |b₀.det ⇑bR| * |bR.det ⇑bv| = ∏ j : Fin n, successiveMinimum L B (j : ℕ) := by
      rw [← abs_mul, hchain, abs_of_pos hprodpos]
    nlinarith [abs_nonneg (b₀.det ⇑bR)]
  
  have hcov : covolume L μ = |b₀.det ((↑) ∘ bZ)| * μ.real (ZSpan.fundamentalDomain b₀) :=
    covolume_eq_det_mul_measureReal L μ bZ b₀
  have hcoe : ((↑) ∘ bZ : Fin n → E) = ⇑bR := by
    funext j
    rw [hbR, Function.comp_apply, Basis.ofZLatticeBasis_apply]
  
  have hBfin : μ B ≠ ⊤ := hB₃.measure_lt_top.ne
  have hfdfin : μ (ZSpan.fundamentalDomain b₀) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded b₀).measure_lt_top.ne
  have hCB : μ.real (bp74_crossPolytope b₀) ≤ μ.real B :=
    measureReal_mono (bp74_crossPolytope_subset b₀ hB₀ h₀ hB₁ hgw) hBfin
  have hCvol : μ.real (bp74_crossPolytope b₀)
      = 2 ^ n / (Nat.factorial n) * μ.real (ZSpan.fundamentalDomain b₀) := by
    rw [measureReal_def, measureReal_def, bp74_measure_crossPolytope b₀ μ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hfdnn : 0 ≤ μ.real (ZSpan.fundamentalDomain b₀) := measureReal_nonneg
  have hkey : 2 ^ n / (Nat.factorial n : ℝ) * μ.real (ZSpan.fundamentalDomain b₀) ≤ μ.real B := by
    rw [← hCvol]; exact hCB
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ successiveMinimum L B i) n] at hdetle hprodpos
  have hfac : (0 : ℝ) < 2 ^ n / (Nat.factorial n) := by positivity
  have hstep : |b₀.det ⇑bR| * (2 ^ n / (Nat.factorial n : ℝ) *
      μ.real (ZSpan.fundamentalDomain b₀)) ≤
      (∏ i ∈ Finset.range n, successiveMinimum L B i) * μ.real B :=
    le_trans (mul_le_mul_of_nonneg_right hdetle (mul_nonneg hfac.le hfdnn))
      (mul_le_mul_of_nonneg_left hkey hprodpos.le)
  rw [hcov, hcoe, ← measureReal_def]
  refine le_trans (le_of_eq ?_) hstep
  ring

 




 
theorem pow_successiveMinimum_zero_mul_measure_le [Nontrivial E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₅ : IsCompact B) :
    successiveMinimum L B 0 ^ finrank ℝ E * (μ B).toReal ≤
      2 ^ finrank ℝ E * covolume L μ := by
  set n := finrank ℝ E with hn
  have hn0 : n ≠ 0 := by
    rw [hn]
    exact (Module.finrank_pos (R := ℝ) (M := E)).ne'
  have hOpenPos : μ.IsOpenPosMeasure := inferInstance
  have hBpos : 0 < μ.real B := by
    obtain ⟨x, hx⟩ := hB₂
    have : 0 < μ (interior B) := (isOpen_interior).measure_pos μ ⟨x, hx⟩
    have hle : μ (interior B) ≤ μ B := measure_mono interior_subset
    have : 0 < μ B := lt_of_lt_of_le this hle
    rw [measureReal_def]
    exact ENNReal.toReal_pos this.ne' hB₅.measure_lt_top.ne
  have hcovpos : 0 < covolume L μ := covolume_pos L μ
  set c : ℝ := (2 ^ n * covolume L μ / μ.real B) ^ ((n : ℝ)⁻¹) with hc
  have hbase : 0 < 2 ^ n * covolume L μ / μ.real B := by positivity
  have hcpos : 0 < c := Real.rpow_pos_of_pos hbase _
  have hcn : c ^ n = 2 ^ n * covolume L μ / μ.real B :=
    Real.rpow_inv_natCast_pow hbase.le hn0
  
  have hmeas : μ.real (c • B) = c ^ n * μ.real B := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity), hn]
  have hle : 2 ^ n * covolume L μ ≤ (μ (c • B)).toReal := by
    rw [← measureReal_def, hmeas, hcn, div_mul_cancel₀ _ hBpos.ne']
  have hmin := successiveMinimum_zero_le_one L μ (hB₀.smul c)
    (fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨-y, hB₁ y hy, by simp⟩)
    (hB₅.smul c) (by rw [← hn]; exact hle)
  rw [successiveMinimum_smul L B 0 hcpos] at hmin
  have hlec : successiveMinimum L B 0 ≤ c := by
    rw [inv_mul_le_iff₀ hcpos] at hmin
    simpa using hmin
  have h0 : 0 ≤ successiveMinimum L B 0 :=
    le_of_lt (successiveMinimum_pos L hB₀ hB₁ hB₂ hB₅.isBounded Module.finrank_pos)
  calc successiveMinimum L B 0 ^ n * (μ B).toReal
      ≤ c ^ n * (μ B).toReal :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hlec n) ENNReal.toReal_nonneg
    _ = 2 ^ n * covolume L μ := by
        rw [hcn, ← measureReal_def, div_mul_cancel₀ _ hBpos.ne']

 

omit [MeasurableSpace E] [BorelSpace E] in












 
theorem exists_basis_mem_span_int_of_gauge_lt (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty)
    (hB₃ : Bornology.IsBounded B) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℤ L, ∀ (j : ℕ) (x : E), x ∈ L →
      gauge B x < successiveMinimum L B j →
        x ∈ Submodule.span ℤ
          ((fun i ↦ ((b i : L) : E)) '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) := by
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  obtain ⟨b, hb⟩ := exists_basis_mem_span_int_of_mem_span_real L rfl (fun i ↦ hvL i) hvind
  exact ⟨b, fun j x hxL hgx ↦ hb j x hxL
    (mem_span_of_gauge_lt_successiveMinimum L hB₀ hB₁ hB₂ hvL hvind hvg hxL hgx)⟩








 

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
 
private theorem bp74_existsUnique_of_eq {M N : Submodule ℤ E} (h : M = N) {F : Set E} {x : E}
    (hM : ∃! v : M, (v : E) + x ∈ F) : ∃! v : N, (v : E) + x ∈ F := by
  obtain ⟨u, hu, huq⟩ := hM
  refine ⟨⟨(u : E), h ▸ u.2⟩, hu, fun w hw ↦ ?_⟩
  have hwm : (w : E) ∈ M := h ▸ w.2
  have hwu : (⟨(w : E), hwm⟩ : M) = u := huq _ hw
  exact Subtype.ext (congrArg (fun z : M ↦ (z : E)) hwu)




 
private theorem bp74_exists_fundamentalDomain (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ F : Set E, MeasurableSet F ∧ (∀ x : E, ∃! v : L, (v : E) + x ∈ F) ∧ μ F ≠ ⊤ ∧
      (μ F).toReal = covolume L μ := by
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  set bZ := Module.Free.chooseBasis ℤ L with hbZ
  set bR := bZ.ofZLatticeBasis ℝ L with hbR
  have key : ∀ x : E, ∃! w : L, (w : E) + x ∈ ZSpan.fundamentalDomain bR := fun x ↦
    bp74_existsUnique_of_eq (bZ.ofZLatticeBasis_span ℝ)
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain bR x)
  refine ⟨ZSpan.fundamentalDomain bR, ZSpan.fundamentalDomain_measurableSet bR, key,
    (ZSpan.fundamentalDomain_isBounded bR).measure_lt_top.ne, ?_⟩
  rw [covolume_eq_measure_fundamentalDomain L μ (F := ZSpan.fundamentalDomain bR)
    (MeasureTheory.IsAddFundamentalDomain.mk'
      (ZSpan.fundamentalDomain_measurableSet bR).nullMeasurableSet key), measureReal_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

 
private theorem bp74_finrank_span_image_lt_le {m : ℕ} (v : Fin m → E) (j : ℕ) :
    finrank ℝ (Submodule.span ℝ (v '' {i : Fin m | (i : ℕ) < j})) ≤ j := by
  classical
  have himg : v '' {i : Fin m | (i : ℕ) < j}
      = (((Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < j)).image v : Finset E) : Set E) := by
    ext x
    simp [Set.mem_image]
  rw [himg]
  refine le_trans (finrank_span_finset_le_card _) (le_trans Finset.card_image_le ?_)
  refine le_trans (Finset.card_le_card_of_injOn (fun i : Fin m ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.2 (by simpa using hi)) Fin.val_injective.injOn) ?_
  simp























 
theorem prod_successiveMinimum_mul_measure_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    (∏ i ∈ Finset.range (finrank ℝ E), successiveMinimum L B i) * (μ B).toReal ≤
      2 ^ finrank ℝ E * covolume L μ := by
  classical
  obtain ⟨FL, hFLm, hFLfd, hFLfin, hFLcov⟩ := bp74_exists_fundamentalDomain L μ
  have h₀ : B ∈ 𝓝 (0 : E) := hB₀.mem_nhds_zero_of_symmetric hB₁ hB₂
  obtain ⟨v, hvL, hvind, hvg⟩ :=
    exists_linearIndependent_gauge_eq_successiveMinimum L hB₀ hB₁ hB₂ hB₃
  set lam : ℕ → ℝ := successiveMinimum L B
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn0 | hnpos
  · 
    have hsub : Subsingleton E := by
      rw [← Module.finrank_zero_iff (R := ℝ)]
      exact hn0
    obtain ⟨w, hw, -⟩ := hFLfd 0
    have h0F : (0 : E) ∈ FL := by
      rwa [show (w : E) + (0 : E) = 0 from Subsingleton.elim _ _] at hw
    have hBF : B ⊆ FL := fun x _ ↦ by
      rwa [show x = (0 : E) from Subsingleton.elim _ _]
    rw [hn0]
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, pow_zero]
    rw [← hFLcov]
    exact ENNReal.toReal_mono hFLfin (measure_mono hBF)
  
  have hCm : MeasurableSet (interior B) := isOpen_interior.measurableSet
  have hCc : Convex ℝ (interior B) := hB₀.interior
  have hmemC : ∀ t : ℝ, 0 < t → ∀ x : E, x ∈ t • interior B ↔ gauge B x < t := by
    intro t ht x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', ← gauge_lt_one_iff_mem_interior hB₀ h₀,
      gauge_smul_of_nonneg (inv_nonneg.2 ht.le), smul_eq_mul, inv_mul_lt_one₀ ht]
  have hvol : μ (interior B) = μ B := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc μ B ≤ μ (interior B ∪ frontier B) :=
          measure_mono fun x hx ↦ (em (x ∈ interior B)).imp id fun h ↦ ⟨subset_closure hx, h⟩
      _ ≤ μ (interior B) + μ (frontier B) := measure_union_le _ _
      _ = μ (interior B) := by rw [hB₀.addHaar_frontier μ, add_zero]
  have hAm : ∀ t : ℝ, MeasurableSet (t • interior B) := fun t ↦ hCm.const_smul₀ t
  
  have hpos : ∀ i, i < finrank ℝ E → 0 < lam i :=
    fun i hi ↦ successiveMinimum_pos L hB₀ hB₁ hB₂ hB₃ hi
  have hmono : ∀ i j : ℕ, i ≤ j → j < finrank ℝ E → lam i ≤ lam j :=
    fun i j hij hj ↦ successiveMinimum_le_of_le hij hj hB₀ hB₁ hB₂
  
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → Submodule ℤ E, ∀ j, Λ j =
      L ⊓ (Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j})).restrictScalars ℤ :=
    ⟨_, fun _ ↦ rfl⟩
  have hΛle : ∀ j, Λ j ≤ L := fun j ↦ (hΛ j).le.trans inf_le_left
  have hΛdisc : ∀ j, DiscreteTopology (Λ j) := fun j ↦ discreteTopology_of_le (hΛle j)
  have hΛrank : ∀ j, finrank ℤ (Λ j) ≤ j := by
    intro j
    rw [finrank_int_eq_finrank_real (hΛle j)]
    refine le_trans (Submodule.finrank_mono ?_) (bp74_finrank_span_image_lt_le v j)
    refine Submodule.span_le.2 fun x hx ↦ ?_
    rw [hΛ j] at hx
    exact (Submodule.mem_inf.1 hx).2
  have hΛ0 : Λ 0 = ⊥ := by
    rw [hΛ 0]
    simp
  
  have hsep : ∀ (j : ℕ) (t : ℝ), 0 < t → 2 * t ≤ lam j →
      ∀ x ∈ t • interior B, ∀ y ∈ t • interior B, x - y ∈ L → x - y ∈ Λ j := by
    intro j t ht hlt x hx y hy hxy
    have hgx : gauge B x < t := (hmemC t ht x).1 hx
    have hgy : gauge B y < t := (hmemC t ht y).1 hy
    have hadd := gauge_add_le hB₀ (absorbent_nhds_zero h₀) x (-y)
    rw [gauge_neg hB₁] at hadd
    have hg : gauge B (x - y) < lam j := by
      rw [sub_eq_add_neg]
      linarith
    have hspan : x - y ∈ Submodule.span ℝ (v '' {i : Fin (finrank ℝ E) | (i : ℕ) < j}) :=
      mem_span_of_gauge_lt_successiveMinimum L hB₀ hB₁ hB₂ hvL hvind hvg (j := j) hxy hg
    rw [hΛ j]
    exact Submodule.mem_inf.2 ⟨hxy, (Submodule.restrictScalars_mem ℤ _ _).2 hspan⟩
  
  have hLcount : Countable L := countable_of_discreteTopology L
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ≥0∞, ∀ j,
      M j = μ (FL ∩ ((lam j / 2) • interior B + (L : Set E))) := ⟨_, fun _ ↦ rfl⟩
  have hbotfd : ∀ x : E, ∃! w : (⊥ : Submodule ℤ E), (w : E) + x ∈ (univ : Set E) :=
    fun _ ↦ ⟨0, Set.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  
  have hbase : M 0 = ENNReal.ofReal ((lam 0 / 2) ^ finrank ℝ E) * μ (interior B) := by
    have h0 : 0 < lam 0 := hpos 0 hnpos
    have hsep0 : ∀ x ∈ (lam 0 / 2) • interior B, ∀ y ∈ (lam 0 / 2) • interior B,
        x - y ∈ L → x - y ∈ (⊥ : Submodule ℤ E) := by
      intro x hx y hy hxy
      rw [← hΛ0]
      exact hsep 0 (lam 0 / 2) (by positivity) (by linarith) x hx y hy hxy
    have heq := measure_inter_add_eq_of_separated μ (bot_le : (⊥ : Submodule ℤ E) ≤ L)
      hbotfd hFLfd MeasurableSet.univ hFLm hFLfin (hAm (lam 0 / 2)) hsep0
    have hz : (lam 0 / 2) • interior B + ((⊥ : Submodule ℤ E) : Set E)
        = (lam 0 / 2) • interior B := by simp
    rw [hM, ← heq, Set.univ_inter, hz, Measure.addHaar_smul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (lam 0 / 2) ^ finrank ℝ E)]
  
  have hstep : ∀ j, 1 ≤ j → j < finrank ℝ E →
      ENNReal.ofReal ((lam j / lam (j - 1)) ^ (finrank ℝ E - j)) * M (j - 1) ≤ M j := by
    intro j hj1 hjn
    have hjm : j - 1 < finrank ℝ E := by omega
    have hp1 : 0 < lam (j - 1) := hpos _ hjm
    have hpj : 0 < lam j := hpos _ hjn
    have hle : lam (j - 1) ≤ lam j := hmono _ _ (by omega) hjn
    have hs1 : 1 ≤ lam j / lam (j - 1) := (one_le_div hp1).2 hle
    have hsA : (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B)
        = (lam j / 2) • interior B := by
      rw [smul_smul]
      congr 1
      field_simp
    have hd : DiscreteTopology (Λ j) := hΛdisc j
    have hsepA : ∀ x ∈ (lam (j - 1) / 2) • interior B, ∀ y ∈ (lam (j - 1) / 2) • interior B,
        x - y ∈ L → x - y ∈ Λ j :=
      hsep j (lam (j - 1) / 2) (by positivity) (by linarith)
    have hsepB : ∀ x ∈ (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B),
        ∀ y ∈ (lam j / lam (j - 1)) • ((lam (j - 1) / 2) • interior B),
        x - y ∈ L → x - y ∈ Λ j := by
      rw [hsA]
      exact hsep j (lam j / 2) (by positivity) (by linarith)
    have hkey := pow_mul_measure_inter_add_le μ (hΛle j) hFLfd hFLm hFLfin
      (hAm (lam (j - 1) / 2)) (hCc.smul _) hs1 hsepA hsepB
    rw [hsA] at hkey
    rw [hM (j - 1), hM j]
    refine le_trans (mul_le_mul_left ?_ _) hkey
    have hrk := hΛrank j
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hs1 (by omega))
  
  have hchain : ∀ j, j < finrank ℝ E →
      ENNReal.ofReal ((∏ i ∈ Finset.range (j + 1), lam i) * lam j ^ (finrank ℝ E - 1 - j)) *
          μ (interior B) ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * M j := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : 0 < lam 0 := hpos 0 hnpos
      have hlhs : lam 0 * lam 0 ^ (finrank ℝ E - 1 - 0)
          = 2 ^ finrank ℝ E * (lam 0 / 2) ^ finrank ℝ E := by
        rw [Nat.sub_zero, ← pow_succ', show finrank ℝ E - 1 + 1 = finrank ℝ E from by omega,
          div_pow]
        field_simp
      rw [hbase, Finset.prod_range_one, hlhs, ENNReal.ofReal_mul (by positivity), mul_assoc]
    | succ k ih =>
      intro hk
      have hkn : k < finrank ℝ E := by omega
      have hkpos : 0 < lam k := hpos k hkn
      have hk1pos : 0 < lam (k + 1) := hpos (k + 1) hk
      have hprodnn : (0:ℝ) ≤ ∏ i ∈ Finset.range (k + 1), lam i :=
        Finset.prod_nonneg fun i hi ↦ (hpos i (by have := Finset.mem_range.1 hi; omega)).le
      have e2 : finrank ℝ E - 1 - (k + 1) + 1 = finrank ℝ E - (k + 1) := by omega
      have hL2 : (∏ i ∈ Finset.range (k + 1 + 1), lam i) *
            lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))
          = (∏ i ∈ Finset.range (k + 1), lam i) * lam (k + 1) ^ (finrank ℝ E - (k + 1)) := by
        rw [Finset.prod_range_succ, mul_assoc, ← pow_succ', e2]
      have hR2 : ((∏ i ∈ Finset.range (k + 1), lam i) * lam k ^ (finrank ℝ E - 1 - k)) *
            (lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))
          = (∏ i ∈ Finset.range (k + 1), lam i) * lam (k + 1) ^ (finrank ℝ E - (k + 1)) := by
        rw [show finrank ℝ E - 1 - k = finrank ℝ E - (k + 1) from by omega, div_pow]
        field_simp
      have hQ : (∏ i ∈ Finset.range (k + 1 + 1), lam i) *
            lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))
          = ((∏ i ∈ Finset.range (k + 1), lam i) * lam k ^ (finrank ℝ E - 1 - k)) *
            (lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1)) := hL2.trans hR2.symm
      have hstep' : ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) * M k
          ≤ M (k + 1) := by simpa using hstep (k + 1) (by omega) hk
      calc ENNReal.ofReal ((∏ i ∈ Finset.range (k + 1 + 1), lam i) *
              lam (k + 1) ^ (finrank ℝ E - 1 - (k + 1))) * μ (interior B)
          = ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) *
              (ENNReal.ofReal ((∏ i ∈ Finset.range (k + 1), lam i) *
                lam k ^ (finrank ℝ E - 1 - k)) * μ (interior B)) := by
            rw [hQ, ENNReal.ofReal_mul (by positivity)]
            ring
        _ ≤ ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) *
              (ENNReal.ofReal (2 ^ finrank ℝ E) * M k) := mul_le_mul_right (ih hkn) _
        _ = ENNReal.ofReal (2 ^ finrank ℝ E) *
              (ENNReal.ofReal ((lam (k + 1) / lam k) ^ (finrank ℝ E - (k + 1))) * M k) := by ring
        _ ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * M (k + 1) := mul_le_mul_right hstep' _
  
  have hfin := hchain (finrank ℝ E - 1) (by omega)
  rw [show finrank ℝ E - 1 + 1 = finrank ℝ E from by omega, Nat.sub_self, pow_zero, mul_one] at hfin
  have hMle : M (finrank ℝ E - 1) ≤ μ FL := by
    rw [hM]
    exact measure_mono Set.inter_subset_left
  have hprodnn : (0:ℝ) ≤ ∏ i ∈ Finset.range (finrank ℝ E), lam i :=
    Finset.prod_nonneg fun i hi ↦ (hpos i (Finset.mem_range.1 hi)).le
  have hle2 : ENNReal.ofReal (∏ i ∈ Finset.range (finrank ℝ E), lam i) * μ B
      ≤ ENNReal.ofReal (2 ^ finrank ℝ E) * μ FL := by
    rw [← hvol]
    exact le_trans hfin (mul_le_mul_right hMle _)
  have hBfin : μ B ≠ ⊤ := hB₃.measure_lt_top.ne
  have hcalc := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFLfin) hle2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hprodnn,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 ^ finrank ℝ E), hFLcov] at hcalc
  exact hcalc

end ZLattice






 

section Examples




 
example : ∃ (B : Set (ℝ × ℝ)) (x : ℝ × ℝ) (c : ℝ), Convex ℝ B ∧ (∀ y ∈ B, -y ∈ B) ∧
    Bornology.IsBounded B ∧ (interior B).Nonempty ∧ 0 < c ∧ c < 1 ∧ x ∈ B ∧
    ((c * x.1, x.2) : ℝ × ℝ) ∉ B := by
  have combo : ∀ {a b s t r : ℝ}, |a| ≤ r → |b| ≤ r → 0 ≤ s → 0 ≤ t → s + t = 1 →
      |s * a + t * b| ≤ r := by
    intro a b s t r ha hb hs ht hst
    calc |s * a + t * b| ≤ |s * a| + |t * b| := abs_add_le _ _
      _ = s * |a| + t * |b| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * r + t * r := by nlinarith
      _ = r := by rw [← add_mul, hst, one_mul]
  refine ⟨{p : ℝ × ℝ | |p.1| ≤ 1 ∧ |19 * p.1 - 20 * p.2| ≤ 1}, (1, 19 / 20), 9 / 10, ?_, ?_, ?_,
    ?_, by norm_num, by norm_num, by norm_num, by norm_num [abs_le]⟩
  · rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ s t hs ht hst
    refine ⟨?_, ?_⟩
    · change |s * x.1 + t * y.1| ≤ 1
      exact combo hx1 hy1 hs ht hst
    · change |19 * (s * x.1 + t * y.1) - 20 * (s * x.2 + t * y.2)| ≤ 1
      have h : 19 * (s * x.1 + t * y.1) - 20 * (s * x.2 + t * y.2)
          = s * (19 * x.1 - 20 * x.2) + t * (19 * y.1 - 20 * y.2) := by ring
      rw [h]
      exact combo hx2 hy2 hs ht hst
  · rintro y ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · change |(-y.1 : ℝ)| ≤ 1
      simpa using hy1
    · change |19 * (-y.1) - 20 * (-y.2)| ≤ 1
      have h : 19 * (-y.1) - 20 * (-y.2) = -(19 * y.1 - 20 * y.2) := by ring
      rw [h, abs_neg]
      exact hy2
  · refine Bornology.IsBounded.subset
      (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)) ?_
    rintro p ⟨h1, h2⟩
    rw [abs_le] at h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff,
      abs_le, abs_le]
    refine ⟨⟨h1a, h1b⟩, ?_, ?_⟩ <;> linarith
  · refine ⟨0, ?_⟩
    have hsub : ∀ p : ℝ × ℝ, p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 39) →
        p ∈ {p : ℝ × ℝ | |p.1| ≤ 1 ∧ |19 * p.1 - 20 * p.2| ≤ 1} := by
      intro p hp
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hp
      obtain ⟨hp1, hp2⟩ := hp
      rw [abs_lt] at hp1 hp2
      obtain ⟨h1a, h1b⟩ := hp1
      obtain ⟨h2a, h2b⟩ := hp2
      exact ⟨by rw [abs_le]; constructor <;> linarith,
        by rw [abs_le]; constructor <;> linarith⟩
    exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))

end Examples
end
end BaysSec_74
