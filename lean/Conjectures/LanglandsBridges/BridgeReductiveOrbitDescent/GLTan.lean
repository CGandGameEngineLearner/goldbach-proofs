import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.PD

noncomputable section
namespace ODesc
open MvPolynomial Module
variable {k σ : Type} [Field k] [Fintype σ] {r n m : ℕ}

private theorem glSum {ι : Type} [Fintype ι] (p : ι → MvPolynomial σ k) (x v : σ → k) :
    pd (∑ i, p i) x v = ∑ i, pd (p i) x v := by
  simp only [pd, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem glDet (M : Matrix (Fin (r+1)) (Fin (r+1)) (MvPolynomial σ k)) (x v : σ → k)
    (hz : ∀ i, eval x (M i 0) = 0)
    (hd : ∀ i, pd (M i 0) x v = if i = 0 then 1 else 0)
    (he : ∀ i j : Fin r, eval x (M i.succ j.succ) = if i = j then 1 else 0) :
    pd M.det x v = 1 := by
  have hm : (eval x).mapMatrix (M.submatrix (0 : Fin (r+1)).succAbove Fin.succ) = 1 := by
    ext i j
    simp [RingHom.mapMatrix_apply, he, Matrix.one_apply]
  rw [Matrix.det_succ_column_zero, glSum, Finset.sum_eq_single (0 : Fin (r+1))]
  · rw [pd_mul, pd_mul, hz, hd, RingHom.map_det, hm]
    simp [hz]
  · intro i _ hi
    simp [pd_mul, hz, hd, hi]
  · simp

private theorem glRow (f : (σ → k) →ₗ[k] k) (x v : σ → k) :
    ∃ p : MvPolynomial σ k, (∀ y, eval y p = f y - f x) ∧ pd p x v = f v := by
  let b := Pi.basisFun k σ
  have eq (y : σ → k) : ∑ i, y i * f (b i) = f y := by
    simpa [b] using congrArg f (b.sum_repr y)
  refine ⟨(∑ i, X i * C (f (b i))) + C (-f x), ?_, ?_⟩
  · intro y
    simp [eq, sub_eq_add_neg]
  · rw [pd_add, pd_C]
    simp [glSum, pd_mul, pd_C, pd_X, eq]

omit [Fintype σ] in
private theorem glRows (S : Submodule k (σ → k)) (v : σ → k) (hv : v ∉ S)
    (b : Basis (Fin r) k S) :
    ∃ f : Fin (r+1) → ((σ → k) →ₗ[k] k),
      (∀ i, f i v = if i = 0 then 1 else 0) ∧
      (∀ i j : Fin r, f i.succ (b j) = if i = j then 1 else 0) := by
  obtain ⟨g, hg, hS⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨u, hu⟩ := b.equivFun.toLinearMap.exists_extend
  let a := (g v)⁻¹ • g
  have ha : a v = 1 := by simp [a, hg]
  let c (i : Fin r) : (σ → k) →ₗ[k] k := (LinearMap.proj i).comp u
  refine ⟨Fin.cons a (fun i => c i - c i v • a), ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ j => simp [ha]
  · intro i j
    have h1 : g (b j) = 0 := hS (b j).property
    have h2 : u (b j) = b.equivFun (b j) := LinearMap.congr_fun hu (b j)
    simp [c, a, h1, h2, Basis.equivFun_self, eq_comm]

private theorem glMinor (S : Set (σ → k)) (x v : σ → k) (ht : Tang S x v)
    (W : Submodule k (σ → k)) (b : Basis (Fin r) k W) (hr : r = finrank k W)
    (T : Fin r → (σ → k) →ₗ[k] (σ → k))
    (h : ∀ y ∈ S, ∃ g : (σ → k) →ₗ[k] (σ → k), y - x ∈ LinearMap.range (g.comp W.subtype) ∧
      ∀ j, T j y - T j x + (b j : σ → k) ∈ LinearMap.range (g.comp W.subtype)) :
    v ∈ W := by
  by_contra hv
  obtain ⟨f, hf, he⟩ := glRows W v hv b
  choose P hP dP using fun i => glRow (f i) x v
  choose Q hQ _ using fun i j => glRow ((f i).comp (T j)) x v
  let M : Matrix (Fin (r+1)) (Fin (r+1)) (MvPolynomial σ k) :=
    Matrix.of fun i => Fin.cons (P i) (fun j => Q i j + C (f i (b j)))
  have d : pd M.det x v = 1 := by
    apply glDet
    · intro i
      simp [M, hP]
    · intro i
      simp [M, dP, hf]
    · intro i j
      simp [M, hQ, he]
  suffices Van S M.det from one_ne_zero (d.symm.trans (ht _ this))
  intro y hy
  obtain ⟨g, h0, h1⟩ := h y hy
  let u : Fin (r+1) → (σ → k) := Fin.cons (y - x) (fun j => T j y - T j x + (b j : σ → k))
  have hu (i) : u i ∈ LinearMap.range (g.comp W.subtype) := by
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => simpa [u] using h1 j
  choose w hw using hu
  rw [RingHom.map_det]
  by_contra hn
  have hi := Matrix.linearIndependent_cols_of_det_ne_zero hn
  have eq : ((eval y).mapMatrix M).col = ⇑((LinearMap.pi f).comp (g.comp W.subtype)) ∘ w := by
    funext j i
    change eval y (M i j) = f i ((g.comp W.subtype) (w j))
    rw [hw]
    cases j using Fin.cases with
    | zero => simp [M, hP, u]
    | succ j => simp [M, hQ, u]
  rw [eq] at hi
  have hh := (LinearIndependent.of_comp _ hi).fintype_card_le_finrank
  rw [Fintype.card_fin, ← hr] at hh
  exact Nat.not_succ_le_self _ hh

private def glM (x : TX n m → k) (i : Fin m) : Mat k n :=
  Matrix.of fun a b => x (i,a,b)

omit [Field k] in
private theorem glExt {x y : TX n m → k} (h : ∀ i, glM x i = glM y i) : x = y := by
  funext ⟨i,a,b⟩
  exact congrArg (fun M : Mat k n => M a b) (h i)

private theorem glAdd (x y : TX n m → k) (i : Fin m) :
    glM (x+y) i = glM x i + glM y i := rfl
private theorem glSub (x y : TX n m → k) (i : Fin m) :
    glM (x-y) i = glM x i - glM y i := rfl
private theorem glSmul (c : k) (x : TX n m → k) (i : Fin m) :
    glM (c • x) i = c • glM x i := rfl

private def glL (g : Mat k n) : (TX n m → k) →ₗ[k] (TX n m → k) where
  toFun x := tup fun i => g * glM x i
  map_add' x y := by
    apply glExt
    intro i
    change g * glM (x+y) i = g * glM x i + g * glM y i
    rw [glAdd, mul_add]
  map_smul' c x := by
    apply glExt
    intro i
    change g * glM (c • x) i = c • (g * glM x i)
    rw [glSmul, Matrix.mul_smul]

private def glR (g : Mat k n) : (TX n m → k) →ₗ[k] (TX n m → k) where
  toFun x := tup fun i => glM x i * g
  map_add' x y := by
    apply glExt
    intro i
    change glM (x+y) i * g = glM x i * g + glM y i * g
    rw [glAdd, add_mul]
  map_smul' c x := by
    apply glExt
    intro i
    change glM (c • x) i * g = c • (glM x i * g)
    rw [glSmul, Matrix.smul_mul]

private def glC (x : TX n m → k) : Mat k n →ₗ[k] (TX n m → k) where
  toFun z := tup fun i => glM x i * z - z * glM x i
  map_add' z w := by
    apply glExt
    intro i
    change glM x i * (z+w) - (z+w) * glM x i =
      glM x i * z - z * glM x i + (glM x i * w - w * glM x i)
    rw [mul_add, add_mul]
    abel
  map_smul' c z := by
    apply glExt
    intro i
    change glM x i * (c • z) - (c • z) * glM x i = c • (glM x i * z - z * glM x i)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private theorem glConj (A : Fin m → Mat k n) {x y : TX n m → k}
    (hx : x ∈ orb ⊤ A) (hy : y ∈ orb ⊤ A) :
    ∃ g : (Mat k n)ˣ, ∀ i, glM y i = g.val * glM x i * (↑(g⁻¹) : Mat k n) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨b.val * a.val⁻¹, fun i => ?_⟩
  change conjT b.val A i = _ * conjT a.val A i * _
  simp [conjT, mul_assoc]

private theorem glCol (x y : TX n m → k) (g : (Mat k n)ˣ)
    (h : ∀ i, glM y i = g.val * glM x i * (↑(g⁻¹) : Mat k n)) (z : Mat k n) :
    glR z y - glR z x + glC x z ∈
      LinearMap.range ((glL g.val).comp (LinearMap.range (glC x)).subtype) := by
  let w := (↑(g⁻¹) : Mat k n) * z
  refine ⟨⟨glC x w, w, rfl⟩, ?_⟩
  apply glExt
  intro i
  change g.val * (glM x i * w - w * glM x i) =
    glM y i * z - glM x i * z + (glM x i * z - z * glM x i)
  rw [h, mul_sub]
  simp [w, mul_assoc]

theorem glTan {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n m : ℕ} (A : Fin m → Mat k n)
    (x v : TX n m → k) (hx : x ∈ orb ⊤ A) (ht : Tang (orb ⊤ A) x v) :
    ∃ X : Mat k n, ∀ i a b, v (i,a,b) =
      (X * Matrix.of (fun u w => x (i,u,w)) - Matrix.of (fun u w => x (i,u,w)) * X) a b := by
  let W := LinearMap.range (glC x)
  let b := finBasis k W
  choose z hz using fun j => (b j).property
  have hv : v ∈ W := by
    apply glMinor _ _ _ ht W b rfl (fun j => glR (z j))
    intro y hy
    obtain ⟨g, hg⟩ := glConj A hx hy
    refine ⟨glL g.val, ?_, ?_⟩
    · have er (t : TX n m → k) : glR 1 t = t := by
        apply glExt
        intro i
        exact mul_one (glM t i)
      have ec : glC x 1 = 0 := by
        apply glExt
        intro i
        change glM x i * 1 - 1 * glM x i = 0
        simp
      simpa only [er, ec, add_zero] using glCol x y g hg 1
    · intro j
      rw [← hz j]
      exact glCol x y g hg _
  obtain ⟨w, rfl⟩ := hv
  refine ⟨-w, fun i a c => ?_⟩
  change (glM x i * w - w * glM x i) a c = (-w * glM x i - glM x i * -w) a c
  rw [neg_mul, mul_neg, neg_sub_neg]

end ODesc
