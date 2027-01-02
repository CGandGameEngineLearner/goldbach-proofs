import Mathlib
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Local
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Finite

/-!
Shapiro corestriction for torus Weil 1-cocycles, matrix trace realization,
local Frobenius orbit products, and two-place Chebotarev patching.
-/

namespace TorusWeilTrace
noncomputable section

open TcV LB4

abbrev DualY (r : ℕ) := TcV.Y r

section MatrixTrace

variable {k Γ : Type} [Field k] [Group Γ] {n : ℕ}

def permMat (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => if i = τ g j then 1 else 0

def actMat (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (a : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => a (τ g⁻¹ i) (τ g⁻¹ j)

theorem permMat_one (τ : Γ →* Equiv.Perm (Fin n)) :
    permMat (k := k) τ 1 = 1 := by
  ext i j
  simp [permMat, Matrix.one_apply]

theorem permMat_mul (τ : Γ →* Equiv.Perm (Fin n)) (g h : Γ) :
    permMat (k := k) τ g * permMat τ h = permMat τ (g * h) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [permMat, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul, Equiv.Perm.mul_apply]

theorem permMat_inv_mul (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) :
    permMat (k := k) τ g⁻¹ * permMat τ g = 1 := by
  rw [permMat_mul, inv_mul_cancel, permMat_one]

theorem permMat_mul_inv (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) :
    permMat (k := k) τ g * permMat τ g⁻¹ = 1 := by
  rw [permMat_mul, mul_inv_cancel, permMat_one]

theorem permMat_act_mul (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (a : Matrix (Fin n) (Fin n) k) :
    permMat τ g * a = actMat τ g a * permMat τ g := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 : (∑ l, permMat (k := k) τ g i l * a l j) = a (τ g⁻¹ i) j := by
    rw [Finset.sum_eq_single (τ g⁻¹ i)]
    · simp [permMat]
    · intro l _ hl
      have hne : i ≠ τ g l := fun he => hl (by
        rw [he, map_inv]
        exact (Equiv.symm_apply_apply (τ g) l).symm)
      simp [permMat, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : (∑ l, actMat τ g a i l * permMat τ g l j) = actMat τ g a i (τ g j) := by
    rw [Finset.sum_eq_single (τ g j)]
    · simp [permMat]
    · intro l _ hl
      simp [permMat, hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [h1, h2, actMat, Matrix.of_apply, map_inv]
  exact congrArg (a ((τ g)⁻¹ i)) (Equiv.symm_apply_apply (τ g) j).symm

omit [Field k] in
theorem actMat_eq_rot (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (a : Matrix (Fin n) (Fin n) k) :
    actMat τ g a = TcV.rot (τ g⁻¹) a := rfl

theorem actMat_mul (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (a b : Matrix (Fin n) (Fin n) k) :
    actMat τ g (a * b) = actMat τ g a * actMat τ g b := by
  ext i j
  simp only [actMat, Matrix.of_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (τ g⁻¹) (fun l => a (τ g⁻¹ i) l * b l (τ g⁻¹ j))).symm

theorem actMat_one (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ) :
    actMat τ g (1 : Matrix (Fin n) (Fin n) k) = 1 := by
  ext i j
  simp only [actMat, Matrix.of_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

omit [Field k] in
theorem actMat_of_one (τ : Γ →* Equiv.Perm (Fin n)) {g : Γ} (hg : τ g = 1)
    (a : Matrix (Fin n) (Fin n) k) : actMat τ g a = a := by
  ext i j
  simp [actMat, map_inv, hg]

theorem trace_twisted_conj (τ : Γ →* Equiv.Perm (Fin n)) (g : Γ)
    (a b x : (Matrix (Fin n) (Fin n) k)ˣ)
    (h : b.val = a.val * x.val * actMat τ g a.inv) :
    Matrix.trace (b.val * permMat τ g) = Matrix.trace (x.val * permMat τ g) := by
  have heq : b.val * permMat τ g = a.val * (x.val * permMat τ g) * a.inv := by
    rw [h, Matrix.mul_assoc, Matrix.mul_assoc, ← permMat_act_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_assoc a.val]
  rw [heq, Matrix.trace_mul_cycle, a.inv_val, Matrix.one_mul]

theorem cocycle_word_prod {W : Set Γ} (hW1 : (1 : Γ) ∈ W)
    (hWm : ∀ g ∈ W, ∀ h ∈ W, g * h ∈ W)
    (τ : Γ →* Equiv.Perm (Fin n))
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    (ρ : Γ → L) (hρ1 : ρ 1 = 1)
    (hρm : ∀ g ∈ W, ∀ h ∈ W,
      (ρ (g * h)).val.val = (ρ g).val.val * actMat τ g (ρ h).val.val)
    {m : ℕ} (y : Fin m → Γ) (hy : ∀ i, y i ∈ W) (w : List (Fin m)) :
    (w.map (fun i => (ρ (y i)).val.val * permMat τ (y i))).prod =
      (ρ ((w.map y).prod)).val.val * permMat τ ((w.map y).prod) := by
  induction w with
  | nil =>
    simp [hρ1, permMat_one]
  | cons a t ih =>
    have htW : (t.map y).prod ∈ W := by
      clear ih
      induction t with
      | nil => simpa using hW1
      | cons b s ihs =>
        simp only [List.map_cons, List.prod_cons]
        exact hWm _ (hy b) _ ihs
    simp only [List.map_cons, List.prod_cons, ih]
    rw [Matrix.mul_assoc (ρ (y a)).val.val, ← Matrix.mul_assoc (permMat τ (y a)),
      permMat_act_mul, Matrix.mul_assoc, permMat_mul, ← Matrix.mul_assoc,
      ← hρm (y a) (hy a) _ htW]

theorem cocycle_conj_trace {W : Set Γ}
    (hWm : ∀ g ∈ W, ∀ h ∈ W, g * h ∈ W)
    (hWi : ∀ g ∈ W, g⁻¹ ∈ W)
    (τ : Γ →* Equiv.Perm (Fin n))
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    (ρ : Γ → L) (hρ1 : ρ 1 = 1)
    (hρm : ∀ g ∈ W, ∀ h ∈ W,
      (ρ (g * h)).val.val = (ρ g).val.val * actMat τ g (ρ h).val.val)
    {a g : Γ} (ha : a ∈ W) (hg : g ∈ W) :
    Matrix.trace ((ρ (a * g * a⁻¹)).val.val * permMat τ (a * g * a⁻¹)) =
      Matrix.trace ((ρ g).val.val * permMat τ g) := by
  let M (x : Γ) : Matrix (Fin n) (Fin n) k := (ρ x).val.val * permMat τ x
  have hmul (x y : Γ) (hx : x ∈ W) (hy : y ∈ W) : M (x * y) = M x * M y := by
    dsimp only [M]
    rw [hρm x hx y hy, ← permMat_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (ρ x).val.val,
      ← permMat_act_mul, ← Matrix.mul_assoc, Matrix.mul_assoc]
  have hone : M 1 = 1 := by
    dsimp only [M]
    rw [hρ1, permMat_one]
    simp
  have hinv : M a⁻¹ * M a = 1 := by
    rw [← hmul _ _ (hWi a ha) ha, inv_mul_cancel, hone]
  change Matrix.trace (M (a * g * a⁻¹)) = Matrix.trace (M g)
  rw [hmul (a * g) a⁻¹ (hWm a ha g hg) (hWi a ha), hmul a g ha hg,
    Matrix.trace_mul_cycle, hinv, Matrix.one_mul]

end MatrixTrace

section Shapiro

variable {F k : Type} [Field F] [Field k] {n r p : ℕ}

def shapiroSplit (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    (s : Gal(L₀/F) → Aut F) (g : Aut F) (δ : Gal(L₀/F)) : Aut F :=
  (s (AlgEquiv.restrictNormalHom L₀ g * δ))⁻¹ * g * s δ

theorem shapiroSplit_mem_fixing (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    (s : Gal(L₀/F) → Aut F)
    (hs : ∀ δ : Gal(L₀/F), AlgEquiv.restrictNormalHom L₀ (s δ) = δ)
    (g : Aut F) (δ : Gal(L₀/F)) :
    shapiroSplit L₀ s g δ ∈ L₀.fixingSubgroup := by
  rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker]
  simp only [shapiroSplit, map_mul, map_inv, hs]
  group

theorem shapiroSplit_mem_weil (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    (s : Gal(L₀/F) → Aut F)
    (hsW : ∀ δ : Gal(L₀/F), s δ ∈ Weil p F)
    {g : Aut F} (hg : g ∈ Weil p F) (δ : Gal(L₀/F)) :
    shapiroSplit L₀ s g δ ∈ Weil p F := by
  have hinv (x : Aut F) (hx : x ∈ Weil p F) : x⁻¹ ∈ Weil p F := by
    rcases hx with ⟨d, hd | hd⟩
    · exact ⟨d, Or.inr (by simpa using hd)⟩
    · exact ⟨d, Or.inl (by simpa using hd)⟩
  exact weil_mul (weil_mul (hinv _ (hsW _)) hg) (hsW δ)

theorem shapiroSplit_one (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    (s : Gal(L₀/F) → Aut F) (δ : Gal(L₀/F)) :
    shapiroSplit L₀ s 1 δ = 1 := by
  simp [shapiroSplit]

theorem shapiroSplit_mul (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    (s : Gal(L₀/F) → Aut F) (g₁ g₂ : Aut F) (δ : Gal(L₀/F)) :
    shapiroSplit L₀ s (g₁ * g₂) δ =
      shapiroSplit L₀ s g₁ (AlgEquiv.restrictNormalHom L₀ g₂ * δ) *
        shapiroSplit L₀ s g₂ δ := by
  simp only [shapiroSplit, map_mul, mul_assoc]
  group

theorem shapiroSplit_pow (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    (s : Gal(L₀/F) → Aut F) (g : Aut F) (δ : Gal(L₀/F)) (m : ℕ) :
    shapiroSplit L₀ s (g ^ m) δ =
      ((List.range m).reverse.map fun i =>
        shapiroSplit L₀ s g ((AlgEquiv.restrictNormalHom L₀ g) ^ i * δ)).prod := by
  induction m with
  | zero => simp [shapiroSplit_one]
  | succ m ih =>
    rw [pow_succ', shapiroSplit_mul, map_pow, ih, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton]

theorem shapiroSplit_of_fixing (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    (s : Gal(L₀/F) → Aut F) {g : Aut F} (hg : g ∈ L₀.fixingSubgroup) (δ : Gal(L₀/F)) :
    shapiroSplit L₀ s g δ = (s δ)⁻¹ * g * s δ := by
  have hr : AlgEquiv.restrictNormalHom L₀ g = 1 := by
    rw [← MonoidHom.mem_ker, L₀.restrictNormalHom_ker]
    exact hg
  simp [shapiroSplit, hr]

def evalEta (η : Fin r → Aut F → kˣ) (h : Aut F) (μ : DualY r) : kˣ :=
  ∏ j : Fin r, (η j h) ^ (μ (Pi.single j 1))

theorem evalEta_add (η : Fin r → Aut F → kˣ) (h : Aut F) (μ ν : DualY r) :
    evalEta η h (μ + ν) = evalEta η h μ * evalEta η h ν := by
  simp only [evalEta, AddMonoidHom.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem evalEta_mul (η : Fin r → Aut F → kˣ) {h₁ h₂ : Aut F}
    (hη : ∀ j, η j (h₁ * h₂) = η j h₁ * η j h₂) (μ : DualY r) :
    evalEta η (h₁ * h₂) μ = evalEta η h₁ μ * evalEta η h₂ μ := by
  simp only [evalEta, hη, mul_zpow, Finset.prod_mul_distrib]

theorem evalEta_one (η : Fin r → Aut F → kˣ) (hη1 : ∀ j, η j 1 = 1) (μ : DualY r) :
    evalEta η 1 μ = 1 := by
  simp [evalEta, hη1]

def shapiroCocycle (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    [Fintype Gal(L₀/F)] (a : Action F r) (s : Gal(L₀/F) → Aut F)
    (η : Fin r → Aut F → kˣ) (g : Aut F) (μ : DualY r) : kˣ :=
  ∏ δ : Gal(L₀/F),
    evalEta η (shapiroSplit L₀ s g δ)
      (TcV.pull (a (s (AlgEquiv.restrictNormalHom L₀ g * δ))) μ)

theorem shapiroCocycle_add (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    [Fintype Gal(L₀/F)] (a : Action F r) (s : Gal(L₀/F) → Aut F)
    (η : Fin r → Aut F → kˣ) (g : Aut F) (μ ν : DualY r) :
    shapiroCocycle L₀ a s η g (μ + ν) =
      shapiroCocycle L₀ a s η g μ * shapiroCocycle L₀ a s η g ν := by
  simp only [shapiroCocycle, TcV.pull_add, evalEta_add, Finset.prod_mul_distrib]

theorem shapiroCocycle_one (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    [Fintype Gal(L₀/F)] (a : Action F r) (s : Gal(L₀/F) → Aut F)
    (η : Fin r → Aut F → kˣ) (hη1 : ∀ j, η j 1 = 1) (μ : DualY r) :
    shapiroCocycle L₀ a s η 1 μ = 1 := by
  simp [shapiroCocycle, shapiroSplit_one, evalEta_one η hη1]

theorem shapiroCocycle_mul (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    [Fintype Gal(L₀/F)] (a : Action F r)
    (haL : ∀ g : Aut F, g ∈ L₀.fixingSubgroup → a g = 1)
    (s : Gal(L₀/F) → Aut F)
    (hs : ∀ δ : Gal(L₀/F), AlgEquiv.restrictNormalHom L₀ (s δ) = δ)
    (hsW : ∀ δ : Gal(L₀/F), s δ ∈ Weil p F)
    (η : Fin r → Aut F → kˣ)
    (hηm : ∀ j, ∀ h₁ ∈ Weil p F, ∀ h₂ ∈ Weil p F,
      h₁ ∈ L₀.fixingSubgroup → h₂ ∈ L₀.fixingSubgroup → η j (h₁ * h₂) = η j h₁ * η j h₂)
    {g₁ g₂ : Aut F} (hg₁ : g₁ ∈ Weil p F) (hg₂ : g₂ ∈ Weil p F) (μ : DualY r) :
    shapiroCocycle L₀ a s η (g₁ * g₂) μ =
      shapiroCocycle L₀ a s η g₁ μ * shapiroCocycle L₀ a s η g₂ (TcV.pull (a g₁) μ) := by
  classical
  let r₀ : Aut F →* Gal(L₀/F) := AlgEquiv.restrictNormalHom L₀
  have h1 : ∀ δ : Gal(L₀/F),
      evalEta η (shapiroSplit L₀ s (g₁ * g₂) δ) (TcV.pull (a (s (r₀ (g₁ * g₂) * δ))) μ) =
      evalEta η (shapiroSplit L₀ s g₁ (r₀ g₂ * δ)) (TcV.pull (a (s (r₀ g₁ * (r₀ g₂ * δ)))) μ) *
      evalEta η (shapiroSplit L₀ s g₂ δ) (TcV.pull (a (s (r₀ g₂ * δ))) (TcV.pull (a g₁) μ)) := by
    intro δ
    rw [shapiroSplit_mul, evalEta_mul η (fun j => hηm j _
      (shapiroSplit_mem_weil L₀ s hsW hg₁ _) _ (shapiroSplit_mem_weil L₀ s hsW hg₂ _)
      (shapiroSplit_mem_fixing L₀ s hs g₁ _) (shapiroSplit_mem_fixing L₀ s hs g₂ _))]
    congr 1
    · congr 2; rw [map_mul, mul_assoc]
    · congr 1
      have ha_eq : a (s (r₀ (g₁ * g₂) * δ)) = a g₁ * a (s (r₀ g₂ * δ)) := by
        have hfix : (g₁ * s (r₀ g₂ * δ))⁻¹ * s (r₀ (g₁ * g₂) * δ) ∈ L₀.fixingSubgroup := by
          rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker]
          simp only [map_mul, map_inv, hs, r₀]
          group
        have h0 := haL _ hfix
        rw [map_mul, map_inv, inv_mul_eq_one] at h0
        rw [← h0, map_mul]
      apply AddMonoidHom.ext
      intro x
      change μ (a (s (r₀ (g₁ * g₂) * δ)) x) = μ (a g₁ (a (s (r₀ g₂ * δ)) x))
      rw [ha_eq]
      rfl
  unfold shapiroCocycle
  conv_lhs =>
    arg 2; ext δ
    rw [h1 δ]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp (Equiv.mulLeft (r₀ g₂))
    (fun δ => evalEta η (shapiroSplit L₀ s g₁ δ) (TcV.pull (a (s (r₀ g₁ * δ))) μ))

theorem shapiroCocycle_fixing (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    [Fintype Gal(L₀/F)] (a : Action F r) (s : Gal(L₀/F) → Aut F)
    (η : Fin r → Aut F → kˣ) {g : Aut F} (hg : g ∈ L₀.fixingSubgroup)
    (hη : ∀ δ : Gal(L₀/F), ∀ j : Fin r, η j ((s δ)⁻¹ * g * s δ) = 1) (μ : DualY r) :
    shapiroCocycle L₀ a s η g μ = 1 := by
  unfold shapiroCocycle
  apply Finset.prod_eq_one
  intro δ _
  rw [shapiroSplit_of_fixing L₀ s hg δ]
  simp [evalEta, hη δ]

theorem shapiroCocycle_orbit_prod (L₀ : IntermediateField F (AlgebraicClosure F)) [Normal F L₀]
    [Fintype Gal(L₀/F)] (a : Action F r)
    (haL : ∀ g : Aut F, g ∈ L₀.fixingSubgroup → a g = 1)
    (s : Gal(L₀/F) → Aut F)
    (hs : ∀ δ : Gal(L₀/F), AlgEquiv.restrictNormalHom L₀ (s δ) = δ)
    (hsW : ∀ δ : Gal(L₀/F), s δ ∈ Weil p F)
    (η : Fin r → Aut F → kˣ)
    (hη1 : ∀ j, η j 1 = 1)
    (hηm : ∀ j, ∀ h₁ ∈ Weil p F, ∀ h₂ ∈ Weil p F,
      h₁ ∈ L₀.fixingSubgroup → h₂ ∈ L₀.fixingSubgroup → η j (h₁ * h₂) = η j h₁ * η j h₂)
    {γ : Aut F} (hγ : γ ∈ Weil p F)
    {μ : DualY r} (hμ : ∀ x : X r, μ (a γ x) = μ x)
    (reps : Finset Gal(L₀/F))
    (hreps_disj : ∀ δ₁ ∈ reps, ∀ δ₂ ∈ reps, ∀ i₁ i₂ : Fin (orderOf (AlgEquiv.restrictNormalHom L₀ γ)),
      (AlgEquiv.restrictNormalHom L₀ γ) ^ i₁.val * δ₁ =
        (AlgEquiv.restrictNormalHom L₀ γ) ^ i₂.val * δ₂ → δ₁ = δ₂ ∧ i₁ = i₂)
    (hreps_cov : ∀ δ : Gal(L₀/F), ∃ δ₀ ∈ reps, ∃ i : Fin (orderOf (AlgEquiv.restrictNormalHom L₀ γ)),
      δ = (AlgEquiv.restrictNormalHom L₀ γ) ^ i.val * δ₀) :
    shapiroCocycle L₀ a s η γ μ =
      ∏ δ₀ ∈ reps,
        evalEta η ((s δ₀)⁻¹ * γ ^ (orderOf (AlgEquiv.restrictNormalHom L₀ γ)) * s δ₀)
          (TcV.pull (a (s δ₀)) μ) := by
  classical
  let r₀ : Aut F →* Gal(L₀/F) := AlgEquiv.restrictNormalHom L₀
  let f := orderOf (r₀ γ)
  have hf_pos : 0 < f := orderOf_pos (r₀ γ)
  have hpow_fix : γ ^ f ∈ L₀.fixingSubgroup := by
    rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
    exact pow_orderOf_eq_one (r₀ γ)
  have hpow_mu (k₀ : ℕ) (x : X r) : μ (a (γ ^ k₀) x) = μ x := by
    induction k₀ with
    | zero => simp
    | succ k₀ ih =>
      rw [pow_succ', map_mul]
      change μ (a γ (a (γ ^ k₀) x)) = μ x
      rw [hμ, ih]
  have hpull_eq (δ₀ : Gal(L₀/F)) (i : ℕ) :
      TcV.pull (a (s (r₀ γ * ((r₀ γ) ^ i * δ₀)))) μ = TcV.pull (a (s δ₀)) μ := by
    have hfix : (γ ^ (i + 1) * s δ₀)⁻¹ * s (r₀ γ * ((r₀ γ) ^ i * δ₀)) ∈ L₀.fixingSubgroup := by
      rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, map_pow, hs, r₀, pow_succ']
      group
    have ha_eq : a (s (r₀ γ * ((r₀ γ) ^ i * δ₀))) = a (γ ^ (i + 1)) * a (s δ₀) := by
      have h0 := haL _ hfix
      rw [map_mul, map_inv, inv_mul_eq_one] at h0
      rw [← h0, map_mul]
    apply AddMonoidHom.ext
    intro x
    change μ (a (s (r₀ γ * ((r₀ γ) ^ i * δ₀))) x) = μ (a (s δ₀) x)
    rw [ha_eq]
    exact hpow_mu (i + 1) (a (s δ₀) x)
  have hbij : Function.Bijective (fun p₀ : ↥reps × Fin f => (r₀ γ) ^ p₀.2.val * p₀.1.val) := by
    constructor
    · rintro ⟨⟨δ₁, h₁⟩, i₁⟩ ⟨⟨δ₂, h₂⟩, i₂⟩ he
      obtain ⟨rfl, rfl⟩ := hreps_disj δ₁ h₁ δ₂ h₂ i₁ i₂ he
      rfl
    · intro δ
      obtain ⟨δ₀, hδ₀, i, rfl⟩ := hreps_cov δ
      exact ⟨(⟨δ₀, hδ₀⟩, i), rfl⟩
  let e : ↥reps × Fin f ≃ Gal(L₀/F) := Equiv.ofBijective _ hbij
  unfold shapiroCocycle
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
  rw [← Finset.prod_coe_sort reps]
  refine Finset.prod_congr rfl fun δ₀ _ => ?_
  have horb : (∏ i : Fin f, evalEta η (shapiroSplit L₀ s γ ((r₀ γ) ^ i.val * δ₀.val))
        (TcV.pull (a (s (r₀ γ * ((r₀ γ) ^ i.val * δ₀.val)))) μ)) =
      evalEta η (shapiroSplit L₀ s (γ ^ f) δ₀.val) (TcV.pull (a (s δ₀.val)) μ) := by
    simp_rw [hpull_eq δ₀.val]
    have hprod_list (m : ℕ) :
        (∏ i ∈ Finset.range m, evalEta η (shapiroSplit L₀ s γ ((r₀ γ) ^ i * δ₀.val))
          (TcV.pull (a (s δ₀.val)) μ)) =
        evalEta η (((List.range m).reverse.map fun i =>
          shapiroSplit L₀ s γ ((r₀ γ) ^ i * δ₀.val)).prod) (TcV.pull (a (s δ₀.val)) μ) := by
      induction m with
      | zero => simp [evalEta_one η hη1]
      | succ m ih =>
        have hmem_list : ∀ t ∈ List.range m,
            shapiroSplit L₀ s γ ((r₀ γ) ^ t * δ₀.val) ∈ Weil p F ∧
              shapiroSplit L₀ s γ ((r₀ γ) ^ t * δ₀.val) ∈ L₀.fixingSubgroup := fun t _ =>
          ⟨shapiroSplit_mem_weil L₀ s hsW hγ _, shapiroSplit_mem_fixing L₀ s hs γ _⟩
        have hprod_mem (l : List ℕ) (hl : ∀ t ∈ l,
            shapiroSplit L₀ s γ ((r₀ γ) ^ t * δ₀.val) ∈ Weil p F ∧
              shapiroSplit L₀ s γ ((r₀ γ) ^ t * δ₀.val) ∈ L₀.fixingSubgroup) :
            (l.map fun i => shapiroSplit L₀ s γ ((r₀ γ) ^ i * δ₀.val)).prod ∈ Weil p F ∧
              (l.map fun i => shapiroSplit L₀ s γ ((r₀ γ) ^ i * δ₀.val)).prod ∈ L₀.fixingSubgroup := by
          induction l with
          | nil => exact ⟨geometric_in_weil (geom_one F p), L₀.fixingSubgroup.one_mem⟩
          | cons a₀ t iht =>
            have ha₀ := hl a₀ (List.mem_cons_self ..)
            have ht := iht (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.prod_cons]
            exact ⟨weil_mul ha₀.1 ht.1, L₀.fixingSubgroup.mul_mem ha₀.2 ht.2⟩
        have hpm := hprod_mem (List.range m).reverse (fun t ht => hmem_list t (List.mem_reverse.mp ht))
        rw [Finset.prod_range_succ, ih, List.range_succ, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons,
          evalEta_mul η (fun j => hηm j _ (shapiroSplit_mem_weil L₀ s hsW hγ _) _ hpm.1
            (shapiroSplit_mem_fixing L₀ s hs γ _) hpm.2), mul_comm]
    rw [shapiroSplit_pow, ← hprod_list f, ← Fin.prod_univ_eq_prod_range]
  have he_val (y : Fin f) : e (δ₀, y) = (r₀ γ) ^ y.val * δ₀.val := rfl
  simp_rw [he_val]
  exact horb.trans (by rw [shapiroSplit_of_fixing L₀ s hpow_fix δ₀.val])

end Shapiro

section CocycleToMatrix

variable {F k : Type} [Field F] [NormedField k] [IsAlgClosed k] {n r p : ℕ}

omit [IsAlgClosed k] in
theorem matrix_cocycle_of_lattice
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    {u : Fin n → X r} (hL : TcV.Model L u)
    {τ : Aut F →* Equiv.Perm (Fin n)} {a : Action F r}
    (hcompat : ∀ g : Aut F, TcV.Compat (a g) (τ g⁻¹) u)
    (c : Aut F → DualY r → kˣ)
    (hc_add : ∀ g ∈ Weil p F, ∀ μ ν, c g (μ + ν) = c g μ * c g ν)
    (hc_one : ∀ μ, c 1 μ = 1)
    (hc_mul : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g * h) μ = c g μ * c h (TcV.pull (a g) μ)) :
    ∃ (z : Aut F → Fin r → kˣ) (ρ : Aut F → L),
      (∀ g, (ρ g).val.val = TcV.T u (z g)) ∧
      (∀ g ∈ Weil p F, ∀ μ, TcV.evalC (z g) μ = c g μ) ∧
      ρ 1 = 1 ∧
      ∀ g ∈ Weil p F, ∀ h ∈ Weil p F,
        (ρ (g * h)).val.val = (ρ g).val.val * actMat τ g (ρ h).val.val := by
  classical
  let z : Aut F → Fin r → kˣ := fun g j => c g (TcV.dual (Pi.single j 1))
  have hz_eval (g : Aut F) (hg : g ∈ Weil p F) (μ : DualY r) : TcV.evalC (z g) μ = c g μ := by
    have hsum_eval : ∀ (s : Finset (Fin r)) (f : Fin r → DualY r) (x : Fin r → ℤ),
        (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
      intro s f x
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hsum : μ = ∑ j : Fin r, (μ (Pi.single j 1)) • TcV.dual (Pi.single j 1) := by
      apply AddMonoidHom.ext
      intro x
      rw [hsum_eval, TcV.eval_dual, TcV.pair]
      refine (Finset.sum_congr rfl fun j _ => ?_).symm
      rw [AddMonoidHom.zsmul_apply, zsmul_eq_mul, TcV.dual_app, TcV.pair]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
      rfl
    have hcg_zero : c g 0 = 1 := by
      have h0 := hc_add g hg 0 0
      rw [zero_add] at h0
      exact mul_left_cancel (show c g 0 * c g 0 = c g 0 * 1 by rw [← h0, mul_one])
    let φ : DualY r →+ Additive kˣ :=
      { toFun := fun ν => Additive.ofMul (c g ν)
        map_zero' := by simp [hcg_zero]
        map_add' := fun ν₁ ν₂ => by simp [hc_add g hg] }
    have hφ (ν : DualY r) : c g ν = Additive.toMul (φ ν) := rfl
    have hcg_sum : c g μ = ∏ j : Fin r, (c g (TcV.dual (Pi.single j 1))) ^ (μ (Pi.single j 1)) := by
      conv_lhs => rw [hφ, hsum, map_sum]
      simp only [map_zsmul, toMul_sum, toMul_zsmul]
      rfl
    rw [hcg_sum]
    rfl
  choose gL hgL hval using fun g : Aut F => hL.2.2.2.2.1 (z g)
  let ρ : Aut F → L := fun g => ⟨gL g, hgL g⟩
  have hρ1 : ρ 1 = 1 := by
    apply (TcV.all_one hL.2.2.2.1 (hval 1)).mp
    intro μ
    rw [hz_eval 1 (geometric_in_weil (geom_one F p)) μ, hc_one]
  refine ⟨z, ρ, hval, hz_eval, hρ1, fun g hg h hh => ?_⟩
  have hcoc : ∀ μ, TcV.evalC (z (g * h)) μ = TcV.evalC (z g) μ * TcV.evalC (z h) (TcV.pull (a g) μ) := by
    intro μ
    rw [hz_eval _ (weil_mul hg hh), hz_eval _ hg, hz_eval _ hh, hc_mul g hg h hh]
  rw [hval (g * h), hval g, hval h, actMat_eq_rot, TcV.T, TcV.T, TcV.T, TcV.rot_diag,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hi := hcoc (TcV.dual (u i))
  rw [TcV.evalC_dual, TcV.evalC_dual, (hcompat g).pull i, TcV.evalC_dual] at hi
  exact congrArg Units.val hi

theorem twisted_conj_of_eval_eq
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    {u : Fin n → X r} (hL : TcV.Model L u) (hn : 0 < n)
    {τ : Aut F →* Equiv.Perm (Fin n)} {a : Action F r}
    (hcompat : ∀ g : Aut F, TcV.Compat (a g) (τ g⁻¹) u)
    {g : Aut F} {z₀ z : Fin r → kˣ} {x : L} (hx : x.val.val = TcV.T u z₀)
    (heq : ∀ μ : DualY r, (∀ y : X r, μ (a g y) = μ y) → TcV.evalC z₀ μ = TcV.evalC z μ) :
    ∃ d : L, x.val.val = d.val.val * TcV.T u z * actMat τ g d.val.inv := by
  obtain ⟨d, c, hc_nil, _, hxc⟩ := (TcV.last hL hn (hcompat g) z₀ z hx).mpr heq
  have hc1 : c = 1 := TcV.unipotent hL hn hc_nil
  rw [hc1, Subgroup.coe_one, Units.val_one, Matrix.one_mul] at hxc
  exact ⟨d, hxc⟩

omit [IsAlgClosed k] in
theorem reg1_eq_of_twisted_conj
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    {τ : Aut F →* Equiv.Perm (Fin n)} {g : Aut F}
    {x t : L} (h : ∃ a : L, x.val.val = a.val.val * t.val.val * actMat τ g a.val.inv)
    (f : (Fin 1 → L) → k)
    (hinv : ∀ (a : L) (u v : Fin 1 → L),
      (∀ i, (v i).val.val = a.val.val * (u i).val.val * actMat τ g a.val.inv) → f v = f u) :
    f (fun _ => x) = f (fun _ => t) := by
  obtain ⟨a, ha⟩ := h
  exact hinv a (fun _ => t) (fun _ => x) (fun _ => ha)

end CocycleToMatrix

section TwoPlacePatch

variable {F k : Type} [Field F] [NormedField k] [IsAlgClosed k] {n r p : ℕ}

omit [IsAlgClosed k] in
theorem trace_continuousOn_coset
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    {u : Fin n → X r} (τ : Aut F →* Equiv.Perm (Fin n))
    (hopen : IsOpen (τ.ker : Set (Aut F)))
    {ρ : Aut F → L} {z : Aut F → Fin r → kˣ}
    (hρ : ∀ g, (ρ g).val.val = TcV.T u (z g))
    {a : Aut F}
    (hcont : ∀ j : Fin r, ContinuousOn (fun x => (z (x * a) j).val) (Geometric p F)) :
    ContinuousOn
      (fun x => Matrix.trace ((ρ (x * a)).val.val * permMat τ (x * a)))
      (Geometric p F) := by
  have hdiag (i : Fin n) : ContinuousOn (fun x => (ρ (x * a)).val.val i i) (Geometric p F) := by
    have heq : (fun x => (ρ (x * a)).val.val i i) =
        fun x => ∏ j : Fin r, (z (x * a) j).val ^ (u i j) := by
      funext x
      rw [hρ (x * a), TcV.valT, TcV.ev]
      change (Units.coeHom k) _ = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => Units.val_zpow_eq_zpow_val _ _
    rw [heq]
    exact continuousOn_finsetProd _ fun j _ =>
      (hcont j).zpow₀ _ (fun x _ => Or.inl (z (x * a) j).ne_zero)
  have hperm_lc : IsLocallyConstant (fun x : Aut F => permMat (k := k) τ (x * a)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hnb : (fun y : Aut F => y * x⁻¹) ⁻¹' (τ.ker : Set (Aut F)) ∈ nhds x :=
      (hopen.preimage (continuous_id.mul continuous_const)).mem_nhds (by simp)
    filter_upwards [hnb] with y hy
    have hτ : τ y = τ x := by
      have h1 : τ (y * x⁻¹) = 1 := hy
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    change permMat τ (y * a) = permMat τ (x * a)
    simp only [permMat, map_mul, hτ]
  have hperm (i j : Fin n) :
      ContinuousOn (fun x => permMat (k := k) τ (x * a) i j) (Geometric p F) :=
    ((hperm_lc.comp fun M => M i j).continuous).continuousOn
  have htr : (fun x => Matrix.trace ((ρ (x * a)).val.val * permMat τ (x * a))) =
      fun x => ∑ i : Fin n, (ρ (x * a)).val.val i i * permMat τ (x * a) i i := by
    funext x
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((ρ (x * a)).val.val * permMat τ (x * a) : Matrix (Fin n) (Fin n) k) i i = _
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro l _ hl
      rw [hρ (x * a), TcV.T, Matrix.diagonal_apply_ne _ hl.symm, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [htr]
  exact continuousOn_finsetSum Finset.univ fun i _ => (hdiag i).mul (hperm i i)

omit [IsAlgClosed k] in
theorem trace_inertia_inv
    {L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ}
    (τ : Aut F →* Equiv.Perm (Fin n))
    {ρ : Aut F → L}
    (hρm : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F,
      (ρ (g * h)).val.val = (ρ g).val.val * actMat τ g (ρ h).val.val)
    {g a : Aut F} (hgW : g ∈ Weil p F) (haW : a ∈ Weil p F)
    (hτg : τ g = 1) (hρg : ρ g = 1) :
    Matrix.trace ((ρ (g * a)).val.val * permMat τ (g * a)) =
      Matrix.trace ((ρ a).val.val * permMat τ a) := by
  rw [hρm g hgW a haW, hρg, Subgroup.coe_one, Units.val_one, Matrix.one_mul,
    actMat_of_one τ hτg, ← permMat_mul, show permMat (k := k) τ g = 1 by
      ext i j; simp [permMat, hτg, Matrix.one_apply], Matrix.one_mul]

end TwoPlacePatch

end
end TorusWeilTrace
