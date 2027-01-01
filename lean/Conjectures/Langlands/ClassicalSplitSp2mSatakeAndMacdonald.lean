import Conjectures.Langlands.ClassicalSplitSp2mSatakeAndMacdonald.Geometry

theorem Conjectures.Langlands.ClassicalSplitSp2mSatakeAndMacdonald : (∀ (k : Type) [Field k] [Fintype k] (m : ℕ), 1 ≤ m →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let J : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = 2 * m then (if i.1 < m then (1 : F) else -1) else 0
let G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) F) :=
  Subgroup.closure { g | g.val.transpose * J * g.val = J }
let K : Subgroup G := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap G.subtype
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin (2 * m), g.1.val i i = 1) ∧ (∀ i j : Fin (2 * m), j < i → g.1.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin m → ℤ) → G := fun μ =>
  let expAt : Fin (2 * m) → ℤ := fun i =>
    if h : i.1 < m then μ ⟨i.1, h⟩ else -(μ ⟨2 * m - 1 - i.1, by omega⟩)
  ⟨Units.mk
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (expAt i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (-(expAt i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl),
   Subgroup.subset_closure (by
     apply Matrix.ext
     intro i j
     change ((Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))).transpose * J *
       Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))) i j = J i j
     rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
     by_cases hij : i.1 + j.1 + 1 = 2 * m
     · have hsum : expAt i + expAt j = 0 := by
         by_cases hi : i.1 < m
         · have hj : ¬ j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
         · have hj : j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
       have hprod : (HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F) = 1 := by
         rw [HahnSeries.single_mul_single, hsum, mul_one]; rfl
       calc
         (HahnSeries.single (expAt i) (1 : k) : F) * J i j * (HahnSeries.single (expAt j) (1 : k) : F)
             = ((HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F)) * J i j := by ring
         _ = J i j := by rw [hprod, one_mul]
     · simp [J, hij])⟩
let Dom : (Fin m → ℤ) → Prop := fun μ => (∀ i j : Fin m, i ≤ j → μ j ≤ μ i) ∧ (∀ i : Fin m, 0 ≤ μ i)
let W := (Fin m → Bool) × Equiv.Perm (Fin m)
let wActMu : W → (Fin m → ℤ) → (Fin m → ℤ) := fun w μ i => if w.1 i then -(μ (w.2 i)) else μ (w.2 i)
let wActZ : W → (Fin m → ℂˣ) → (Fin m → ℂˣ) := fun w z i => if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
let wLen : W → ℕ := fun w =>
  Finset.card (Finset.filter (fun i : Fin m => w.1 i = true) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false))) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true))) Finset.univ)
let deltaHalf : (Fin m → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℂ) ^ (-(Finset.sum Finset.univ (fun i : Fin m => ((m - i.1 : ℕ) : ℤ) * μ i))))
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin m → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin m → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin m → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin m → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin m => (z i : ℂ) ^ (μ i))
(∀ g : G, ∃! μ : Fin m → ℤ, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂) ∧
(∀ μ : Fin m → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f₁ f₂ : G → ℂ, HeckeFn f₁ → HeckeFn f₂ →
  HeckeFn (conv f₁ f₂) ∧
  (∀ z : Fin m → ℂˣ, satEval (conv f₁ f₂) z = satEval f₁ z * satEval f₂ z)) ∧
(∀ f : G → ℂ, HeckeFn f →
  Set.Finite { μ : Fin m → ℤ | satCoeff f μ ≠ 0 } ∧
  (∀ w : W, ∀ μ : Fin m → ℤ, satCoeff f (wActMu w μ) = satCoeff f μ)) ∧
(∀ c : (Fin m → ℤ) → ℂ, Set.Finite { μ : Fin m → ℤ | c μ ≠ 0 } →
  (∀ w : W, ∀ μ : Fin m → ℤ, c (wActMu w μ) = c μ) →
  ∃! f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin m → ℤ, satCoeff f μ = c μ) ∧
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
  ∃! ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin m → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i)))))) := by
  apply SpResults.fromOrbit
  intro k _ _ n _ d D
  exact SpGeo.needed D
