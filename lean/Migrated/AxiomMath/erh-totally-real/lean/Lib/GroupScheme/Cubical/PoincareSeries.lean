import Lib.GroupScheme.Cubical.FiveCopy

/-!
# The Poincaré series of a cubical frame in the formal parameters

For a cubical frame `(θ, x)` (`Cubical.CubicalFrame`) the Poincaré function
`θ(z + z') / (θ(z) θ(z'))` is a power series in the Lie variables. Written in the formal
parameters `X = x(z)`, `X' = x(z')` it is a series `P(X, X')` in two groups of variables which is
not integral in general, but whose defect under multiplication by an integer is:

* `Cubical.CubicalFrame.exists_poincareSeries`: for a natural number `p` and the series `Sp` of
  multiplication by `p` in the parameters (`x(p z) = Sp(x(z))`), there are `P` and `Vu` in the
  variables `Φ ⊕ Φ` with
  `P(x(z), x(z')) θ(z) θ(z') = θ(z + z')`, `P` symmetric, `P(X, 0) = 1`,
  `Vu · P ^ p = P(X, Sp(X'))`, and all coefficients of `Vu` in `R`.

These are the hypotheses (P) of the unit coupling of the lower witness
(`Tate.UnitCouplingOfPoincare.isLeastDegUnit_of_poincare`: `hPsym`, `hP0`, `hVP`, `hVu`); the
integrality of `Vu` is `Cubical.CubicalFrame.poincare_natCast`, read in the parameters.
-/

open MvPowerSeries Filter Topology

open scoped MvPowerSeries.WithPiTopology

namespace Cubical

section SumOfCopy

variable {Φ K : Type*} [Field K]

/-- The variables of two copies of `Φ`, as a disjoint sum. -/
def sumOfCopy (s : Φ × Fin 2) : Φ ⊕ Φ :=
  if s.2 = 0 then Sum.inl s.1 else Sum.inr s.1

@[simp]
theorem sumOfCopy_zero (τ : Φ) : sumOfCopy (τ, (0 : Fin 2)) = Sum.inl τ := by
  simp [sumOfCopy]

@[simp]
theorem sumOfCopy_one (τ : Φ) : sumOfCopy (τ, (1 : Fin 2)) = Sum.inr τ := by
  simp [sumOfCopy]

variable [Finite Φ]

/-- A linear form of two copies, in the variables `Φ ⊕ Φ`. -/
theorem rename_sumOfCopy_Q (θ : MvPowerSeries Φ K) (v : Fin 2 → K) :
    rename sumOfCopy (Q θ v) = θ.subst (fun τ ↦ (v 0 • MvPowerSeries.X (Sum.inl τ) +
      v 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K)) := by
  rw [Q, rename_subst sumOfCopy (hasSubst_of_constantCoeff_zero (constantCoeff_lin v))]
  congr 1
  funext τ
  simp [lin, Fin.sum_univ_two]

/-- The frame of two copies, in the variables `Φ ⊕ Φ`. -/
theorem rename_sumOfCopy_copies (y : Φ → MvPowerSeries Φ K) (s : Φ × Fin 2) :
    rename sumOfCopy (copies y (Fin 2) s) =
      Sum.elim (fun τ ↦ rename Sum.inl (y τ)) (fun τ ↦ rename Sum.inr (y τ)) (sumOfCopy s) := by
  obtain ⟨τ, i⟩ := s
  rw [copies, rename_rename]
  fin_cases i
  · have : (sumOfCopy ∘ fun τ' : Φ ↦ (τ', (0 : Fin 2))) = Sum.inl := funext fun τ' ↦ by simp
    simp [this]
  · have : (sumOfCopy ∘ fun τ' : Φ ↦ (τ', (1 : Fin 2))) = Sum.inr := funext fun τ' ↦ by simp
    simp [this]

/-- Killing the second group of variables in a series that involves only the second group gives
its constant coefficient. -/
theorem killCompl_inl_rename_inr (f : MvPowerSeries Φ K) :
    killCompl (⟨Sum.inl, Sum.inl_injective⟩ : Φ ↪ Φ ⊕ Φ) (rename Sum.inr f) =
      C (constantCoeff f) := by
  classical
  ext β
  rw [coeff_killCompl]
  by_cases hβ : β = 0
  · subst hβ
    rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_rename,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
  · have hx : Finsupp.embDomain (⟨Sum.inl, Sum.inl_injective⟩ : Φ ↪ Φ ⊕ Φ) β ∉
        Set.range (Finsupp.mapDomain (Sum.inr : Φ → Φ ⊕ Φ)) := by
      rintro ⟨y, hy⟩
      apply hβ
      ext τ
      have := congrArg (fun g : Φ ⊕ Φ →₀ ℕ ↦
        g ((⟨Sum.inl, Sum.inl_injective⟩ : Φ ↪ Φ ⊕ Φ) τ)) hy
      simp only [Finsupp.embDomain_apply_self] at this
      rw [← this]
      exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    rw [coeff_rename_eq_zero _ _ hx, coeff_C]
    simp only [hβ, ↓reduceIte]

end SumOfCopy

section PoincareSeries

variable {Φ K : Type*} [Field K] [CharZero K] [Finite Φ]
  [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] [FirstCountableTopology K]
  {R : Subring K} {θ : MvPowerSeries Φ K} {x : Φ → MvPowerSeries Φ K}

omit [CharZero K] [T2Space K] [FirstCountableTopology K] in
/-- **Multiplication by a natural number in the parameters.** For a cubical frame and a natural
number `n` there are integral series `S τ` without constant terms with `x(n z) = S(x(z))`. -/
theorem CubicalFrame.exists_mulSeries (H : CubicalFrame R θ x) (n : ℕ) :
    ∃ S : Φ → MvPowerSeries Φ R, (∀ τ, constantCoeff (S τ) = 0) ∧
      ∀ τ, (x τ).subst (fun τ' ↦ (n : K) • (MvPowerSeries.X τ' : MvPowerSeries Φ K)) =
        ((S τ).map R.subtype).subst x := by
  classical
  have hx := H.x_zero
  let π : Φ × Fin 2 → MvPowerSeries Φ K := fun s ↦ if s.2 = 0 then MvPowerSeries.X s.1 else 0
  have hπ0 : ∀ s, constantCoeff (π s) = 0 := by
    intro s
    by_cases h : s.2 = 0 <;> simp [π, h]
  have hsπ := hasSubst_of_constantCoeff_zero hπ0
  have hmem : ∀ τ, (x τ).subst (fun τ' ↦ (n : K) • (MvPowerSeries.X τ' : MvPowerSeries Φ K)) ∈
      (intHom R hx).range := by
    intro τ
    have h2 := subst_lin_natCast_mem R hx H.group (κ := Fin 2) (![n, 0] : Fin 2 → ℕ) τ
    have h1 : ((x τ).subst (lin fun r ↦ (((![n, 0] : Fin 2 → ℕ) r : ℕ) : K))).subst π ∈
        (intHom R hx).range := by
      refine subst_mem_range_intHom R hx (constantCoeff_copies hx (Fin 2)) hπ0 ?_ h2
      rintro ⟨τ₀, i⟩
      rw [copies, subst_rename _ hsπ]
      by_cases hi : i = 0
      · subst hi
        have : (π ∘ fun τ' ↦ (τ', (0 : Fin 2))) = MvPowerSeries.X := by
          funext τ'
          simp [π]
        rw [this, subst_self]
        exact frame_mem_range_intHom R hx τ₀
      · have : (π ∘ fun τ' ↦ (τ', i)) = 0 := by
          funext τ'
          simp [π, hi]
        rw [this, subst_zero_of_constantCoeff_zero (hx τ₀)]
        exact zero_mem _
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_lin _)) hsπ] at h1
    have e : (fun τ' : Φ ↦ (lin (fun r ↦ (((![n, 0] : Fin 2 → ℕ) r : ℕ) : K)) τ').subst π) =
        fun τ' ↦ (n : K) • (MvPowerSeries.X τ' : MvPowerSeries Φ K) := by
      funext τ'
      rw [lin_subst hsπ]
      simp [π]
    rwa [e] at h1
  choose S hS using hmem
  refine ⟨S, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · have h := constantCoeff_intHom R hx (S τ)
    rw [hS τ, constantCoeff_subst_of_zero (fun τ' ↦ by simp), hx] at h
    exact R.subtype_injective (by rw [← h, map_zero])
  · rw [← hS τ, intHom_apply]

/-- **The Poincaré series in the formal parameters and its defect under multiplication by `p`.**
Let `(θ, x)` be a cubical frame, `p` a natural number and `Sp` the series of multiplication by `p`
in the parameters, `x(p z) = Sp(x(z))`. There are series `P`, `Vu` in two groups of variables with

* `P(x(z), x(z')) · θ(z) θ(z') = θ(z + z')`;
* `P(X', X) = P(X, X')` and `P(X, 0) = 1`;
* `Vu · P ^ p = P(X, Sp(X'))`;
* all coefficients of `Vu` in `R`. -/
theorem CubicalFrame.exists_poincareSeries [DecidableEq Φ] (H : CubicalFrame R θ x) (p : ℕ)
    (Sp : Φ → MvPowerSeries Φ K) (hSp0 : ∀ τ, constantCoeff (Sp τ) = 0)
    (hSp : ∀ τ, (x τ).subst (fun τ' ↦ (p : K) • (MvPowerSeries.X τ' : MvPowerSeries Φ K)) =
      (Sp τ).subst x) :
    ∃ P Vu : MvPowerSeries (Φ ⊕ Φ) K,
      P.subst (Sum.elim (fun τ ↦ rename Sum.inl (x τ)) fun τ ↦ rename Sum.inr (x τ)) *
          (rename Sum.inl θ * rename Sum.inr θ) =
        θ.subst (fun τ ↦ (MvPowerSeries.X (Sum.inl τ) + MvPowerSeries.X (Sum.inr τ) :
          MvPowerSeries (Φ ⊕ Φ) K)) ∧
      rename Sum.swap P = P ∧
      (∀ a : Φ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) ∧
      Vu * P ^ p = P.subst (Sum.elim (fun τ ↦ MvPowerSeries.X (Sum.inl τ))
        fun τ ↦ rename Sum.inr (Sp τ)) ∧
      ∀ e, coeff e Vu ∈ R := by
  classical
  obtain ⟨y, hy, hxy, hyx⟩ := H.inverse
  have hθ := H.theta_one
  have hx := H.x_zero
  have hsx := hasSubst_of_constantCoeff_zero hx
  have hsy := hasSubst_of_constantCoeff_zero hy
  -- the frames on two copies and on `Φ ⊕ Φ`
  let Y₂ := copies y (Fin 2)
  have hY₂0 : ∀ s, constantCoeff (Y₂ s) = 0 := constantCoeff_copies hy (Fin 2)
  have hsY₂ := hasSubst_of_constantCoeff_zero hY₂0
  let Xs : Φ ⊕ Φ → MvPowerSeries (Φ ⊕ Φ) K :=
    Sum.elim (fun τ ↦ rename Sum.inl (x τ)) fun τ ↦ rename Sum.inr (x τ)
  let Ys : Φ ⊕ Φ → MvPowerSeries (Φ ⊕ Φ) K :=
    Sum.elim (fun τ ↦ rename Sum.inl (y τ)) fun τ ↦ rename Sum.inr (y τ)
  have hXs0 : ∀ s, constantCoeff (Xs s) = 0 := by
    rintro (τ | τ) <;> simp [Xs, constantCoeff_rename, hx]
  have hYs0 : ∀ s, constantCoeff (Ys s) = 0 := by
    rintro (τ | τ) <;> simp [Ys, constantCoeff_rename, hy]
  have hsXs := hasSubst_of_constantCoeff_zero hXs0
  have hsYs := hasSubst_of_constantCoeff_zero hYs0
  have hYsXs : (fun s ↦ (Ys s).subst Xs) = (MvPowerSeries.X : Φ ⊕ Φ → MvPowerSeries (Φ ⊕ Φ) K) := by
    funext s
    rcases s with τ | τ
    · change (rename Sum.inl (y τ)).subst Xs = _
      rw [subst_rename _ hsXs]
      change (y τ).subst (fun τ' ↦ rename Sum.inl (x τ')) = _
      rw [← rename_subst _ hsx, hyx, rename_X]
    · change (rename Sum.inr (y τ)).subst Xs = _
      rw [subst_rename _ hsXs]
      change (y τ).subst (fun τ' ↦ rename Sum.inr (x τ')) = _
      rw [← rename_subst _ hsx, hyx, rename_X]
  -- the Poincaré function in the Lie variables, on two copies and on `Φ ⊕ Φ`
  set U₁₀ := Qu hθ (![1, 0] : Fin 2 → K) with hU₁₀
  set U₀₁ := Qu hθ (![0, 1] : Fin 2 → K) with hU₀₁
  set P₂ := Qu hθ (![1, 1] : Fin 2 → K) / U₁₀ / U₀₁ with hP₂
  have hP₂eq : (P₂ : MvPowerSeries (Φ × Fin 2) K) * (Q θ (![1, 0] : Fin 2 → K) *
      Q θ (![0, 1] : Fin 2 → K)) = Q θ (![1, 1] : Fin 2 → K) := by
    have h : P₂ * (U₁₀ * U₀₁) = Qu hθ (![1, 1] : Fin 2 → K) := by
      rw [hP₂, div_div, div_mul_cancel]
    have := congrArg Units.val h
    simpa only [Units.val_mul, coe_Qu, hU₁₀, hU₀₁] using this
  let D : MvPowerSeries (Φ ⊕ Φ) K := rename Sum.inl θ * rename Sum.inr θ
  let N : MvPowerSeries (Φ ⊕ Φ) K := θ.subst (fun τ ↦ (MvPowerSeries.X (Sum.inl τ) +
    MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K))
  have hD1 : constantCoeff D = 1 := by
    simp [D, constantCoeff_rename, hθ]
  have hD0 : D ≠ 0 := fun h0 ↦ by simp [h0] at hD1
  let PL : MvPowerSeries (Φ ⊕ Φ) K := rename sumOfCopy (P₂ : MvPowerSeries (Φ × Fin 2) K)
  have hPL : PL * D = N := by
    have h := congrArg (rename (sumOfCopy (Φ := Φ))) hP₂eq
    rw [map_mul, map_mul, rename_sumOfCopy_Q, rename_sumOfCopy_Q, rename_sumOfCopy_Q] at h
    have r1 : θ.subst (fun τ ↦ ((![1, 0] : Fin 2 → K) 0 • MvPowerSeries.X (Sum.inl τ) +
        (![1, 0] : Fin 2 → K) 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K)) =
        rename Sum.inl θ := by
      rw [rename_eq_subst]
      congr 1
      funext τ
      simp
    have r2 : θ.subst (fun τ ↦ ((![0, 1] : Fin 2 → K) 0 • MvPowerSeries.X (Sum.inl τ) +
        (![0, 1] : Fin 2 → K) 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K)) =
        rename Sum.inr θ := by
      rw [rename_eq_subst]
      congr 1
      funext τ
      simp
    have r3 : θ.subst (fun τ ↦ ((![1, 1] : Fin 2 → K) 0 • MvPowerSeries.X (Sum.inl τ) +
        (![1, 1] : Fin 2 → K) 1 • MvPowerSeries.X (Sum.inr τ) : MvPowerSeries (Φ ⊕ Φ) K)) = N := by
      congr 1
      funext τ
      simp
    rw [r1, r2, r3] at h
    exact h
  -- the Poincaré series in the parameters
  let Pt : MvPowerSeries (Φ × Fin 2) K := (P₂ : MvPowerSeries (Φ × Fin 2) K).subst Y₂
  let P : MvPowerSeries (Φ ⊕ Φ) K := PL.subst Ys
  have hP_eq : P = rename sumOfCopy Pt := by
    change (rename sumOfCopy (P₂ : MvPowerSeries (Φ × Fin 2) K)).subst Ys = _
    rw [subst_rename _ hsYs, rename_subst _ hsY₂]
    congr 1
    funext s
    exact (rename_sumOfCopy_copies y s).symm
  -- clause 1
  have c1 : P.subst Xs * D = N := by
    change (PL.subst Ys).subst Xs * D = N
    rw [subst_comp_subst_apply hsYs hsXs, hYsXs, subst_self]
    exact hPL
  -- clause 2: symmetry
  have hswapL : rename Sum.swap PL = PL := by
    have h := congrArg (rename (Sum.swap : Φ ⊕ Φ → Φ ⊕ Φ)) hPL
    have hDs : rename Sum.swap D = D := by
      simp only [D, map_mul, rename_rename]
      rw [mul_comm]
      rfl
    have hNs : rename Sum.swap N = N := by
      change rename Sum.swap (θ.subst _) = _
      rw [rename_subst _ (hasSubst_of_constantCoeff_zero fun τ ↦ by simp)]
      congr 1
      funext τ
      simp [add_comm]
    rw [map_mul, hDs, hNs] at h
    exact mul_right_cancel₀ hD0 (h.trans hPL.symm)
  have c2 : rename Sum.swap P = P := by
    change rename Sum.swap (PL.subst Ys) = PL.subst Ys
    rw [rename_subst _ hsYs]
    have : (fun s ↦ rename Sum.swap (Ys s)) = Ys ∘ Sum.swap := by
      funext s
      rcases s with τ | τ <;> simp [Ys, rename_rename] <;> rfl
    rw [this, ← subst_rename _ hsYs, hswapL]
  -- clause 3: `P(X, 0) = 1`
  have c3 : ∀ a : Φ →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0 := by
    let e₁ : Φ ↪ Φ ⊕ Φ := ⟨Sum.inl, Sum.inl_injective⟩
    have hk : killCompl e₁ P = 1 := by
      change killCompl e₁ (PL.subst Ys) = 1
      rw [killCompl_subst e₁ hYs0]
      have hK : (fun s ↦ killCompl e₁ (Ys s)) = Sum.elim y fun _ ↦ 0 := by
        funext s
        rcases s with τ | τ
        · exact killCompl_rename_app (e := e₁) (y τ)
        · change killCompl e₁ (rename Sum.inr (y τ)) = 0
          rw [killCompl_inl_rename_inr, hy, map_zero]
      rw [hK]
      have hz0 : ∀ s, constantCoeff ((Sum.elim y fun _ ↦ 0 : Φ ⊕ Φ → MvPowerSeries Φ K) s) = 0 := by
        rintro (τ | τ) <;> simp [hy]
      have hsz := hasSubst_of_constantCoeff_zero hz0
      have h := congrArg (subst (Sum.elim y fun _ ↦ 0 : Φ ⊕ Φ → MvPowerSeries Φ K)) hPL
      rw [subst_mul hsz] at h
      have hDz : D.subst (Sum.elim y fun _ ↦ 0 : Φ ⊕ Φ → MvPowerSeries Φ K) = θ.subst y := by
        change (rename Sum.inl θ * rename Sum.inr θ).subst _ = _
        rw [subst_mul hsz, subst_rename _ hsz, subst_rename _ hsz]
        have h0 : ((Sum.elim y fun _ ↦ 0 : Φ ⊕ Φ → MvPowerSeries Φ K) ∘ Sum.inr) = 0 := rfl
        have h1 : ((Sum.elim y fun _ ↦ 0 : Φ ⊕ Φ → MvPowerSeries Φ K) ∘ Sum.inl) = y := rfl
        rw [h0, h1, subst_zero_eq_C_constantCoeff, hθ]
        simp
      have hNz : N.subst (Sum.elim y fun _ ↦ 0 : Φ ⊕ Φ → MvPowerSeries Φ K) = θ.subst y := by
        change (θ.subst _).subst _ = _
        rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun τ ↦ by simp) hsz]
        congr 1
        funext τ
        rw [subst_add hsz, subst_X hsz, subst_X hsz]
        simp
      rw [hDz, hNz] at h
      have hne : θ.subst y ≠ 0 := fun h0 ↦ by
        have := constantCoeff_subst_of_zero hy θ
        rw [h0, hθ, map_zero] at this
        exact zero_ne_one this
      exact mul_right_cancel₀ hne (by rw [h, one_mul])
    intro a
    have hemb : Finsupp.sumElim a (0 : Φ →₀ ℕ) = Finsupp.embDomain e₁ a := by
      ext s
      rcases s with τ | τ
      · exact (Finsupp.embDomain_apply_self e₁ a τ).symm
      · exact (Finsupp.embDomain_of_notMem_range _ _ _ (by simp [e₁])).symm
    rw [hemb, ← coeff_killCompl, hk, coeff_one]
  -- the defect under multiplication by `p`
  obtain ⟨w, hw, hwp⟩ := H.poincare_natCast p
  let Vt : MvPowerSeries (Φ × Fin 2) K := (w : MvPowerSeries (Φ × Fin 2) K).subst Y₂
  -- `Vt` is integral
  obtain ⟨g, hg⟩ := hw.2
  have hVt : Vt = g.map R.subtype := by
    change (w : MvPowerSeries (Φ × Fin 2) K).subst Y₂ = _
    rw [← hg, intHom_apply,
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_copies hx (Fin 2)))
        hsY₂]
    have : (fun s ↦ (copies x (Fin 2) s).subst Y₂) =
        (MvPowerSeries.X : Φ × Fin 2 → MvPowerSeries (Φ × Fin 2) K) :=
      funext fun s ↦ copies_subst_copies hy hxy s
    rw [this, subst_self]
    rfl
  -- the logarithm property of `y`
  have hlog : ∀ τ, (y τ).subst Sp = (p : K) • y τ := by
    intro τ
    have hsSp := hasSubst_of_constantCoeff_zero hSp0
    have hsp : HasSubst fun τ' : Φ ↦ ((p : K) • MvPowerSeries.X τ' : MvPowerSeries Φ K) :=
      hasSubst_of_constantCoeff_zero fun τ' ↦ by simp
    have h1 : ((y τ).subst Sp).subst x = (p : K) • (MvPowerSeries.X τ : MvPowerSeries Φ K) := by
      rw [subst_comp_subst_apply hsSp hsx]
      simp_rw [← hSp]
      rw [← subst_comp_subst_apply hsx hsp, hyx, subst_X hsp]
    have h2 := congrArg (subst y) h1
    rw [subst_comp_subst_apply hsx hsy] at h2
    simp_rw [hxy] at h2
    rw [subst_self, ← coe_substAlgHom hsy, map_smul, coe_substAlgHom hsy, subst_X hsy] at h2
    exact h2
  -- `P₂(z₀, p z₁) = P₂ ^ p · w`
  let m : Fin 2 → Fin 2 → K := ![![1, 0], ![0, (p : K)]]
  have hsm : HasSubst (linMap (Φ := Φ) m) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_linMap m)
  have hPm : (P₂ : MvPowerSeries (Φ × Fin 2) K).subst (linMap m) =
      (P₂ : MvPowerSeries (Φ × Fin 2) K) ^ p * (w : MvPowerSeries (Φ × Fin 2) K) := by
    have h := congrArg (subst (linMap (Φ := Φ) m)) hP₂eq
    rw [subst_mul hsm, subst_mul hsm] at h
    simp only [Q, subst_lin_subst_linMap] at h
    have e1 : (fun r ↦ ∑ r' : Fin 2, (![1, 0] : Fin 2 → K) r' * m r' r) = ![1, 0] := by
      funext r
      fin_cases r <;> simp [m]
    have e2 : (fun r ↦ ∑ r' : Fin 2, (![0, 1] : Fin 2 → K) r' * m r' r) = ![0, (p : K)] := by
      funext r
      fin_cases r <;> simp [m]
    have e3 : (fun r ↦ ∑ r' : Fin 2, (![1, 1] : Fin 2 → K) r' * m r' r) = ![1, (p : K)] := by
      funext r
      fin_cases r <;> simp [m]
    rw [e1, e2, e3] at h
    have hw' := congrArg Units.val hwp
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, coe_Qu] at hw'
    have hne : θ.subst (lin (![1, 0] : Fin 2 → K)) * θ.subst (lin (![0, (p : K)] : Fin 2 → K)) ≠
        (0 : MvPowerSeries (Φ × Fin 2) K) := by
      intro h0
      have h1 := congrArg (constantCoeff (σ := Φ × Fin 2) (R := K)) h0
      rw [map_mul, constantCoeff_subst_of_zero (constantCoeff_lin _),
        constantCoeff_subst_of_zero (constantCoeff_lin _), hθ, mul_one, map_zero] at h1
      exact one_ne_zero h1
    refine mul_right_cancel₀ hne ?_
    rw [h]
    change θ.subst (lin (![1, (p : K)] : Fin 2 → K)) = _
    have hw'' : Q θ (![1, (p : K)] : Fin 2 → K) =
        (P₂ : MvPowerSeries (Φ × Fin 2) K) ^ p * Q θ (![1, 0] : Fin 2 → K) *
          Q θ (![0, (p : K)] : Fin 2 → K) * (w : MvPowerSeries (Φ × Fin 2) K) := hw'
    rw [show θ.subst (lin (![1, (p : K)] : Fin 2 → K)) = Q θ (![1, (p : K)] : Fin 2 → K) from rfl,
      hw'']
    simp only [Q]
    ring
  refine ⟨P, rename sumOfCopy Vt, c1, c2, c3, ?_, fun e ↦ ?_⟩
  · -- clause 4
    have hT0 : ∀ s, constantCoeff ((Sum.elim (fun τ ↦ MvPowerSeries.X (Sum.inl τ))
        fun τ ↦ rename Sum.inr (Sp τ) : Φ ⊕ Φ → MvPowerSeries (Φ ⊕ Φ) K) s) = 0 := by
      rintro (τ | τ) <;> simp [constantCoeff_rename, hSp0]
    have hsT := hasSubst_of_constantCoeff_zero hT0
    rw [hP_eq, ← map_pow, ← map_mul, subst_rename _ hsT]
    have hL : Vt * Pt ^ p = (P₂ : MvPowerSeries (Φ × Fin 2) K).subst
        (fun s ↦ (linMap (Φ := Φ) m s).subst Y₂) := by
      rw [← subst_comp_subst_apply hsm hsY₂, hPm, subst_mul hsY₂, subst_pow hsY₂]
      exact mul_comm _ _
    rw [hL, rename_subst _ (hasSubst_of_constantCoeff_zero fun s ↦
      constantCoeff_subst_eq_zero hsY₂ hY₂0 (constantCoeff_linMap m s))]
    change _ = ((P₂ : MvPowerSeries (Φ × Fin 2) K).subst Y₂).subst _
    rw [subst_comp_subst_apply hsY₂ (HasSubst.comp_tendstoCofinite _ hsT)]
    congr 1
    funext s
    obtain ⟨τ, i⟩ := s
    fin_cases i
    · have h1 : (linMap (Φ := Φ) m (τ, (0 : Fin 2))).subst Y₂ = Y₂ (τ, 0) := by
        rw [linMap, lin_subst hsY₂]
        simp [m, Fin.sum_univ_two]
      have h2 : (Y₂ (τ, (0 : Fin 2))).subst ((Sum.elim (fun τ ↦ MvPowerSeries.X (Sum.inl τ))
          fun τ ↦ rename Sum.inr (Sp τ) : Φ ⊕ Φ → MvPowerSeries (Φ ⊕ Φ) K) ∘ sumOfCopy) =
          rename Sum.inl (y τ) := by
        change (rename (fun τ' : Φ ↦ (τ', (0 : Fin 2))) (y τ)).subst _ = _
        rw [subst_rename _ (HasSubst.comp_tendstoCofinite _ hsT), rename_eq_subst]
        congr 1
      rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, h1, h2, rename_sumOfCopy_copies]
      simp
    · have h1 : (linMap (Φ := Φ) m (τ, (1 : Fin 2))).subst Y₂ = (p : K) • Y₂ (τ, 1) := by
        rw [linMap, lin_subst hsY₂]
        simp [m, Fin.sum_univ_two]
      have h2 : (Y₂ (τ, (1 : Fin 2))).subst ((Sum.elim (fun τ ↦ MvPowerSeries.X (Sum.inl τ))
          fun τ ↦ rename Sum.inr (Sp τ) : Φ ⊕ Φ → MvPowerSeries (Φ ⊕ Φ) K) ∘ sumOfCopy) =
          (p : K) • rename Sum.inr (y τ) := by
        change (rename (fun τ' : Φ ↦ (τ', (1 : Fin 2))) (y τ)).subst _ = _
        rw [subst_rename _ (HasSubst.comp_tendstoCofinite _ hsT)]
        change (y τ).subst (fun τ' ↦ rename Sum.inr (Sp τ')) = _
        rw [← rename_subst _ (hasSubst_of_constantCoeff_zero hSp0), hlog, map_smul]
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, h1, h2, map_smul,
        rename_sumOfCopy_copies]
      simp
  · -- clause 5
    rw [hVt, rename_map, coeff_map]
    exact (coeff e (rename sumOfCopy g)).2

end PoincareSeries

end Cubical
