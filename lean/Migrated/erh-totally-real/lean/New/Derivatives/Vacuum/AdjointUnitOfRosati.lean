import New.Derivatives.Vacuum.AdjointUnitOfChart
import New.Derivatives.Vacuum.RosatiLineComparison

/-!
# The adjoint unit of multiplication by `p`, read from the Rosati quotient in three blocks

This file is the twin of `New.Derivatives.Vacuum.AdjointUnitOfChart`. Two vocabularies describe
the same power series.

* In the vocabulary of `New.Derivatives.Vacuum.RosatiLineComparison` there are three blocks of
  variables, indexed by `Fin 3 × ι`; for a chart logarithm `Z` the Rosati quotient of a unit
  series `b` is `ERH.VacuumDescent.CubicalFibreModel.rosatiBlock Z hZ m b`, the quotient
  `[b(m Z₀ + Z₁) b(Z₀) b(m Z₁)] / [b(Z₀ + m Z₁) b(m Z₀) b(Z₁)]`, and an integral series is
  evaluated at an integral point by `New.MarkedFrame.evalInt`.
* In the vocabulary of `Tate.PairingOfAdjoint` there are two groups of variables, indexed by
  `ι ⊕ ι`; the series `θ(c z + d z')` is `Tate.PairingOfAdjoint.Theta θ c d`, and the adjoint
  unit `Wu` of multiplication by `p` satisfies `Wu · P(x, [p] y) = P([p] x, y)`.

This file changes the variables: the first block is sent to the first group, the second block to
the second group, and the third block to `0`. If the integral series `G` reads over `ℂ_p` as the
Rosati quotient `rosatiBlock Z hZ p b` of a unit `b` equal to `θ`, where the chart logarithm `Z`
is inverse to the formal parameters `Xe`, then the series `New.MarkedFrame.rosatiAdjointSeries G`
is an integral adjoint unit of multiplication by `p`, and its value at the point `(a, c)` is the
value of `G` at the point `(a, c, 0)`. Hence `G(a, c, 0) ≠ 1` gives the pairing
`Vu(a, c) ≠ Vu(c, a)`, the hypothesis `hN` of
`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`.

## Main definitions and results

* `New.MarkedFrame.rosatiVars`: the family sending the three blocks to the two groups and `0`.
* `New.MarkedFrame.rosatiAdjointSeries`: an integral series on `Fin 3 × ι`, read over `ℂ_p` on
  `ι ⊕ ι`.
* `New.MarkedFrame.eval_rosatiAdjointSeries`: its value at `(a, c)` is the value of the integral
  series at `(a, c, 0)`.
* `New.MarkedFrame.rosatiAdjointSeries_lie`: the adjoint relation in the Lie variables.
* `New.MarkedFrame.rosatiAdjointSeries_mul`: the adjoint relation
  `Wu · P(x, [p] y) = P([p] x, y)`.
* `New.MarkedFrame.exists_adjoint_series_of_rosati`: the three properties together.
* `New.MarkedFrame.eval_ne_swap_of_rosati_unit`: the pairing `Vu(a, c) ≠ Vu(c, a)`.
-/

noncomputable section

namespace New.MarkedFrame

open MvPowerSeries

open Tate.PairingOfAdjoint (Theta)

open ERH.VacuumDescent.CubicalFibreModel (rosatiLog rosatiLog_zero rosatiBlock rosatiBlock_val_mul)

/-! ### The change of variables -/

section Series

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]

/-- The change of variables from three blocks to two groups: the variable `(0, i)` is the
variable `i` of the first group, the variable `(1, i)` is the variable `i` of the second group,
and the variables of the third block are sent to `0`. -/
def rosatiVars (ι : Type) (p : ℕ) [Fact p.Prime] (k : Fin 3 × ι) : MvPowerSeries (ι ⊕ ι) ℂ_[p] :=
  if k.1 = 0 then MvPowerSeries.X (Sum.inl k.2)
  else if k.1 = 1 then MvPowerSeries.X (Sum.inr k.2) else 0

omit [Fintype ι] in
/-- The members of the family `rosatiVars` have no constant terms. -/
theorem constantCoeff_rosatiVars (k : Fin 3 × ι) : constantCoeff (rosatiVars ι p k) = 0 := by
  unfold rosatiVars
  split_ifs
  · exact constantCoeff_X _
  · exact constantCoeff_X _
  · exact map_zero _

omit [Fintype ι] in
/-- The members of the family `rosatiVars` are integral. -/
theorem norm_coeff_rosatiVars_le_one (k : Fin 3 × ι) (e : ι ⊕ ι →₀ ℕ) :
    ‖coeff e (rosatiVars ι p k)‖ ≤ 1 := by
  classical
  have hX : ∀ x : ι ⊕ ι, ‖coeff e (MvPowerSeries.X x : MvPowerSeries (ι ⊕ ι) ℂ_[p])‖ ≤ 1 :=
    fun x ↦ by
      rw [coeff_X]
      split_ifs
      · exact norm_one.le
      · exact norm_zero.trans_le zero_le_one
  unfold rosatiVars
  split_ifs
  · exact hX _
  · exact hX _
  · rw [map_zero]
    exact norm_zero.trans_le zero_le_one

/-- An integral series in three blocks of variables indexed by `Fin 3 × ι`, read over `ℂ_p` in
two groups of variables indexed by `ι ⊕ ι`: the first two blocks are the two groups and the
third block is set to `0`. -/
def rosatiAdjointSeries (G : MvPowerSeries (Fin 3 × ι) (valRingCp p)) :
    MvPowerSeries (ι ⊕ ι) ℂ_[p] :=
  (seriesToCp G).subst (rosatiVars ι p)

/-- The series `rosatiAdjointSeries G` is integral. -/
theorem norm_coeff_rosatiAdjointSeries_le_one (G : MvPowerSeries (Fin 3 × ι) (valRingCp p))
    (e : ι ⊕ ι →₀ ℕ) : ‖coeff e (rosatiAdjointSeries G)‖ ≤ 1 :=
  Tate.Evaluation.norm_coeff_subst_le norm_coeff_rosatiVars_le_one constantCoeff_rosatiVars
    (norm_coeff_map_subtype_le_one G) e

/-- **The value of the series `rosatiAdjointSeries G`** at the point `(a, c)` is the value of the
integral series `G` at the point with coordinates `a` in the first block, `c` in the second and
`0` in the third. -/
theorem eval_rosatiAdjointSeries (G : MvPowerSeries (Fin 3 × ι) (valRingCp p))
    (a c : ι → valRingCp p)
    (hξ : ∀ k : Fin 3 × ι,
      ‖((if k.1 = 0 then a k.2 else if k.1 = 1 then c k.2 else 0 : valRingCp p) : ℂ_[p])‖ < 1) :
    Tate.Evaluation.eval (Sum.elim (fun i ↦ (a i : ℂ_[p])) fun i ↦ (c i : ℂ_[p]))
        (rosatiAdjointSeries G) =
      ((evalInt (fun k : Fin 3 × ι ↦ if k.1 = 0 then a k.2 else if k.1 = 1 then c k.2 else 0) hξ G :
        valRingCp p) : ℂ_[p]) := by
  have hpt : ∀ x : ι ⊕ ι,
      ‖Sum.elim (fun i ↦ (a i : ℂ_[p])) (fun i ↦ (c i : ℂ_[p])) x‖ < 1 := by
    rintro (i | i)
    · exact hξ (0, i)
    · exact hξ (1, i)
  rw [rosatiAdjointSeries, Tate.Evaluation.eval_subst norm_coeff_rosatiVars_le_one
    constantCoeff_rosatiVars (norm_coeff_map_subtype_le_one G) hpt, coe_evalInt]
  refine Tate.Evaluation.eval_congr_point (fun k ↦ ?_) _
  unfold rosatiVars
  split_ifs
  · exact Tate.Evaluation.eval_X _ _
  · exact Tate.Evaluation.eval_X _ _
  · rw [Tate.Evaluation.eval_zero]
    rfl

/-! ### The adjoint relation in the Lie variables -/

/-- The two substitutions, of the change of variables and then of the formal parameters, as one
homomorphism. -/
private theorem subst_subst_eq_comp {Xe : ι → MvPowerSeries ι ℂ_[p]}
    (hs : HasSubst (rosatiVars ι p))
    (hXX : HasSubst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
      fun τ ↦ rename Sum.inr (Xe τ) : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) ℂ_[p]))
    (f : MvPowerSeries (Fin 3 × ι) ℂ_[p]) :
    (f.subst (rosatiVars ι p)).subst
        (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      ((substAlgHom hXX).comp (substAlgHom hs)) f := by
  rw [AlgHom.comp_apply, substAlgHom_apply, substAlgHom_apply]

/-- The chart logarithm at the combination `m Z₀ + n Z₁` of the blocks reads, in the Lie
variables of the two groups, as `m z + n z'`. -/
private theorem rosatiLog_subst {Xe : ι → MvPowerSeries ι ℂ_[p]}
    (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (Z : ι → MvPowerSeries ι ℂ_[p]) (hZX : ∀ i, (Z i).subst Xe = MvPowerSeries.X i)
    (m n : ℕ) (i : ι) :
    ((rosatiLog Z ![m, n, 0] i).subst (rosatiVars ι p)).subst
        (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      (m : ℂ_[p]) • MvPowerSeries.X (Sum.inl i) + (n : ℂ_[p]) • MvPowerSeries.X (Sum.inr i) := by
  have hs : HasSubst (rosatiVars ι p) := hasSubst_of_constantCoeff_zero constantCoeff_rosatiVars
  have hXe : HasSubst Xe := hasSubst_of_constantCoeff_zero hXe0
  have hXX : HasSubst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
      fun τ ↦ rename Sum.inr (Xe τ) : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) ℂ_[p]) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (τ | τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
  have e0 : (rosatiVars ι p ∘ Prod.mk (0 : Fin 3)) =
      (MvPowerSeries.X ∘ Sum.inl : ι → MvPowerSeries (ι ⊕ ι) ℂ_[p]) := rfl
  have e1 : (rosatiVars ι p ∘ Prod.mk (1 : Fin 3)) =
      (MvPowerSeries.X ∘ Sum.inr : ι → MvPowerSeries (ι ⊕ ι) ℂ_[p]) := rfl
  have key0 : ((rename (Prod.mk (0 : Fin 3)) (Z i)).subst (rosatiVars ι p)).subst
      (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      MvPowerSeries.X (Sum.inl i) := by
    calc _ = ((Z i).subst (MvPowerSeries.X ∘ Sum.inl : ι → MvPowerSeries (ι ⊕ ι) ℂ_[p])).subst
            (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) := by
          rw [Cubical.subst_rename (Prod.mk (0 : Fin 3)) hs (Z i), e0]
      _ = (rename Sum.inl (Z i)).subst
            (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) := by
          rw [rename_eq_subst]
      _ = (Z i).subst (fun τ ↦ rename Sum.inl (Xe τ)) := Cubical.subst_rename Sum.inl hXX (Z i)
      _ = rename Sum.inl ((Z i).subst Xe) := (Cubical.rename_subst Sum.inl hXe (Z i)).symm
      _ = MvPowerSeries.X (Sum.inl i) := by rw [hZX, rename_X]
  have key1 : ((rename (Prod.mk (1 : Fin 3)) (Z i)).subst (rosatiVars ι p)).subst
      (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      MvPowerSeries.X (Sum.inr i) := by
    calc _ = ((Z i).subst (MvPowerSeries.X ∘ Sum.inr : ι → MvPowerSeries (ι ⊕ ι) ℂ_[p])).subst
            (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) := by
          rw [Cubical.subst_rename (Prod.mk (1 : Fin 3)) hs (Z i), e1]
      _ = (rename Sum.inr (Z i)).subst
            (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) := by
          rw [rename_eq_subst]
      _ = (Z i).subst (fun τ ↦ rename Sum.inr (Xe τ)) := Cubical.subst_rename Sum.inr hXX (Z i)
      _ = rename Sum.inr ((Z i).subst Xe) := (Cubical.rename_subst Sum.inr hXe (Z i)).symm
      _ = MvPowerSeries.X (Sum.inr i) := by rw [hZX, rename_X]
  rw [subst_subst_eq_comp hs hXX, rosatiLog, Fin.sum_univ_three, map_add, map_add, map_smul,
    map_smul, map_smul, ← subst_subst_eq_comp hs hXX, ← subst_subst_eq_comp hs hXX,
    ← subst_subst_eq_comp hs hXX, key0, key1]
  simp

/-- The unit `b = θ` at the combination `m Z₀ + n Z₁` of the blocks reads, in the Lie variables
of the two groups, as `θ(m z + n z')`. -/
private theorem rosatiFace_subst {θ : MvPowerSeries ι ℂ_[p]} {Xe : ι → MvPowerSeries ι ℂ_[p]}
    (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (Z : ι → MvPowerSeries ι ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (hZX : ∀ i, (Z i).subst Xe = MvPowerSeries.X i)
    (b : (MvPowerSeries ι ℂ_[p])ˣ) (hb : (b : MvPowerSeries ι ℂ_[p]) = θ) (m n : ℕ) :
    ((b.val.subst (rosatiLog Z ![m, n, 0])).subst (rosatiVars ι p)).subst
        (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      Theta θ m n := by
  have hs : HasSubst (rosatiVars ι p) := hasSubst_of_constantCoeff_zero constantCoeff_rosatiVars
  have hXX : HasSubst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
      fun τ ↦ rename Sum.inr (Xe τ) : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) ℂ_[p]) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (τ | τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
  have hlog : HasSubst (rosatiLog Z ![m, n, 0]) :=
    hasSubst_of_constantCoeff_zero (rosatiLog_zero Z hZ _)
  have hlog' : HasSubst fun i ↦ (rosatiLog Z ![m, n, 0] i).subst (rosatiVars ι p) :=
    hasSubst_of_constantCoeff_zero fun i ↦
      (Cubical.constantCoeff_subst_of_zero constantCoeff_rosatiVars _).trans
        (rosatiLog_zero Z hZ _ i)
  rw [subst_comp_subst_apply hlog hs, subst_comp_subst_apply hlog' hXX, hb,
    Tate.PairingOfAdjoint.Theta_def]
  exact congrArg (fun a ↦ θ.subst a) (funext fun i ↦ rosatiLog_subst hXe0 Z hZX m n i)

/-- **The adjoint relation in the Lie variables.** If the integral series `G` in three blocks
reads over `ℂ_p` as the Rosati quotient `rosatiBlock Z hZ p b` of the unit `b = θ`, where the
chart logarithm `Z` is inverse to the formal parameters `Xe`, then the series
`Wu = rosatiAdjointSeries G` satisfies
`Wu(Xe(z), Xe(z')) · θ(z + p z') θ(p z) θ(z') = θ(p z + z') θ(z) θ(p z')`. -/
theorem rosatiAdjointSeries_lie {θ : MvPowerSeries ι ℂ_[p]} {Xe : ι → MvPowerSeries ι ℂ_[p]}
    (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (Z : ι → MvPowerSeries ι ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (hZX : ∀ i, (Z i).subst Xe = MvPowerSeries.X i)
    (b : (MvPowerSeries ι ℂ_[p])ˣ) (hb : (b : MvPowerSeries ι ℂ_[p]) = θ)
    (G : MvPowerSeries (Fin 3 × ι) (valRingCp p))
    (hG : seriesToCp G = ((rosatiBlock Z hZ p b :
      (MvPowerSeries (Fin 3 × ι) ℂ_[p])ˣ) : MvPowerSeries (Fin 3 × ι) ℂ_[p])) :
    (rosatiAdjointSeries G).subst
        (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) *
        (Theta θ 1 p * Theta θ p 0 * Theta θ 0 1) =
      Theta θ p 1 * Theta θ 1 0 * Theta θ 0 p := by
  have hs : HasSubst (rosatiVars ι p) := hasSubst_of_constantCoeff_zero constantCoeff_rosatiVars
  have hXX : HasSubst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
      fun τ ↦ rename Sum.inr (Xe τ) : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) ℂ_[p]) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (τ | τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
  have face := rosatiFace_subst hXe0 Z hZ hZX b hb
  have e1p := face 1 p
  have ep0 := face p 0
  have e01 := face 0 1
  have ep1 := face p 1
  have e10 := face 1 0
  have e0p := face 0 p
  rw [Nat.cast_one] at e1p ep1 e10 e01
  rw [Nat.cast_zero] at ep0 e01 e10 e0p
  have h := congrArg ((substAlgHom hXX).comp (substAlgHom hs)) (rosatiBlock_val_mul Z hZ p b)
  simp only [map_mul] at h
  simp only [← subst_subst_eq_comp hs hXX] at h
  rw [e1p, ep0, e01, ep1, e10, e0p] at h
  rw [rosatiAdjointSeries, hG]
  exact h

end Series

/-! ### The adjoint unit and the pairing -/

section Pairing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- **The series `rosatiAdjointSeries G` is an adjoint unit of multiplication by `p`.** If the
integral series `G` in three blocks reads over `ℂ_p` as the Rosati quotient
`rosatiBlock Z hZ p b` of the unit `b = θ`, where the chart logarithm `Z` is inverse to the
formal parameters `Xe`, then `Wu = rosatiAdjointSeries G` satisfies
`Wu · P(x, [p] y) = P([p] x, y)`. -/
theorem rosatiAdjointSeries_mul {θ : MvPowerSeries ι ℂ_[p]} {Xe Sp : ι → MvPowerSeries ι ℂ_[p]}
    {P Vu : MvPowerSeries (ι ⊕ ι) ℂ_[p]}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p θ Xe Sp P Vu)
    (hθ : constantCoeff θ = 1) (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : ι → MvPowerSeries ι ℂ_[p], (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst Xe = MvPowerSeries.X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : ℂ_[p])) (Xe i))
    (Z : ι → MvPowerSeries ι ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (hZX : ∀ i, (Z i).subst Xe = MvPowerSeries.X i)
    (b : (MvPowerSeries ι ℂ_[p])ˣ) (hb : (b : MvPowerSeries ι ℂ_[p]) = θ)
    (G : MvPowerSeries (Fin 3 × ι) (valRingCp p))
    (hG : seriesToCp G = ((rosatiBlock Z hZ p b :
      (MvPowerSeries (Fin 3 × ι) ℂ_[p])ˣ) : MvPowerSeries (Fin 3 × ι) ℂ_[p])) :
    rosatiAdjointSeries G *
        P.subst (Sum.elim (fun τ ↦ MvPowerSeries.X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)) =
      P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ MvPowerSeries.X (Sum.inr τ)) :=
  Tate.PairingOfAdjoint.adjoint_of_lie hθ hXe0 hinv hSp0 hXp hIs.1
    (rosatiAdjointSeries_lie hXe0 Z hZ hZX b hb G hG)

/-- **The adjoint series of the Rosati quotient**: an integral series `Wu` in the variables
`ι ⊕ ι` with `Wu · P(x, [p] y) = P([p] x, y)` whose value at every point `(a, c)` is the value of
the integral series `G` at the point `(a, c, 0)` of the three blocks. -/
theorem exists_adjoint_series_of_rosati {θ : MvPowerSeries ι ℂ_[p]}
    {Xe Sp : ι → MvPowerSeries ι ℂ_[p]} {P Vu : MvPowerSeries (ι ⊕ ι) ℂ_[p]}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p θ Xe Sp P Vu)
    (hθ : constantCoeff θ = 1) (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : ι → MvPowerSeries ι ℂ_[p], (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst Xe = MvPowerSeries.X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : ℂ_[p])) (Xe i))
    (Z : ι → MvPowerSeries ι ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (hZX : ∀ i, (Z i).subst Xe = MvPowerSeries.X i)
    (b : (MvPowerSeries ι ℂ_[p])ˣ) (hb : (b : MvPowerSeries ι ℂ_[p]) = θ)
    (G : MvPowerSeries (Fin 3 × ι) (valRingCp p))
    (hG : seriesToCp G = ((rosatiBlock Z hZ p b :
      (MvPowerSeries (Fin 3 × ι) ℂ_[p])ˣ) : MvPowerSeries (Fin 3 × ι) ℂ_[p])) :
    ∃ Wu : MvPowerSeries (ι ⊕ ι) ℂ_[p], (∀ e, ‖coeff e Wu‖ ≤ 1) ∧
      Wu * P.subst (Sum.elim (fun τ ↦ MvPowerSeries.X (Sum.inl τ))
          fun τ ↦ rename Sum.inr (Sp τ)) =
        P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ MvPowerSeries.X (Sum.inr τ)) ∧
      ∀ (a c : ι → valRingCp p)
        (hξ : ∀ k : Fin 3 × ι, ‖((if k.1 = 0 then a k.2 else if k.1 = 1 then c k.2 else 0 :
          valRingCp p) : ℂ_[p])‖ < 1),
        Tate.Evaluation.eval (Sum.elim (fun i ↦ (a i : ℂ_[p])) fun i ↦ (c i : ℂ_[p])) Wu =
          ((evalInt (fun k : Fin 3 × ι ↦ if k.1 = 0 then a k.2 else if k.1 = 1 then c k.2 else 0)
            hξ G : valRingCp p) : ℂ_[p]) :=
  ⟨rosatiAdjointSeries G, norm_coeff_rosatiAdjointSeries_le_one G,
    rosatiAdjointSeries_mul hIs hθ hXe0 hinv hSp0 hXp Z hZ hZX b hb G hG,
    eval_rosatiAdjointSeries G⟩

/-- **The pairing from the Rosati unit in three blocks.** Let `(P, Vu)` be a Poincaré series of
the frame `θ` in the formal parameters `Xe`, with its two-variable unit. Let `G` be an integral
series in three blocks which reads over `ℂ_p` as the Rosati quotient `rosatiBlock Z hZ p b` of the
unit `b = θ`, where the chart logarithm `Z` is inverse to the formal parameters `Xe`. If the value
of `G` at the point `(a, c, 0)` is not `1`, then `Vu` takes different values at `(a, c)` and at
`(c, a)`. -/
theorem eval_ne_swap_of_rosati_unit {θ : MvPowerSeries ι ℂ_[p]}
    {Xe Sp : ι → MvPowerSeries ι ℂ_[p]} {P Vu : MvPowerSeries (ι ⊕ ι) ℂ_[p]}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p θ Xe Sp P Vu)
    (hθ : constantCoeff θ = 1) (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : ι → MvPowerSeries ι ℂ_[p], (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst Xe = MvPowerSeries.X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : ℂ_[p])) (Xe i))
    (Z : ι → MvPowerSeries ι ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (hZX : ∀ i, (Z i).subst Xe = MvPowerSeries.X i)
    (b : (MvPowerSeries ι ℂ_[p])ˣ) (hb : (b : MvPowerSeries ι ℂ_[p]) = θ)
    (G : MvPowerSeries (Fin 3 × ι) (valRingCp p))
    (hG : seriesToCp G = ((rosatiBlock Z hZ p b :
      (MvPowerSeries (Fin 3 × ι) ℂ_[p])ˣ) : MvPowerSeries (Fin 3 × ι) ℂ_[p]))
    {a c : ι → valRingCp p}
    (hξ : ∀ k : Fin 3 × ι, ‖((if k.1 = 0 then a k.2 else if k.1 = 1 then c k.2 else 0 :
      valRingCp p) : ℂ_[p])‖ < 1)
    (hne : ((evalInt (fun k : Fin 3 × ι ↦ if k.1 = 0 then a k.2 else if k.1 = 1 then c k.2 else 0)
        hξ G : valRingCp p) : ℂ_[p]) ≠ 1) :
    Tate.Evaluation.eval (Sum.elim (fun i ↦ (a i : ℂ_[p])) fun i ↦ (c i : ℂ_[p])) Vu ≠
      Tate.Evaluation.eval (Sum.elim (fun i ↦ (c i : ℂ_[p])) fun i ↦ (a i : ℂ_[p])) Vu := by
  obtain ⟨Wu, hWu, hmul, hval⟩ :=
    exists_adjoint_series_of_rosati hIs hθ hXe0 hinv hSp0 hXp Z hZ hZX b hb G hG
  refine Tate.PairingOfAdjoint.hN_of_adjoint hIs hSp0 hWu hmul (fun i ↦ hξ (0, i))
    (fun i ↦ hξ (1, i)) ?_
  rw [hval a c hξ]
  exact hne

end Pairing

end New.MarkedFrame
