import New.Derivatives.Vacuum.MarkedSmoothGroupChart
import New.Derivatives.Vacuum.FormalPointEvaluation
import Lib.GroupScheme.Tate.PairingOfAdjoint

/-!
# The adjoint unit of multiplication by `p`, read from the square chart

Two vocabularies describe the same power series in two groups of variables.

* In the vocabulary of the marked frames the two groups are indexed by `Fin 2 × ι`; the Rosati
  quotient of a frame `f` is `New.MarkedFrame.poincare f a 1 / New.MarkedFrame.poincare f 1 b`, and
  an integral series `W` on the square chart is read in the Lie variables by
  `New.MarkedFrame.coordinatePullback` and evaluated at an integral point by
  `New.MarkedFrame.evalInt`.
* In the vocabulary of `Tate.PairingOfAdjoint` the two groups are indexed by `ι ⊕ ι`; the series
  `θ(c z + d z')` is `Tate.PairingOfAdjoint.Theta θ c d`, and the adjoint unit `Wu` of
  multiplication by `p` satisfies `Wu · P(x, [p] y) = P([p] x, y)`.

This file changes the variables along the bijection `Fin 2 × ι ≃ ι ⊕ ι`. If the integral unit
`W` of the square chart of the formal parameters `Xe` reads, in the Lie variables, as the Rosati
quotient `poincare f p 1 / poincare f 1 p` of a frame `f = c · θ`, then the reindexed series
`New.MarkedFrame.adjointSeries W` is an integral adjoint unit of multiplication by `p`, and its
value at the point `(a, b)` is the value of `W`. Hence `W(a, b) ≠ 1` gives the pairing
`Vu(a, b) ≠ Vu(b, a)`, the hypothesis `hN` of
`Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`.

## Main definitions and results

* `New.MarkedFrame.chartSum`: the bijection `Fin 2 × ι ≃ ι ⊕ ι`.
* `New.MarkedFrame.adjointSeries`: an integral series on `Fin 2 × ι`, read over `ℂ_p` on `ι ⊕ ι`.
* `New.MarkedFrame.eval_adjointSeries`: its value at `(a, b)` is the value of the integral series.
* `New.MarkedFrame.rename_pull`: `New.MarkedFrame.pull` in the variables `ι ⊕ ι`.
* `New.MarkedFrame.adjointSeries_lie`: the adjoint relation in the Lie variables.
* `New.MarkedFrame.adjointSeries_mul`: the adjoint relation `Wu · P(x, [p] y) = P([p] x, y)`.
* `New.MarkedFrame.exists_adjoint_series`: the three properties of the reindexed series together.
* `New.MarkedFrame.eval_ne_swap_of_chart_unit`: the pairing `Vu(a, b) ≠ Vu(b, a)`.
-/

noncomputable section

namespace New.MarkedFrame

open MvPowerSeries

open Tate.PairingOfAdjoint (Theta)

/-! ### The bijection between the two indexings of two groups of variables -/

/-- The bijection between the two indexings of two groups of variables: `(0, i)` is the variable
`i` of the first group and `(1, i)` the variable `i` of the second group. -/
def chartSum (ι : Type) : Fin 2 × ι ≃ ι ⊕ ι where
  toFun k := if k.1 = 0 then Sum.inl k.2 else Sum.inr k.2
  invFun := Sum.elim (fun i ↦ (0, i)) fun i ↦ (1, i)
  left_inv := by
    rintro ⟨b, i⟩
    fin_cases b <;> rfl
  right_inv := by
    rintro (i | i) <;> rfl

/-- The bijection `chartSum` sends `(0, i)` to the variable `i` of the first group. -/
@[simp]
theorem chartSum_zero {ι : Type} (i : ι) : chartSum ι (0, i) = Sum.inl i :=
  rfl

/-- The bijection `chartSum` sends `(1, i)` to the variable `i` of the second group. -/
@[simp]
theorem chartSum_one {ι : Type} (i : ι) : chartSum ι (1, i) = Sum.inr i :=
  rfl

/-- The composite of `chartSum` with the inclusion of the group of variables `b`. -/
theorem chartSum_comp_mk {ι : Type} (b : Fin 2) :
    (chartSum ι ∘ fun z : ι ↦ (b, z)) = if b = 0 then Sum.inl else Sum.inr := by
  fin_cases b <;> rfl

/-! ### Evaluation and renaming of the variables -/

/-- **Evaluation is invariant under renaming the variables along a bijection**: the value of the
renamed series at `ξ` is the value of the series at `ξ ∘ e`. -/
theorem eval_rename_equiv {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {σ τ : Type*} [Finite σ] [Finite τ] (e : σ ≃ τ) {G : MvPowerSeries σ K}
    (hG : ∀ a, ‖coeff a G‖ ≤ 1) {ξ : τ → K} (hξ : ∀ x, ‖ξ x‖ < 1) :
    Tate.Evaluation.eval ξ (rename e G) = Tate.Evaluation.eval (ξ ∘ e) G := by
  classical
  have hX : ∀ (t : σ) (a : τ →₀ ℕ),
      ‖coeff a ((MvPowerSeries.X ∘ e : σ → MvPowerSeries τ K) t)‖ ≤ 1 := fun t a ↦ by
    rw [Function.comp_apply, coeff_X]
    split_ifs
    · exact norm_one.le
    · exact norm_zero.trans_le zero_le_one
  have hX0 : ∀ t : σ, constantCoeff ((MvPowerSeries.X ∘ e : σ → MvPowerSeries τ K) t) = 0 :=
    fun t ↦ constantCoeff_X _
  rw [rename_eq_subst, Tate.Evaluation.eval_subst hX hX0 hG hξ]
  refine congrArg (fun η ↦ Tate.Evaluation.eval η G) (funext fun t ↦ ?_)
  exact Tate.Evaluation.eval_X ξ (e t)

/-! ### The reindexed series -/

section Series

variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]

/-- An integral series in two groups of variables indexed by `Fin 2 × ι`, read over `ℂ_p` with
the two groups indexed by `ι ⊕ ι`. -/
def adjointSeries (W : MvPowerSeries (Fin 2 × ι) (valRingCp p)) : MvPowerSeries (ι ⊕ ι) ℂ_[p] :=
  MvPowerSeries.map (valRingCp p).subtype (rename (chartSum ι) W)

omit [Fintype ι] in
/-- The reindexed series is the series read over `ℂ_p`, with its variables renamed. -/
theorem adjointSeries_eq_rename (W : MvPowerSeries (Fin 2 × ι) (valRingCp p)) :
    adjointSeries W = rename (chartSum ι) (MvPowerSeries.map (valRingCp p).subtype W) :=
  (rename_map (chartSum ι) (valRingCp p).subtype W).symm

omit [Fintype ι] in
/-- The reindexed series is integral. -/
theorem norm_coeff_adjointSeries_le_one (W : MvPowerSeries (Fin 2 × ι) (valRingCp p))
    (a : ι ⊕ ι →₀ ℕ) : ‖coeff a (adjointSeries W)‖ ≤ 1 :=
  norm_coeff_map_subtype_le_one _ a

/-- **The value of the reindexed series** at the point `(a, b)` is the value of the integral
series at the point with coordinates `a` in the first group and `b` in the second. -/
theorem eval_adjointSeries (W : MvPowerSeries (Fin 2 × ι) (valRingCp p)) (a b : ι → valRingCp p)
    (hξ : ∀ k : Fin 2 × ι, ‖((if k.1 = 0 then a k.2 else b k.2 : valRingCp p) : ℂ_[p])‖ < 1) :
    Tate.Evaluation.eval (Sum.elim (fun i ↦ (a i : ℂ_[p])) fun i ↦ (b i : ℂ_[p]))
        (adjointSeries W) =
      ((evalInt (fun k : Fin 2 × ι ↦ if k.1 = 0 then a k.2 else b k.2) hξ W : valRingCp p) :
        ℂ_[p]) := by
  have hpt : ∀ x : ι ⊕ ι,
      ‖Sum.elim (fun i ↦ (a i : ℂ_[p])) (fun i ↦ (b i : ℂ_[p])) x‖ < 1 := by
    rintro (i | i)
    · exact hξ (0, i)
    · exact hξ (1, i)
  rw [adjointSeries_eq_rename, eval_rename_equiv (chartSum ι) (norm_coeff_map_subtype_le_one W) hpt,
    coe_evalInt]
  refine congrArg (fun η ↦ Tate.Evaluation.eval η _) (funext ?_)
  rintro ⟨c, i⟩
  fin_cases c <;> rfl

/-- **The pull-back by a sum of two increments, in the variables `ι ⊕ ι`**: the series
`F(l₀ z + l₁ z')`. -/
theorem rename_pull {R : Type} [CommRing R] (l : Fin 2 → ι → R) (F : MvPowerSeries ι R) :
    rename (chartSum ι) (pull l F) =
      F.subst (fun x ↦ (l 0 x • MvPowerSeries.X (Sum.inl x) + l 1 x • MvPowerSeries.X (Sum.inr x) :
        MvPowerSeries (ι ⊕ ι) R)) := by
  have hs : HasSubst fun x ↦ ∑ t : Fin 2, l t x •
      (MvPowerSeries.X (t, x) : MvPowerSeries (Fin 2 × ι) R) :=
    hasSubst_of_constantCoeff_zero (by simp)
  rw [pull, substAlgHom_apply, Cubical.rename_subst (chartSum ι) hs F]
  refine congrArg (fun a ↦ F.subst a) (funext fun x ↦ ?_)
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul, rename_X, rename_X]
  rfl

/-- The pull-back of `θ` by `a z + b z'` for two scalars, in the variables `ι ⊕ ι`, is
`Tate.PairingOfAdjoint.Theta θ a b`. -/
theorem rename_pull_const (θ : MvPowerSeries ι ℂ_[p]) (a b : ℂ_[p]) :
    rename (chartSum ι) (pull ![fun _ ↦ a, fun _ ↦ b] θ) = Theta θ a b :=
  rename_pull _ θ

/-- The pull-back of the frame `f = c · θ` by `a z + b z'`, in the variables `ι ⊕ ι`. -/
theorem rename_pull_frame {θ : MvPowerSeries ι ℂ_[p]} {f : MvPowerSeries ι ℂ_[p]} {c : ℂ_[p]}
    (hf : f = MvPowerSeries.C c * θ) (a b : ℂ_[p]) :
    rename (chartSum ι) (pull ![fun _ ↦ a, fun _ ↦ b] f) =
      MvPowerSeries.C c * Theta θ a b := by
  have hC : pull ![fun _ : ι ↦ a, fun _ : ι ↦ b] (MvPowerSeries.C c : MvPowerSeries ι ℂ_[p]) =
      MvPowerSeries.C c := by
    rw [pull, substAlgHom_apply, subst_C]
  have hC' : rename (chartSum ι) (MvPowerSeries.C c : MvPowerSeries (Fin 2 × ι) ℂ_[p]) =
      MvPowerSeries.C c := by
    rw [rename_eq_subst, subst_C]
  rw [hf, map_mul, map_mul, hC, hC', rename_pull_const]

/-- The Rosati quotient, with its denominators cleared, in the group of units. -/
private theorem poincare_quotient_mul {R : Type} [CommRing R] (f : (MvPowerSeries ι R)ˣ)
    (a b : ι → R) :
    poincare f a 1 / poincare f 1 b *
        (pullUnit ![1, b] f * pullUnit ![a, 0] f * pullUnit ![0, 1] f) =
      pullUnit ![a, 1] f * pullUnit ![1, 0] f * pullUnit ![0, b] f := by
  rw [poincare, poincare, div_div_div_eq, div_mul_eq_mul_div, div_eq_iff_eq_mul]
  ac_rfl

/-- **The adjoint relation in the Lie variables.** If the integral series `W` of the square chart
of the formal parameters `Xe` reads in the Lie variables as the Rosati quotient
`poincare f p 1 / poincare f 1 p` of the frame `f = c · θ`, then the reindexed series `Wu`
satisfies `Wu(Xe(z), Xe(z')) · θ(z + p z') θ(p z) θ(z') = θ(p z + z') θ(z) θ(p z')`. -/
theorem adjointSeries_lie {θ : MvPowerSeries ι ℂ_[p]} {Xe : ι → MvPowerSeries ι ℂ_[p]}
    (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (f : (MvPowerSeries ι ℂ_[p])ˣ) (c : ℂ_[p]) (hf : (f : MvPowerSeries ι ℂ_[p]) = MvPowerSeries.C c * θ)
    (hcent : ∀ k : Fin 2 × ι, constantCoeff
      ((MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2)) = 0)
    (W : MvPowerSeries (Fin 2 × ι) (valRingCp p))
    (hW : coordinatePullback (fun k : Fin 2 × ι ↦
          (MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2)) hcent W =
      ((poincare f (fun _ ↦ (p : ℂ_[p])) 1 / poincare f 1 (fun _ ↦ (p : ℂ_[p])) :
        (MvPowerSeries (Fin 2 × ι) ℂ_[p])ˣ) : MvPowerSeries (Fin 2 × ι) ℂ_[p])) :
    (adjointSeries W).subst
        (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) *
        (Theta θ 1 p * Theta θ p 0 * Theta θ 0 1) =
      Theta θ p 1 * Theta θ 1 0 * Theta θ 0 p := by
  set T : Fin 2 × ι → MvPowerSeries (Fin 2 × ι) ℂ_[p] := fun k ↦
    (MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2) with hTdef
  have hT : HasSubst T := hasSubst_of_constantCoeff_zero hcent
  have hXX : HasSubst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ))
      fun τ ↦ rename Sum.inr (Xe τ) : ι ⊕ ι → MvPowerSeries (ι ⊕ ι) ℂ_[p]) := by
    refine hasSubst_of_constantCoeff_zero ?_
    rintro (τ | τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
    · exact (constantCoeff_rename _ _).trans (hXe0 τ)
  -- the substitution of the formal parameters, in the two indexings
  have hsub : (adjointSeries W).subst
      (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) =
      rename (chartSum ι) (coordinatePullback T hcent W) := by
    have h1 : coordinatePullback T hcent W =
        (MvPowerSeries.map (valRingCp p).subtype W).subst T :=
      substAlgHom_apply hT _
    rw [h1, Cubical.rename_subst (chartSum ι) hT, adjointSeries_eq_rename,
      Cubical.subst_rename (chartSum ι) hXX]
    refine congrArg (fun a ↦ (MvPowerSeries.map (valRingCp p).subtype W).subst a) (funext ?_)
    rintro ⟨b, i⟩
    change _ = rename (chartSum ι) (rename (fun z : ι ↦ (b, z)) (Xe i))
    rw [rename_rename]
    fin_cases b <;> rfl
  -- the Rosati quotient with its denominators cleared
  have hq := congrArg (fun u : (MvPowerSeries (Fin 2 × ι) ℂ_[p])ˣ ↦
    rename (chartSum ι) (u : MvPowerSeries (Fin 2 × ι) ℂ_[p]))
    (poincare_quotient_mul f (fun _ ↦ (p : ℂ_[p])) (fun _ ↦ (p : ℂ_[p])))
  have e1p : rename (chartSum ι) (pull ![1, fun _ ↦ (p : ℂ_[p])] (f : MvPowerSeries ι ℂ_[p])) =
      MvPowerSeries.C c * Theta θ 1 p := rename_pull_frame hf 1 p
  have ep0 : rename (chartSum ι) (pull ![fun _ ↦ (p : ℂ_[p]), 0] (f : MvPowerSeries ι ℂ_[p])) =
      MvPowerSeries.C c * Theta θ p 0 := rename_pull_frame hf p 0
  have e01 : rename (chartSum ι) (pull ![0, 1] (f : MvPowerSeries ι ℂ_[p])) =
      MvPowerSeries.C c * Theta θ 0 1 := rename_pull_frame hf 0 1
  have ep1 : rename (chartSum ι) (pull ![fun _ ↦ (p : ℂ_[p]), 1] (f : MvPowerSeries ι ℂ_[p])) =
      MvPowerSeries.C c * Theta θ p 1 := rename_pull_frame hf p 1
  have e10 : rename (chartSum ι) (pull ![1, 0] (f : MvPowerSeries ι ℂ_[p])) =
      MvPowerSeries.C c * Theta θ 1 0 := rename_pull_frame hf 1 0
  have e0p : rename (chartSum ι) (pull ![0, fun _ ↦ (p : ℂ_[p])] (f : MvPowerSeries ι ℂ_[p])) =
      MvPowerSeries.C c * Theta θ 0 p := rename_pull_frame hf 0 p
  have hq' : rename (chartSum ι) (coordinatePullback T hcent W) *
      (MvPowerSeries.C c * Theta θ 1 p * (MvPowerSeries.C c * Theta θ p 0) *
        (MvPowerSeries.C c * Theta θ 0 1)) =
      MvPowerSeries.C c * Theta θ p 1 * (MvPowerSeries.C c * Theta θ 1 0) *
        (MvPowerSeries.C c * Theta θ 0 p) := by
    rw [hW, ← e1p, ← ep0, ← e01, ← ep1, ← e10, ← e0p, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul]
    exact hq
  -- the constant `c` of the frame is not zero and cancels
  have hc : c ≠ 0 := by
    rintro rfl
    have h0 : (f : MvPowerSeries ι ℂ_[p]) = 0 := by rw [hf, map_zero, zero_mul]
    exact f.ne_zero h0
  have hC3 : (MvPowerSeries.C c : MvPowerSeries (ι ⊕ ι) ℂ_[p]) ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 fun h ↦ hc ?_
    have h2 := congrArg constantCoeff h
    rwa [constantCoeff_C, map_zero] at h2
  rw [hsub]
  refine mul_left_cancel₀ hC3 ?_
  calc _ = rename (chartSum ι) (coordinatePullback T hcent W) *
          (MvPowerSeries.C c * Theta θ 1 p * (MvPowerSeries.C c * Theta θ p 0) *
            (MvPowerSeries.C c * Theta θ 0 1)) := by ring
    _ = _ := hq'
    _ = _ := by ring

end Series

/-! ### The adjoint unit and the pairing -/

section Pairing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- **The reindexed series is an adjoint unit of multiplication by `p`.** If the integral series
`W` of the square chart of the formal parameters `Xe` reads in the Lie variables as the Rosati
quotient `poincare f p 1 / poincare f 1 p` of the frame `f = c · θ`, then the reindexed series
`Wu` satisfies `Wu · P(x, [p] y) = P([p] x, y)`. -/
theorem adjointSeries_mul {θ : MvPowerSeries ι ℂ_[p]} {Xe Sp : ι → MvPowerSeries ι ℂ_[p]}
    {P Vu : MvPowerSeries (ι ⊕ ι) ℂ_[p]}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p θ Xe Sp P Vu)
    (hθ : constantCoeff θ = 1) (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : ι → MvPowerSeries ι ℂ_[p], (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst Xe = MvPowerSeries.X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : ℂ_[p])) (Xe i))
    (f : (MvPowerSeries ι ℂ_[p])ˣ) (c : ℂ_[p]) (hf : (f : MvPowerSeries ι ℂ_[p]) = MvPowerSeries.C c * θ)
    (hcent : ∀ k : Fin 2 × ι, constantCoeff
      ((MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2)) = 0)
    (W : MvPowerSeries (Fin 2 × ι) (valRingCp p))
    (hW : coordinatePullback (fun k : Fin 2 × ι ↦
          (MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2)) hcent W =
      ((poincare f (fun _ ↦ (p : ℂ_[p])) 1 / poincare f 1 (fun _ ↦ (p : ℂ_[p])) :
        (MvPowerSeries (Fin 2 × ι) ℂ_[p])ˣ) : MvPowerSeries (Fin 2 × ι) ℂ_[p])) :
    adjointSeries W *
        P.subst (Sum.elim (fun τ ↦ MvPowerSeries.X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)) =
      P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ MvPowerSeries.X (Sum.inr τ)) :=
  Tate.PairingOfAdjoint.adjoint_of_lie hθ hXe0 hinv hSp0 hXp hIs.1
    (adjointSeries_lie hXe0 f c hf hcent W hW)

/-- **The adjoint series of the square chart**: an integral series `Wu` in the variables `ι ⊕ ι`
with `Wu · P(x, [p] y) = P([p] x, y)` whose value at every point `(a, b)` is the value of the
integral series `W` of the square chart. -/
theorem exists_adjoint_series {θ : MvPowerSeries ι ℂ_[p]} {Xe Sp : ι → MvPowerSeries ι ℂ_[p]}
    {P Vu : MvPowerSeries (ι ⊕ ι) ℂ_[p]}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p θ Xe Sp P Vu)
    (hθ : constantCoeff θ = 1) (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : ι → MvPowerSeries ι ℂ_[p], (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst Xe = MvPowerSeries.X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : ℂ_[p])) (Xe i))
    (f : (MvPowerSeries ι ℂ_[p])ˣ) (c : ℂ_[p]) (hf : (f : MvPowerSeries ι ℂ_[p]) = MvPowerSeries.C c * θ)
    (hcent : ∀ k : Fin 2 × ι, constantCoeff
      ((MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2)) = 0)
    (W : MvPowerSeries (Fin 2 × ι) (valRingCp p))
    (hW : coordinatePullback (fun k : Fin 2 × ι ↦
          (MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2)) hcent W =
      ((poincare f (fun _ ↦ (p : ℂ_[p])) 1 / poincare f 1 (fun _ ↦ (p : ℂ_[p])) :
        (MvPowerSeries (Fin 2 × ι) ℂ_[p])ˣ) : MvPowerSeries (Fin 2 × ι) ℂ_[p])) :
    ∃ Wu : MvPowerSeries (ι ⊕ ι) ℂ_[p], (∀ a, ‖coeff a Wu‖ ≤ 1) ∧
      Wu * P.subst (Sum.elim (fun τ ↦ MvPowerSeries.X (Sum.inl τ))
          fun τ ↦ rename Sum.inr (Sp τ)) =
        P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Sp τ)) fun τ ↦ MvPowerSeries.X (Sum.inr τ)) ∧
      ∀ (a b : ι → valRingCp p)
        (hξ : ∀ k : Fin 2 × ι, ‖((if k.1 = 0 then a k.2 else b k.2 : valRingCp p) : ℂ_[p])‖ < 1),
        Tate.Evaluation.eval (Sum.elim (fun i ↦ (a i : ℂ_[p])) fun i ↦ (b i : ℂ_[p])) Wu =
          ((evalInt (fun k : Fin 2 × ι ↦ if k.1 = 0 then a k.2 else b k.2) hξ W : valRingCp p) :
            ℂ_[p]) :=
  ⟨adjointSeries W, norm_coeff_adjointSeries_le_one W,
    adjointSeries_mul hIs hθ hXe0 hinv hSp0 hXp f c hf hcent W hW, eval_adjointSeries W⟩

/-- **The pairing from the unit of the square chart.** Let `(P, Vu)` be a Poincaré series of the
frame `θ` in the formal parameters `Xe`, with its two-variable unit. Let `W` be an integral unit
on the square chart of the parameters `Xe` which reads in the Lie variables as the Rosati
quotient `poincare f p 1 / poincare f 1 p` of the frame `f = c · θ`. If the value of `W` at the
point `(a, b)` is not `1`, then `Vu` takes different values at `(a, b)` and at `(b, a)`. -/
theorem eval_ne_swap_of_chart_unit {θ : MvPowerSeries ι ℂ_[p]} {Xe Sp : ι → MvPowerSeries ι ℂ_[p]}
    {P Vu : MvPowerSeries (ι ⊕ ι) ℂ_[p]}
    (hIs : Tate.LogDerivativeUnitOfCube.IsPoincare p θ Xe Sp P Vu)
    (hθ : constantCoeff θ = 1) (hXe0 : ∀ τ, constantCoeff (Xe τ) = 0)
    (hinv : ∃ y : ι → MvPowerSeries ι ℂ_[p], (∀ τ, constantCoeff (y τ) = 0) ∧
      (∀ τ, (Xe τ).subst y = MvPowerSeries.X τ) ∧ ∀ τ, (y τ).subst Xe = MvPowerSeries.X τ)
    (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : ℂ_[p])) (Xe i))
    (f : (MvPowerSeries ι ℂ_[p])ˣ) (c : ℂ_[p]) (hf : (f : MvPowerSeries ι ℂ_[p]) = MvPowerSeries.C c * θ)
    (hcent : ∀ k : Fin 2 × ι, constantCoeff
      ((MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2)) = 0)
    (W : (MvPowerSeries (Fin 2 × ι) (valRingCp p))ˣ)
    (hW : coordinatePullback (fun k : Fin 2 × ι ↦
          (MvPowerSeries.rename (R := ℂ_[p]) (fun z : ι ↦ (k.1, z))).toRingHom (Xe k.2)) hcent
        (W : MvPowerSeries (Fin 2 × ι) (valRingCp p)) =
      ((poincare f (fun _ ↦ (p : ℂ_[p])) 1 / poincare f 1 (fun _ ↦ (p : ℂ_[p])) :
        (MvPowerSeries (Fin 2 × ι) ℂ_[p])ˣ) : MvPowerSeries (Fin 2 × ι) ℂ_[p]))
    {a b : ι → valRingCp p}
    (hξ : ∀ k : Fin 2 × ι, ‖((if k.1 = 0 then a k.2 else b k.2 : valRingCp p) : ℂ_[p])‖ < 1)
    (hne : ((evalInt (fun k : Fin 2 × ι ↦ if k.1 = 0 then a k.2 else b k.2) hξ
        (W : MvPowerSeries (Fin 2 × ι) (valRingCp p)) : valRingCp p) : ℂ_[p]) ≠ 1) :
    Tate.Evaluation.eval (Sum.elim (fun i ↦ (a i : ℂ_[p])) fun i ↦ (b i : ℂ_[p])) Vu ≠
      Tate.Evaluation.eval (Sum.elim (fun i ↦ (b i : ℂ_[p])) fun i ↦ (a i : ℂ_[p])) Vu := by
  obtain ⟨Wu, hWu, hmul, hval⟩ :=
    exists_adjoint_series hIs hθ hXe0 hinv hSp0 hXp f c hf hcent
      (W : MvPowerSeries (Fin 2 × ι) (valRingCp p)) hW
  refine Tate.PairingOfAdjoint.hN_of_adjoint hIs hSp0 hWu hmul (fun i ↦ hξ (0, i))
    (fun i ↦ hξ (1, i)) ?_
  rw [hval a b hξ]
  exact hne

end Pairing

end New.MarkedFrame
