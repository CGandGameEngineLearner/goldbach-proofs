import New.Derivatives.Divisibility.CubicalMultiplication
import Lib.GroupScheme.Cubical.FiveCopy

/-!
# A cubical frame from an integral chart

Two formulations of "a rigidified symmetric cubical line on a formal group over the valuation
ring of `ℂ_[p]`" are in use.

* In `ERH.CubicalMultiplication` the data are written in the *chart parameters*: the chart
  logarithm `Z` (the Lie coordinates as series in the chart parameters), a frame `u`, and the
  hypotheses `HasIntegralAddition Z`, `HasIntegralCube Z hZ u`.
* In `Cubical.CubicalFrame` the data are written in the *Lie variables*: the inverse family `x`
  (the chart parameters as series in the Lie variables) and a normalised series `θ`; "integral in
  the parameters of `κ` copies" is membership in the range of `Cubical.intHom`.

This file is the bridge from the first to the second: composing with `x` in each copy carries a
series with integral coefficients in the chart parameters of `κ` copies to an element of the range
of `Cubical.intHom`, and the pulled-back frame `blockFrame Z hZ u S` to `u(∑ a ∈ S, z_a)`.

## Main results

* `ERH.CubicalMultiplication.cube_of_hasIntegralCube`: the `cube` field.
* `ERH.CubicalMultiplication.group_of_hasIntegralAddition`: the `group` field.
* `ERH.CubicalMultiplication.symm_of_integral_symmetry`: the `symm` field.
* `ERH.CubicalMultiplication.cubicalFrame_of_chart`: the assembled `Cubical.CubicalFrame`.
-/

noncomputable section

namespace ERH.CubicalMultiplication

open New MvPowerSeries Finset

section Bridge

variable {σ : Type} [Fintype σ] {p : ℕ} [Fact p.Prime]

/-- The chart parameters of `κ` copies as series in the Lie variables of `κ` copies, indexed as
in `ERH.CubicalMultiplication` (copy first). -/
def copyChart (x : σ → MvPowerSeries σ ℂ_[p]) (κ : Type) :
    κ × σ → MvPowerSeries (σ × κ) ℂ_[p] :=
  Cubical.copies x κ ∘ Prod.swap

theorem constantCoeff_copyChart {x : σ → MvPowerSeries σ ℂ_[p]}
    (hx : ∀ i, constantCoeff (x i) = 0) (κ : Type) (v : κ × σ) :
    constantCoeff (copyChart x κ v) = 0 :=
  Cubical.constantCoeff_copies hx κ _

/-- A series with integral coefficients in the chart parameters of `κ` copies, composed with `x`
in each copy, is integral in the parameters of the `κ` copies in the sense of `Cubical.intHom`. -/
theorem intHom_rename_swap {x : σ → MvPowerSeries σ ℂ_[p]}
    (hx : ∀ i, constantCoeff (x i) = 0) (κ : Type) [Fintype κ]
    (g : MvPowerSeries (κ × σ) (valRingCp p)) :
    Cubical.intHom (valRingCp p) (Cubical.constantCoeff_copies hx κ) (rename Prod.swap g) =
      (seriesToCp g).subst (copyChart x κ) := by
  rw [Cubical.intHom_apply, ← rename_map,
    Cubical.subst_rename _ (hasSubst_of_constantCoeff_zero (Cubical.constantCoeff_copies hx κ))]
  rfl

/-- The logarithm of the sum of the chart points of a face, composed with `x` in each copy, is
the sum of the Lie variables of the face. -/
theorem blockLog_subst_copyChart (Z x : σ → MvPowerSeries σ ℂ_[p])
    (hx : ∀ i, constantCoeff (x i) = 0) (hZx : ∀ i, (Z i).subst x = X i)
    {κ : Type} [Fintype κ] (S : Finset κ) (i : σ) :
    (blockLog Z S i).subst (copyChart x κ) = ∑ a ∈ S, X (i, a) := by
  have hψ := hasSubst_of_constantCoeff_zero (constantCoeff_copyChart hx κ)
  rw [blockLog, ← coe_substAlgHom hψ, map_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [coe_substAlgHom hψ, Cubical.subst_rename _ hψ]
  change (Z i).subst (fun j ↦ rename (fun τ ↦ (τ, a)) (x j)) = _
  rw [← Cubical.rename_subst _ (hasSubst_of_constantCoeff_zero hx), hZx, rename_X]

private theorem constantCoeff_blockLog (Z : σ → MvPowerSeries σ ℂ_[p])
    (hZ : ∀ i, constantCoeff (Z i) = 0) {κ : Type} (S : Finset κ) (i : σ) :
    constantCoeff (blockLog Z S i) = 0 := by
  simp [blockLog, constantCoeff_rename, hZ]

/-- The frame pulled back to the sum of the chart points of a face, composed with `x` in each
copy, is the frame at the sum of the Lie variables of the face. -/
theorem blockFrame_subst_copyChart (Z x : σ → MvPowerSeries σ ℂ_[p])
    (hZ : ∀ i, constantCoeff (Z i) = 0) (hx : ∀ i, constantCoeff (x i) = 0)
    (hZx : ∀ i, (Z i).subst x = X i) (u : (MvPowerSeries σ ℂ_[p])ˣ)
    {κ : Type} [Fintype κ] (S : Finset κ) :
    (blockFrame Z hZ u S).val.subst (copyChart x κ) =
      u.val.subst (fun i ↦ ∑ a ∈ S, (X (i, a) : MvPowerSeries (σ × κ) ℂ_[p])) := by
  rw [blockFrame_val, subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (constantCoeff_blockLog Z hZ S))
    (hasSubst_of_constantCoeff_zero (constantCoeff_copyChart hx κ))]
  simp only [blockLog_subst_copyChart Z x hx hZx]

/-- **The `cube` field.** If the ternary cube quotient of the frame is an integral unit in the
chart parameters of three copies, the cube quotient of `u` in the Lie variables is integral in
the parameters `x` of the three copies. -/
theorem cube_of_hasIntegralCube (Z x : σ → MvPowerSeries σ ℂ_[p])
    (hZ : ∀ i, constantCoeff (Z i) = 0) (hx : ∀ i, constantCoeff (x i) = 0)
    (hZx : ∀ i, (Z i).subst x = X i) (u : (MvPowerSeries σ ℂ_[p])ˣ)
    (hc : HasIntegralCube Z hZ u) :
    ∃ w ∈ (Cubical.intHom (valRingCp p) (Cubical.constantCoeff_copies hx (Fin 3))).range,
      u.val.subst (Cubical.lin (![1, 1, 1] : Fin 3 → ℂ_[p])) *
          u.val.subst (Cubical.lin (![1, 0, 0] : Fin 3 → ℂ_[p])) *
          u.val.subst (Cubical.lin (![0, 1, 0] : Fin 3 → ℂ_[p])) *
          u.val.subst (Cubical.lin (![0, 0, 1] : Fin 3 → ℂ_[p])) =
        u.val.subst (Cubical.lin (![1, 1, 0] : Fin 3 → ℂ_[p])) *
          u.val.subst (Cubical.lin (![1, 0, 1] : Fin 3 → ℂ_[p])) *
          u.val.subst (Cubical.lin (![0, 1, 1] : Fin 3 → ℂ_[p])) * w := by
  obtain ⟨G, hG⟩ := hc
  have hψ := hasSubst_of_constantCoeff_zero (constantCoeff_copyChart hx (Fin 3))
  refine ⟨_, ⟨rename Prod.swap G.val, intHom_rename_swap hx (Fin 3) G.val⟩, ?_⟩
  have hq := div_eq_iff_eq_mul'.mp (show
    blockFrame Z hZ u univ * blockFrame Z hZ u {0} * blockFrame Z hZ u {1} *
        blockFrame Z hZ u {2} /
      (blockFrame Z hZ u {0, 1} * blockFrame Z hZ u {0, 2} * blockFrame Z hZ u {1, 2}) =
      Units.map (seriesToCp (p := p) (σ := Fin 3 × σ)).toMonoidHom G from hG.symm)
  have hv := congrArg (fun w : (MvPowerSeries (Fin 3 × σ) ℂ_[p])ˣ ↦
    w.val.subst (copyChart x (Fin 3))) hq
  simp only [Units.val_mul, subst_mul hψ, blockFrame_subst_copyChart Z x hZ hx hZx] at hv
  have e111 : Cubical.lin (Φ := σ) (![1, 1, 1] : Fin 3 → ℂ_[p]) =
      fun i ↦ ∑ a ∈ (univ : Finset (Fin 3)), X (i, a) := by
    funext i
    simp [Cubical.lin, Fin.sum_univ_three]
  have e100 : Cubical.lin (Φ := σ) (![1, 0, 0] : Fin 3 → ℂ_[p]) =
      fun i ↦ ∑ a ∈ ({0} : Finset (Fin 3)), X (i, a) := by
    funext i
    simp [Cubical.lin, Fin.sum_univ_three]
  have e010 : Cubical.lin (Φ := σ) (![0, 1, 0] : Fin 3 → ℂ_[p]) =
      fun i ↦ ∑ a ∈ ({1} : Finset (Fin 3)), X (i, a) := by
    funext i
    simp [Cubical.lin, Fin.sum_univ_three]
  have e001 : Cubical.lin (Φ := σ) (![0, 0, 1] : Fin 3 → ℂ_[p]) =
      fun i ↦ ∑ a ∈ ({2} : Finset (Fin 3)), X (i, a) := by
    funext i
    simp [Cubical.lin, Fin.sum_univ_three]
  have e110 : Cubical.lin (Φ := σ) (![1, 1, 0] : Fin 3 → ℂ_[p]) =
      fun i ↦ ∑ a ∈ ({0, 1} : Finset (Fin 3)), X (i, a) := by
    funext i
    simp [Cubical.lin, Fin.sum_univ_three]
  have e101 : Cubical.lin (Φ := σ) (![1, 0, 1] : Fin 3 → ℂ_[p]) =
      fun i ↦ ∑ a ∈ ({0, 2} : Finset (Fin 3)), X (i, a) := by
    funext i
    simp [Cubical.lin, Fin.sum_univ_three]
  have e011 : Cubical.lin (Φ := σ) (![0, 1, 1] : Fin 3 → ℂ_[p]) =
      fun i ↦ ∑ a ∈ ({1, 2} : Finset (Fin 3)), X (i, a) := by
    funext i
    simp [Cubical.lin, Fin.sum_univ_three]
  rw [e111, e100, e010, e001, e110, e101, e011]
  exact hv

/-- **The `group` field.** If an integral addition law in the chart parameters is carried to
addition by the chart logarithm `Z`, the parameters `x` of a sum are integral in the parameters
of the summands. -/
theorem group_of_hasIntegralAddition (Z x : σ → MvPowerSeries σ ℂ_[p])
    (hZ : ∀ i, constantCoeff (Z i) = 0) (hx : ∀ i, constantCoeff (x i) = 0)
    (hZx : ∀ i, (Z i).subst x = X i) (hxZ : ∀ i, (x i).subst Z = X i)
    (hadd : HasIntegralAddition (p := p) Z) (τ : σ) :
    (x τ).subst (fun τ' ↦ (X (τ', (0 : Fin 2)) + X (τ', 1) :
        MvPowerSeries (σ × Fin 2) ℂ_[p])) ∈
      (Cubical.intHom (valRingCp p) (Cubical.constantCoeff_copies hx (Fin 2))).range := by
  obtain ⟨A, hA₀, hA⟩ := hadd
  have hψ0 := constantCoeff_copyChart hx (Fin 2)
  have hψ := hasSubst_of_constantCoeff_zero hψ0
  have hA' : HasSubst fun j ↦ seriesToCp (A j) := (hasSubst_of_constantCoeff_zero hA₀).map _
  have hB0 (j : σ) : constantCoeff ((seriesToCp (A j)).subst (copyChart x (Fin 2))) = 0 := by
    rw [Cubical.constantCoeff_subst_of_zero hψ0, constantCoeff_map, hA₀, map_zero]
  have hB := hasSubst_of_constantCoeff_zero hB0
  have key (i : σ) : (Z i).subst (fun j ↦ (seriesToCp (A j)).subst (copyChart x (Fin 2))) =
      X (i, (0 : Fin 2)) + X (i, 1) := by
    have h := congrArg (subst (copyChart x (Fin 2))) (hA i)
    rw [subst_comp_subst_apply hA' hψ, blockLog_subst_copyChart Z x hx hZx,
      Fin.sum_univ_two] at h
    exact h
  refine ⟨rename Prod.swap (A τ), ?_⟩
  rw [intHom_rename_swap hx (Fin 2)]
  simp only [← key]
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ) hB, hxZ, subst_X hB]

/-- **The `symm` field.** If `u(-z)/u(z)`, written in the chart parameters, has integral
coefficients, then `u(-z) = u(z) s` in the Lie variables with `s` integral in the parameters. -/
theorem symm_of_integral_symmetry (Z x : σ → MvPowerSeries σ ℂ_[p])
    (hZ : ∀ i, constantCoeff (Z i) = 0) (hx : ∀ i, constantCoeff (x i) = 0)
    (hZx : ∀ i, (Z i).subst x = X i) (u : (MvPowerSeries σ ℂ_[p])ˣ)
    (hs : (scalarFrame Z hZ u (-1) / multipleFrame Z hZ u 1).val ∈
      (seriesToCp (p := p) (σ := σ)).range) :
    ∃ s ∈ (Cubical.intHom (valRingCp p) hx).range,
      u.val.subst (fun τ ↦ (-1 : ℂ_[p]) • (X τ : MvPowerSeries σ ℂ_[p])) = u.val * s := by
  obtain ⟨s, hs⟩ := hs
  have hxs := hasSubst_of_constantCoeff_zero hx
  refine ⟨_, ⟨s, Cubical.intHom_apply (valRingCp p) hx s⟩, ?_⟩
  have h1 : (scalarFrame Z hZ u (-1)).val = (multipleFrame Z hZ u 1).val * seriesToCp s := by
    rw [hs, ← Units.val_mul]
    exact congrArg Units.val (div_eq_iff_eq_mul'.mp rfl)
  rw [scalarFrame_val, multipleFrame_val] at h1
  have hneg : HasSubst (fun i ↦ (-1 : ℂ_[p]) • Z i) :=
    hasSubst_of_constantCoeff_zero (fun i ↦ by simp [hZ])
  have hone : HasSubst (fun i ↦ (1 : ℕ) • Z i) :=
    hasSubst_of_constantCoeff_zero (fun i ↦ by simp [hZ])
  have h := congrArg (subst x) h1
  rw [subst_mul hxs, subst_comp_subst_apply hneg hxs, subst_comp_subst_apply hone hxs] at h
  have e1 : (fun i ↦ ((-1 : ℂ_[p]) • Z i).subst x) =
      fun τ ↦ (-1 : ℂ_[p]) • (X τ : MvPowerSeries σ ℂ_[p]) := by
    funext i
    rw [← coe_substAlgHom hxs, map_smul, coe_substAlgHom hxs, hZx]
  have e2 : (fun i ↦ ((1 : ℕ) • Z i).subst x) = (X : σ → MvPowerSeries σ ℂ_[p]) := by
    funext i
    rw [one_smul, hZx]
  rw [e1, e2, subst_self] at h
  exact h

/-- **A cubical frame from an integral chart.** Let `Z` (the Lie coordinates as series in the
chart parameters) and `x` (the chart parameters as series in the Lie variables) be mutually
inverse families without constant terms, and `u` a normalised frame in the Lie variables. If the
addition law is integral in the chart (`HasIntegralAddition Z`), the ternary cube quotient of the
frame is an integral unit in the chart parameters of three copies (`HasIntegralCube Z hZ u`), and
the symmetry quotient `u(-z)/u(z)` has integral coefficients in the chart parameters, then
`(u, x)` is a cubical frame over the valuation ring of `ℂ_[p]`. -/
theorem cubicalFrame_of_chart (Z x : σ → MvPowerSeries σ ℂ_[p])
    (hZ : ∀ i, constantCoeff (Z i) = 0) (hx : ∀ i, constantCoeff (x i) = 0)
    (hZx : ∀ i, (Z i).subst x = X i) (hxZ : ∀ i, (x i).subst Z = X i)
    (u : (MvPowerSeries σ ℂ_[p])ˣ) (h₀ : constantCoeff u.val = 1)
    (hadd : HasIntegralAddition (p := p) Z) (hc : HasIntegralCube Z hZ u)
    (hs : (scalarFrame Z hZ u (-1) / multipleFrame Z hZ u 1).val ∈
      (seriesToCp (p := p) (σ := σ)).range) :
    Cubical.CubicalFrame (valRingCp p) u.val x where
  theta_one := h₀
  x_zero := hx
  inverse := ⟨Z, hZ, hxZ, hZx⟩
  group := group_of_hasIntegralAddition Z x hZ hx hZx hxZ hadd
  cube := cube_of_hasIntegralCube Z x hZ hx hZx u hc
  symm := symm_of_integral_symmetry Z x hZ hx hZx u hs
  closed := valRingCp.isClosed
  neg_one := Cubical.neg_one_mem_natClosure_padicComplex

end Bridge

end ERH.CubicalMultiplication
