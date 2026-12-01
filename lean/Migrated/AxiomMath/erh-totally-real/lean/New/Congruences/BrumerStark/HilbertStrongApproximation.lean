import Lib.Adelic.Adeles.StrongApproximation
import Lib.General.Groups.CongruenceSubgroups
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Rational determinant-one changes of finite adelic Hilbert frames

The pivot is chosen place by place. It generates the two entries of the first
column over the integral adeles. Unimodularity makes it a finite idele, so
elementary row operations reduce a determinant-one frame to the identity.
-/

noncomputable section

open New NumberField Matrix Set Filter
open scoped Classical Topology

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]
local notation "GL₂" => GL (Fin 2)

/-- Over the finite adeles a unimodular column admits a unit pivot after adding
an integral multiple of the bottom row to the top row. -/
theorem hilbert_exists_idele_pivot {a b c d : 𝔸f F} (h : a * d - b * c = 1) :
    ∃ s ∈ Ô F, IsUnit (a + s * c) := by
  let S := {w : FinPlace F | Valued.v (a w) < Valued.v (c w)}
  let s := idem S
  have he (w : FinPlace F) : Valued.v ((a + s * c) w) = max (Valued.v (a w)) (Valued.v (c w)) := by
    by_cases hw : w ∈ S
    · have hlt : Valued.v (a w) < Valued.v (c w) := hw
      simp [s, hw, max_eq_right hlt.le, Valued.v.map_add_eq_of_lt_right hlt]
    · have hle : Valued.v (c w) ≤ Valued.v (a w) := le_of_not_gt hw
      simp [s, hw, max_eq_left hle]
  obtain ⟨x, -, hx⟩ := (exists_eq_mul_iff_v_le (x := a) (c := a + s*c)).2
    (fun w ↦ (he w).symm ▸ le_max_left _ _)
  obtain ⟨y, -, hy⟩ := (exists_eq_mul_iff_v_le (x := c) (c := a + s*c)).2
    (fun w ↦ (he w).symm ▸ le_max_right _ _)
  refine ⟨s, idem_mem_Ô S, isUnit_iff_dvd_one.mpr ⟨x*d-b*y, ?_⟩⟩
  linear_combination -h + d * hx - b * hy

private abbrev upper {R : Type} [CommRing R] (x : R) : GL₂ R := GeneralLinearGroup.upperRightHom x

private abbrev lower {R : Type} [CommRing R] (x : R) : GL₂ R := transposeGL (upper x)

private theorem lower_val {R : Type} [CommRing R] (x : R) :
    (lower x).val = !![1,0;x,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem elementary_closed {i j : Fin 2} (hij : i ≠ j) (x : 𝔸f F) :
    transvectionGL hij x ∈ ((GeneralLinearGroup.det : GL₂ F →* Fˣ).ker.map
      (GeneralLinearGroup.map (algebraMap F (𝔸f F)))).topologicalClosure := by
  let S := (GeneralLinearGroup.det : GL₂ F →* Fˣ).ker.map (GeneralLinearGroup.map (algebraMap F (𝔸f F)))
  have hm : Continuous (fun y : 𝔸f F ↦ transvection i j y) := by
    apply continuous_matrix
    intro k l
    simp only [transvection, Matrix.add_apply, Matrix.single_apply]
    split <;> fun_prop
  have hc : Continuous (transvectionGL hij : 𝔸f F → GL₂ (𝔸f F)) :=
    Units.continuous_iff.mpr ⟨hm, hm.comp continuous_neg⟩
  refine (denseRange_algebraMap_finAdele (E := F)).induction_on
    (p := fun y ↦ transvectionGL hij y ∈ S.topologicalClosure) x (S.isClosed_topologicalClosure.preimage hc) ?_
  intro y
  apply S.le_topologicalClosure
  refine ⟨transvectionGL hij y, Units.ext (det_transvection_of_ne i j hij y), ?_⟩
  apply Units.ext
  ext1 k l
  change algebraMap F (𝔸f F) (transvection i j y k l) = transvection i j _ k l
  simp only [transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, map_add, apply_ite, map_zero, map_one]
  split_ifs <;> rfl

private theorem upper_mem {R : Type} [CommRing R] (x : R) :
    upper x = transvectionGL (show (0 : Fin 2) ≠ 1 by decide) x := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, transvectionGL, transvection]

private theorem lower_mem {R : Type} [CommRing R] (x : R) :
    lower x = transvectionGL (show (1 : Fin 2) ≠ 0 by decide) x := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, upper, transposeGL, transvectionGL, transvection]

/-- A closed subgroup containing all elementary matrices contains a diagonal
matrix with determinant one, including at an arbitrary unit of the base ring. -/
private theorem diagonal_mem {R : Type} [CommRing R] (S : Subgroup (GL₂ R))
    (hU : ∀ x, upper x ∈ S) (hL : ∀ x, lower x ∈ S) (u : Rˣ) :
    diagGL (![u,u⁻¹] : Fin 2 → Rˣ) ∈ S := by
  let w (t : Rˣ) := upper t.val * lower (-t⁻¹.val) * upper t.val
  have hw (t : Rˣ) : (w t).val = !![0,t.val;-t⁻¹.val,0] := by
    change (upper t.val).val * (lower (-t⁻¹.val)).val * (upper t.val).val = _
    rw [lower_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two]
  have he : diagGL (![u,u⁻¹] : Fin 2 → Rˣ) = w u * w (-1) := by
    apply Units.ext
    rw [Units.val_mul, hw, hw]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [he]
  exact S.mul_mem (S.mul_mem (S.mul_mem (hU _) (hL _)) (hU _))
    (S.mul_mem (S.mul_mem (hU _) (hL _)) (hU _))

private theorem mem_of_unit_corner {R : Type} [CommRing R] {S : Subgroup (GL₂ R)}
    (hU : ∀ x, upper x ∈ S) (hL : ∀ x, lower x ∈ S) (t : GL₂ R)
    (hd : t.val.det = 1) (hu : IsUnit (t.val 0 0)) : t ∈ S := by
  obtain ⟨u, hu⟩ := hu
  let b := t.val 0 1
  let c := t.val 1 0
  let d := t.val 1 1
  have he : u.val * d = 1 + b * c := by
    rw [hu]
    exact eq_add_of_sub_eq (by simpa only [det_fin_two] using hd)
  have hd' : d = c * u⁻¹.val * b + u⁻¹.val := by
    calc d = u⁻¹.val * (u.val * d) := (u.inv_mul_cancel_left d).symm
         _ = _ := by rw [he]; ring
  have heq : t = lower (c * u⁻¹.val) * diagGL ![u,u⁻¹] * upper (u⁻¹.val * b) := by
    apply Units.ext
    simp only [Units.val_mul, lower_val, coe_diagGL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper, Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal, ← hu, hd', b, c, d, mul_assoc]
  exact heq ▸ S.mul_mem (S.mul_mem (hL _) (diagonal_mem S hU hL u)) (hU _)

/-- Strong approximation for SL₂ at the finite adeles, inside the finite adelic GL₂. -/
theorem hilbert_rational_sl_dense (g : GL₂ (𝔸f F)) (hg : g.det = 1) :
    g ∈ ((GeneralLinearGroup.det : GL₂ F →* Fˣ).ker.map
      (GeneralLinearGroup.map (algebraMap F (𝔸f F)))).topologicalClosure := by
  let S := ((GeneralLinearGroup.det : GL₂ F →* Fˣ).ker.map
    (GeneralLinearGroup.map (algebraMap F (𝔸f F)))).topologicalClosure
  have hU (x : 𝔸f F) : upper x ∈ S := upper_mem x ▸ elementary_closed _ x
  have hL (x : 𝔸f F) : lower x ∈ S := lower_mem x ▸ elementary_closed _ x
  have hd : g.val.det = 1 := congrArg Units.val hg
  obtain ⟨s, -, hs⟩ := hilbert_exists_idele_pivot (show g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 by simpa only [det_fin_two] using hd)
  have hdet : (upper s * g).val.det = 1 := by
    rw [Units.val_mul, det_mul, hd, mul_one]; simp [upper, det_fin_two]
  have hp : IsUnit ((upper s * g).val 0 0) := by
    simpa [upper, Matrix.mul_apply, Fin.sum_univ_two] using hs
  exact (S.mul_mem_cancel_left (hU s)).mp (mem_of_unit_corner hU hL _ hdet hp)

/-- Two finite frames with the same determinant lie in the same rational
SL₂ orbit modulo any open level subgroup. -/
theorem hilbert_rational_level_decomposition (g d : GL₂ (𝔸f F)) (hd : g.det = d.det)
    (U : Subgroup (GL₂ (𝔸f F))) (hU : U.IsOpen) :
    ∃ γ : GL₂ F, γ.det = 1 ∧ ∃ t ∈ U, g = GeneralLinearGroup.map (algebraMap F (𝔸f F)) γ * d * t := by
  let f := GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))
  have hw := hilbert_rational_sl_dense (g*d⁻¹) (by simp [hd])
  let V := {x : GL₂ (𝔸f F) | (x*d)⁻¹ * g ∈ U}
  have hv : IsOpen V := hU.preimage (show Continuous (fun x : GL₂ (𝔸f F) ↦ (x*d)⁻¹*g) by fun_prop)
  obtain ⟨_, ht, γ, hγ, rfl⟩ := mem_closure_iff.mp hw V hv (by simp [V])
  exact ⟨γ, hγ, (f γ * d)⁻¹ * g, ht, (mul_inv_cancel_left (f γ * d) g).symm⟩

end ERH.DKRibet
