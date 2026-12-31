
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.FourierWhittaker
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases

/-! Realization in GL₂ over a commutative adelic algebra. Rational matrices
are the image of GL₂(F), and Q is presented by an open projection with kernel F. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open Matrix MeasureTheory Function

abbrev GL₂ (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R

variable {F R Q : Type*} [Field F] [CommRing R]

def upper (x : R) : GL₂ R where
  val := !![1, x; 0, 1]
  inv := !![1, -x; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

def torus (a : Rˣ) : GL₂ R where
  val := !![a.val, 0; 0, 1]
  inv := !![(a⁻¹).val, 0; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

theorem upper_add (x y : R) : upper (x + y) = upper x * upper y := by
  apply Units.ext
  simp [upper, add_comm]

theorem upper_torus (a : Rˣ) (x : R) :
    upper (a.val * x) * torus a = torus a * upper x := by
  apply Units.ext
  simp [upper, torus]

def rational (ι : F →+* R) : Subgroup (GL₂ R) :=
  (GeneralLinearGroup.map (n := Fin 2) ι).range

theorem upper_rational (ι : F →+* R) (x : F) : upper (ι x) ∈ rational ι := by
  refine ⟨upper x, Units.ext ?_⟩
  change (upper x).val.map ι = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem torus_rational (ι : F →+* R) (a : Fˣ) :
    torus (Units.map ι.toMonoidHom a) ∈ rational ι := by
  refine ⟨torus a, Units.ext ?_⟩
  change (torus a).val.map ι = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus]

variable [TopologicalSpace R]
  [AddCommGroup Q] [TopologicalSpace Q] [MeasurableSpace Q]

theorem continuous_upper [IsTopologicalRing R] : Continuous (upper : R → GL₂ R) := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_matrix <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simp [upper] <;> fun_prop

structure Adelic (ι : F →+* R) (μ : Measure Q) where
  proj : R →+ Q
  onto : Surjective proj
  isOpen : IsOpenMap proj
  kernel : ∀ x, proj x = 0 ↔ ∃ c, ι c = x
  scale : Fˣ → Q ≃ᵐ Q
  preserves : ∀ a, MeasurePreserving (scale a) μ μ
  mul : ∀ a x, proj (ι a.val * x) = scale a (proj x)
  dual : Dual F Q
  trivial : dual.char 0 = 0
  pairing : ∀ a x, dual.char 1 (scale a x) = dual.char a.val x

namespace Adelic
variable {ι : F →+* R} {μ : Measure Q} (A : Adelic ι μ)

def lift := surjInv A.onto

theorem proj_lift (x : Q) : A.proj (A.lift x) = x := surjInv_eq A.onto x

theorem differ {x y : R} (e : A.proj x = A.proj y) :
    ∃ γ ∈ rational ι, upper x = γ * upper y := by
  obtain ⟨c, hc⟩ := (A.kernel (x - y)).mp (by rw [map_sub, e, sub_self])
  exact ⟨_, upper_rational ι c, by rw [← upper_add, hc, sub_add_cancel]⟩

def frame : Frame F Q (GL₂ R) μ where
  rat := rational ι
  n x := upper (A.lift x)
  t a := torus (Units.map ι.toMonoidHom a)
  n_zero := by
    obtain ⟨c, hc⟩ := (A.kernel _).mp (A.proj_lift 0)
    rw [← hc]
    exact upper_rational ι c
  n_add x y := by
    rw [← upper_add]
    exact A.differ (by rw [map_add, proj_lift, proj_lift, proj_lift])
  t_rat := torus_rational ι
  scale := A.scale
  preserves := A.preserves
  conjugate a x := by
    obtain ⟨γ, hγ, h⟩ := A.differ (x := A.lift (A.scale a x)) (y := ι a.val * A.lift x)
      (by rw [proj_lift, A.mul, proj_lift])
    refine ⟨γ, hγ, ?_⟩
    rw [h, mul_assoc, ← upper_torus]
    rfl
  dual := A.dual
  trivial := A.trivial
  pairing := A.pairing

theorem profile_proj {φ : GL₂ R → ℂ}
    (h : ∀ γ ∈ rational ι, ∀ g, φ (γ * g) = φ g) (g : GL₂ R) (x : R) :
    profile A.frame φ g (A.proj x) = φ (upper x * g) := by
  obtain ⟨γ, hγ, e⟩ := A.differ (A.proj_lift (A.proj x))
  change φ (upper _ * g) = _
  rw [e, mul_assoc, h γ hγ]

variable [IsTopologicalRing R]

theorem cusp {φ : GL₂ R → ℂ} (h : ∀ γ ∈ rational ι, ∀ g, φ (γ * g) = φ g)
    (hc : IsLocallyConstant φ) (hz : ∀ g, constantTerm A.frame φ g = 0) :
    Cusp A.frame φ := by
  refine ⟨h, fun g s => ?_, hz⟩
  have ho := A.isOpen _ ((hc.comp_continuous (continuous_upper.mul
    (continuous_const (y := g)))) s)
  have e : (fun x => upper x * g) ⁻¹' (φ ⁻¹' s) =
      A.proj ⁻¹' (profile A.frame φ g ⁻¹' s) := by
    ext x
    simp [profile_proj A h]
  change IsOpen (A.proj '' ((fun x => upper x * g) ⁻¹' (φ ⁻¹' s))) at ho
  rw [e, Set.image_preimage_eq _ A.onto] at ho
  exact ho

theorem global_expansion [IsTopologicalAddGroup Q] [CompactSpace Q] [BorelSpace Q]
    [MeasurableAdd Q] [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {φ : GL₂ R → ℂ} (h : ∀ γ ∈ rational ι, ∀ g, φ (γ * g) = φ g)
    (hc : IsLocallyConstant φ) (hz : ∀ g, constantTerm A.frame φ g = 0) (g : GL₂ R) :
    φ g = ∑' a : Fˣ, whittaker A.frame φ (torus (Units.map ι.toMonoidHom a) * g) :=
  (A.cusp h hc hz).fourier_whittaker g

end Adelic
end LanglandsAutomorphic.GL2Global
