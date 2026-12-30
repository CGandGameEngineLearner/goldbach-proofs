import LocalSlots
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


open Reynolds
variable {v : Ramanujan.Place F} (p : PlaceLift v) (n : ℕ)


attribute [local instance] Coefficient.add Coefficient.linear Coefficient.finite
variable {s r : ℕ} {G : QuasiSplitModel F s}

theorem outer_summand (D : BasedDual G B r) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : localSlots B p n →* Module.End ℂ V)
    (hr : LocalRegular (localSlots B p n) ρ) (w : V) (l : Module.Dual ℂ V)
    (hf : ∀ a : B.G, ∀ ha : a.val ∈ B.J, let b : localSlots B p n := ⟨_,localSlots_diag B p n a ha⟩
      ρ b w = w ∧ ∀ y, l (ρ b y) = l y) :
    ∃ C : Coefficient B.G B.J n, ∃ j : V →ₗ[ℂ] C.V, ∃ q : C.V →ₗ[ℂ] V,
      (∀ y, q (j y) = y) ∧ j w = C.v ∧ l.comp q = C.l ∧
      (∀ a : localSlots B p n, ∀ y, C.ρ a.val (j y) = j (ρ a y)) ∧
      (∀ a : localSlots B p n, ∀ y, q (C.ρ a.val y) = ρ a (q y)) ∧
      ∀ a : localSlots B p n, C.l (C.ρ a.val C.v) = l (ρ a w) := by
  let := localSlots_finite B p n
  let H := localSlots B p n
  let C := extendCoefficient H ρ (localSlots_regular B p n D.red.1) hr w l
    (localSlots_diag B p n) hf
  exact ⟨C,baseIn H,baseOut H,base_retract H,rfl,rfl,include_outer H ρ,
    project_outer H ρ,read_restricted H ρ w l⟩
