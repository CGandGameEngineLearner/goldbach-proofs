import LocalIndependence
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


open Reynolds Field GRPoint
variable {v : Ramanujan.Place F} (p : PlaceLift v) (n : ℕ)


attribute [local instance] Coefficient.add Coefficient.linear Coefficient.finite
variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (L : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)
  (rels : OperatorRelations (wordOperator L) B.sub ι)
  (support : SectorSupport B L)
variable {s r : ℕ} {G : QuasiSplitModel F s}

include rels support in
theorem unique_local_operator (D : BasedDual G B r) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : localSlots B p n →* Module.End ℂ V)
    (hr : LocalRegular (localSlots B p n) ρ) (w : V) (l : Module.Dual ℂ V)
    (hf : ∀ a : B.G, ∀ ha : a.val ∈ B.J, let b : localSlots B p n := ⟨_,localSlots_diag B p n a ha⟩
      ρ b w = w ∧ ∀ y, l (ρ b y) = l y) (g : Fin n → p.weil) :
    ∃! T : Module.End ℂ U, ∃ C : Coefficient B.G B.J n,
      (∀ a : localSlots B p n, C.l (C.ρ a.val C.v) = l (ρ a w)) ∧
      threeSteps (L n) (p.toGlobal ∘ g) C = T := by
  obtain ⟨C,_,_,_,_,_,_,_,hC⟩ := outer_summand B p n D ρ hr w l hf
  refine ⟨_,⟨C,hC,rfl⟩,?_⟩
  rintro _ ⟨E,hE,rfl⟩
  exact local_independence B D.red.1 L rels support p g E C fun a => (hE a).trans (hC a).symm
