import BlockMap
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


variable (D : BasedDual G B r)

def inducedTest (C : Coefficient B.G B.J n) : Coefficient B.G B.J n := by
  let := localSlots_finite B p n
  let H := localSlots B p n
  let ρ := C.ρ.comp H.subtype
  refine extendCoefficient H ρ (localSlots_regular B p n D.red.1) ?_ C.v C.l
    (localSlots_diag B p n) (fun a ha => C.fixed a ha)
  intro w l
  obtain ⟨q,hq⟩ := C.regular w l
  exact ⟨q,fun a => hq a.val⟩

theorem induced_read (C : Coefficient B.G B.J n) (a : localSlots B p n) :
    let E := inducedTest B p n D C
    E.l (E.ρ a.val E.v) = C.l (C.ρ a.val C.v) :=
  read_restricted _ (C.ρ.comp (localSlots B p n).subtype) C.v C.l a

theorem induced_arrow (C E : Coefficient B.G B.J n) (h : Arrow C E) :
    Arrow (inducedTest B p n D C) (inducedTest B p n D E) := by
  obtain ⟨T,he,hv,hl⟩ := h
  let H := localSlots B p n
  refine ⟨blockMap H T,block_intertwines H (C.ρ.comp H.subtype) (E.ρ.comp H.subtype)
    T (fun a => he a.val),?_,?_⟩
  · exact (block_base H T C.v).trans (congrArg (baseIn H) hv)
  · exact congrArg (fun l : Module.Dual ℂ C.V => l.comp (baseOut H)) hl
