import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/- Exact original qdeg e968766c, codim/qprod 8c3d470b and cross 6fea4c84, pinned openai/math Apache-2.0. -/
noncomputable section
namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}
def Ob.codim [C.Length] (X : C.Ob) (U : C.Cut) : ℝ := X.rk - Conjectures.Bsd.SeedC03.HeckeWeil.AR.len U
def Charge.codim (q : C.Charge) (X : C.Ob) (U : C.Cut) : ℝ := q.obj X - q U
def Ob.qprod [C.Tensor] [C.Rectangle] (X : C.Ob) (U : C.Cut) (Y : C.Ob) (V : C.Cut) : C.Cut := U * Y.full ⊔ X.full * V
def Ob.cross [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut := U * Y.full ⊔ X.full * V
end Conjectures.Bsd.SeedC03.Sheet
namespace Conjectures.Bsd.SeedC03.Coh
def qdeg (W : Coh) (A : W.C.Ob) (U : W.G.Cut) : ℝ := W.d A - W.deg A U
end Conjectures.Bsd.SeedC03.Coh
