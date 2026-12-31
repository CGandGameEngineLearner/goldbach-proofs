-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Points.Statement
import GaussianModel.RankTwo.Points.Legs.Defs
import GaussianModel.RankTwo.Points.Legs.Twist
import GaussianModel.RankTwo.Points.Ruled.Twist

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology Generic

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {a b : F.I → Leg} {s w : Leg}

namespace IsFar
variable (l : F.IsFar a b s w) (Y : Rules W) (B : F.I → G) {c : F.I → Cls}
include l

end IsFar

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {f : SitedFieldEmbedding S.const.lin F.K}

private theorem comp_const (σ : Symmetry S) {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : S.const X) :
    f.comp σ.const (S.const.toLin X) = f (S.const.toLin (σ.emb X)) := by
  rw [← S.const.incl_toLin c, ← σ.incl_const]; simp only [SubField.toLin_incl]; rfl

theorem Embeds.scaled (e : F.Embeds R f) (l : F.IsFar a b s w) : F.EmbedsAt R (f.comp (Symmetry.act S (.ofLegs s w)).const) a b := e.scale l (comp_const _)

theorem Embeds.mirrored (e : F.Embeds R f) (l : F.IsFar a b s w) :
    F.EmbedsAt R ((f.comp (Symmetry.act S (.ofLegs s w)).const).comp (Symmetry.mirror S).const) b a := (e.scaled l).mirror (comp_const _)

namespace IsGood
variable (h : F.IsGood R f)

abbrev scaled (s w) : Quadrics S (f.comp (Symmetry.act S (.ofLegs s w)).const) :=
  ⟨(F.sample R f).twist _, F.w, h.generic.twist _, F.plane, h.law, h.separate.act _, (h.poised.act h.generic s w).balanced, h.ruled.act h.generic rfl⟩

abbrev mirrored (s w) : Quadrics S ((f.comp (Symmetry.act S (.ofLegs s w)).const).comp (Symmetry.mirror S).const) :=
  ⟨((F.sample R f).twist _).twist _, F.w, (h.generic.twist _).twist _, F.plane, h.law, (h.separate.act _).mirror,
    ((h.poised.act h.generic s w).mirror (h.generic.twist _)).balanced, (h.ruled.act h.generic rfl).mirror (h.generic.twist _)⟩

variable (l : F.IsFar a b s w) {z : F.Pt} {B : F.I → G} {c : F.I → Cls} (k : F.value Y.toRules z = F.member Y.toRules fun i => .on (c i) (B i) (F.p i).leg 1 0)
include l k

end IsGood
end RankTwoForms.Points.Far
