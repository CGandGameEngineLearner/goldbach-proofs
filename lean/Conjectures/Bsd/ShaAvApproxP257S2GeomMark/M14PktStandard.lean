import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M13PktInterp

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Minimal infinitesimal parallelogram factor & addPoly_eval for Taylor.Pair.

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

namespace PktStd

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1

variable {X : SAV.AV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]

lemma laws_valid (X : SAV.AV) [X.Standard] : (SAV.AV.laws X).Valid X :=
  Classical.epsilon_spec (inferInstance : X.Standard).exists_laws

lemma addPoly_homogeneous [X.Standard] (i j : X.ι) : (X.addPoly i j).IsHomogeneous 2 :=
  (laws_valid X).addPoly_homogeneous i j

lemma para_ne_zero [X.Standard] (x y : X.pts) : X.para x y ≠ 0 :=
  (laws_valid X).para_ne_zero x y

lemma reg_sub (X : SAV.AV) :
    letI := X.add
    SAV.PV.Reg (X.toPV.prod X.toPV) X.toPV (fun z => z.1 - z.2) := by
  letI := X.add
  have hneg : SAV.PV.Reg (X.toPV.prod X.toPV) X.toPV (fun z => -z.2) :=
    SAV.PV.Reg.comp X.reg_neg (SAV.PV.reg_snd X.toPV X.toPV)
  have hsub := SAV.PV.Reg.comp X.reg_add (SAV.PV.Reg.pair (SAV.PV.reg_fst X.toPV X.toPV) hneg)
  have heq : (fun z : X.pts × X.pts => z.1 + -z.2) = fun z => z.1 - z.2 :=
    funext fun z => (sub_eq_add_neg z.1 z.2).symm
  exact heq ▸ hsub

lemma sub_eq (p q : Inf X.toPV R) :
    p - q = Inf.push (SAV.PV.Inf.pair p q) (reg_sub X) := by
  letI := X.add
  have hneg : SAV.PV.Reg (X.toPV.prod X.toPV) X.toPV (fun z => -z.2) :=
    SAV.PV.Reg.comp X.reg_neg (SAV.PV.reg_snd X.toPV X.toPV)
  have h := SAV.PV.Inf.push_add (SAV.PV.Inf.pair p q) (SAV.PV.reg_fst X.toPV X.toPV) hneg
  have h1 : Inf.push (SAV.PV.Inf.pair p q) (SAV.PV.reg_fst X.toPV X.toPV) = p :=
    SAV.PV.Inf.pair_fst p q
  have h2 : Inf.push (SAV.PV.Inf.pair p q) hneg = -q := by
    rw [SAV.PV.Inf.push_neg (SAV.PV.Inf.pair p q) (SAV.PV.reg_snd X.toPV X.toPV)]
    exact congrArg Neg.neg (SAV.PV.Inf.pair_snd p q)
  rw [h1, h2] at h
  rw [sub_eq_add_neg, ← h]
  exact SAV.PV.Inf.push_congr (SAV.PV.Inf.pair p q) (funext fun z => (sub_eq_add_neg z.1 z.2).symm)

def para (p q : Inf X.toPV R) : R :=
  letI := X.add
  SAV.PV.Inf.factor (SAV.PV.Inf.pair p q) (X.toPV.prod X.toPV)
    (fun z => (z.1 + z.2, z.1 - z.2)) 2 (fun z => X.para z.1 z.2)

lemma res_para (p q : Inf X.toPV R) :
    letI := X.add
    Aug.res (para p q) = X.para p.base q.base := by
  letI := X.add
  dsimp only [para, SAV.PV.Inf.factor]
  rw [SAV.PV.Inf.res_form]
  have hlead : (X.toPV.prod X.toPV).coord (p.base + q.base, p.base - q.base) ((X.toPV.prod X.toPV).lead (p.base + q.base, p.base - q.base)) = 1 := SAV.PV.coord_lead (X.toPV.prod X.toPV) (p.base + q.base, p.base - q.base)
  exact (congrArg (X.para p.base q.base * ·) hlead).trans (mul_one _)

lemma addPoly_eval [X.Standard] (p q : Inf X.toPV R) (i j : X.ι) :
    MvPolynomial.aeval (SAV.PV.Inf.pair p q).coord (X.addPoly i j) =
      para p q * ((p + q).coord i * (p - q).coord j) := by
  letI := X.add
  have hreg : SAV.PV.Reg (X.toPV.prod X.toPV) (X.toPV.prod X.toPV) (fun z => (z.1 + z.2, z.1 - z.2)) :=
    SAV.PV.Reg.pair X.reg_add (reg_sub X)
  have hev (a b : X.ι) :
      (X.toPV.prod X.toPV).ev (X.addPoly a b) =
        (fun z : X.pts × X.pts => X.para z.1 z.2 *
          (X.coord (z.1 + z.2) a * X.coord (z.1 - z.2) b)) := by
    funext z
    change MvPolynomial.eval ((X.toPV.prod X.toPV).coord z) (X.addPoly a b) = _
    exact ((laws_valid X).addPoly_eval z.1 z.2 a b).trans (mul_assoc _ _ _)
  have hpres : SAV.PV.Presents (X.toPV.prod X.toPV) (X.toPV.prod X.toPV)
      (fun z => (z.1 + z.2, z.1 - z.2)) 2 (fun z => X.para z.1 z.2) := by
    intro ij
    obtain ⟨⟨a, b⟩, rfl⟩ := (toLex (α := X.ι × X.ι)).surjective ij
    change (fun z : X.pts × X.pts => X.para z.1 z.2 *
      (X.coord (z.1 + z.2) a * X.coord (z.1 - z.2) b)) ∈ (X.toPV.prod X.toPV).forms 2
    rw [← hev a b]
    exact (SAV.PV.mem_forms (X.toPV.prod X.toPV)).mpr ⟨X.addPoly a b, addPoly_homogeneous a b, rfl⟩
  have hpush : Inf.push (SAV.PV.Inf.pair p q) hreg = SAV.PV.Inf.pair (p + q) (p - q) := by
    rw [SAV.PV.Inf.push_pair (SAV.PV.Inf.pair p q) X.reg_add (reg_sub X), ← sub_eq p q]
    rfl
  have hfp := SAV.PV.Inf.form_presents (SAV.PV.Inf.pair p q) hreg hpres (toLex (i, j))
  have hL : Inf.form (SAV.PV.Inf.pair p q) 2
      ((fun z : X.pts × X.pts => X.para z.1 z.2) *
        ((X.toPV.prod X.toPV).var (toLex (i, j)) ∘ fun z => (z.1 + z.2, z.1 - z.2))) =
      MvPolynomial.aeval (SAV.PV.Inf.pair p q).coord (X.addPoly i j) := by
    have heq_f : ((fun z : X.pts × X.pts => X.para z.1 z.2) *
        ((X.toPV.prod X.toPV).var (toLex (i, j)) ∘ fun z => (z.1 + z.2, z.1 - z.2))) =
        (X.toPV.prod X.toPV).ev (X.addPoly i j) := (hev i j).symm
    rw [heq_f]
    exact SAV.PV.Inf.form_ev (SAV.PV.Inf.pair p q) (addPoly_homogeneous i j)
  exact (hL.symm.trans hfp).trans (by rw [hpush]; rfl)

end PktStd
end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
