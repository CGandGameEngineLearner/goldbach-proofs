import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M07CI

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

-- ==== SOURCE: OAI.NumberTheory.ShaAV.Inf.Group ====
section
section
noncomputable section
namespace SAV.PV.Inf
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf

variable {X : AV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

private lemma lift_map_eq {Y : PV} (x : Y) (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift Y x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) f =
      Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift Y x :=
  (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr ⟨rfl, funext fun i => by
    change f (algebraMap ℂ R (Y.coord x i)) = algebraMap ℂ S (Y.coord x i)
    exact f.commutes _⟩

instance : Zero (Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) :=
  ⟨Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV 0⟩

instance : Neg (Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) :=
  ⟨fun p => Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p X.reg_neg⟩

instance : Add (Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) :=
  ⟨fun p q => Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push (SAV.PV.Inf.pair p q) X.reg_add⟩

private def Models {Z : PV} (t : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Z R)
    (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (f : Z → X.pts) : Prop :=
  ∃ h : Z.Reg X.toPV f, p = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push t h

namespace Models

variable {Z : PV} {t : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Z R}
  {p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R} {f g : Z → X.pts}

private lemma eq (h : Models t p f) (k : Models t q g) (e : ∀ z, f z = g z) : p = q := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := k
  exact SAV.PV.Inf.push_congr t (funext e)

private lemma add (h : Models t p f) (k : Models t q g) :
    Models t (p + q) (fun z => f z + g z) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := k
  refine ⟨SAV.PV.Reg.comp X.reg_add (SAV.PV.Reg.pair hf hg), ?_⟩
  change Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push
    (SAV.PV.Inf.pair (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push t hf) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push t hg)) X.reg_add = _
  rw [← SAV.PV.Inf.push_pair t hf hg]
  exact SAV.PV.Inf.push_push t _ _

private lemma neg (h : Models t p f) : Models t (-p) (fun z => -f z) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨SAV.PV.Reg.comp X.reg_neg hf, SAV.PV.Inf.push_push t _ _⟩

private lemma zero : Models t (0 : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (fun _ => 0) :=
  ⟨SAV.PV.Reg.const Z X.toPV 0, (SAV.PV.Inf.push_const t 0).symm⟩

private lemma self (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : Models p p id :=
  ⟨SAV.PV.Reg.id X.toPV, (SAV.PV.Inf.push_id p).symm⟩

private lemma fst {Y : PV} (h : Models t p f) (s : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) :
    Models (SAV.PV.Inf.pair t s) p (fun z => f z.1) := by
  obtain ⟨hf, rfl⟩ := h
  refine ⟨SAV.PV.Reg.comp hf (SAV.PV.reg_fst Z Y), ?_⟩
  exact (congrArg (fun u => Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push u hf) (SAV.PV.Inf.pair_fst t s).symm).trans
    (SAV.PV.Inf.push_push (SAV.PV.Inf.pair t s) (SAV.PV.reg_fst Z Y) hf)

private lemma snd {Y : PV} (h : Models t p f) (s : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) :
    Models (SAV.PV.Inf.pair s t) p (fun z => f z.2) := by
  obtain ⟨hf, rfl⟩ := h
  refine ⟨SAV.PV.Reg.comp hf (SAV.PV.reg_snd Y Z), ?_⟩
  exact (congrArg (fun u => Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push u hf) (SAV.PV.Inf.pair_snd s t).symm).trans
    (SAV.PV.Inf.push_push (SAV.PV.Inf.pair s t) (SAV.PV.reg_snd Y Z) hf)

lemma assoc (p q r : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : (p + q) + r = p + (q + r) := by
  have a := ((self p).fst q).fst r
  have b := ((self q).snd p).fst r
  have c := (self r).snd (SAV.PV.Inf.pair p q)
  exact ((a.add b).add c).eq (a.add (b.add c)) fun _ => add_assoc _ _ _

lemma comm (p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : p + q = q + p := by
  have a := (self p).fst q
  have b := (self q).snd p
  exact (a.add b).eq (b.add a) fun _ => add_comm _ _

lemma right_unit (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : p + 0 = p :=
  ((Models.self p).add Models.zero).eq (Models.self p) fun _ => add_zero _

lemma cancel (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : -p + p = 0 :=
  ((Models.self p).neg.add (Models.self p)).eq Models.zero fun _ => neg_add_cancel _

end Models

instance : AddCommGroup (Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) :=
  { add_assoc := Models.assoc, add_comm := Models.comm, add_zero := Models.right_unit,
    zero_add := fun p => (Models.comm _ _).trans (Models.right_unit p),
    neg_add_cancel := Models.cancel, nsmul := nsmulRec, zsmul := zsmulRec }

lemma add_eq (p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) :
    p + q = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push (SAV.PV.Inf.pair p q) X.reg_add := rfl

lemma neg_eq (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) :
    -p = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p X.reg_neg := rfl

lemma base_zero : (0 : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R).base = 0 := rfl
lemma base_add (p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : (p + q).base = p.base + q.base := rfl

lemma lift_zero : (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV 0 : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) = 0 := rfl

lemma lift_add (x y : X.pts) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV (x + y) : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) =
      Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV x + Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV y := by
  exact (SAV.PV.Inf.lift_push (x, y) X.reg_add).symm.trans (congrArg (fun u => Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push u X.reg_add) (SAV.PV.Inf.pair_lift (R := R) x y).symm)

lemma zero_map (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map (0 : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) f = 0 :=
  lift_map_eq 0 f

lemma add_map (p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map (p + q) f =
      Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p f + Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map q f := by
  exact (SAV.PV.Inf.map_push (SAV.PV.Inf.pair p q) X.reg_add f).symm.trans (congrArg (fun u => Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push u X.reg_add) (SAV.PV.Inf.pair_map p q f))

def infBase (X : AV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R →+ X.pts :=
  ⟨⟨base, base_zero⟩, base_add⟩

def infLift (X : AV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] :
    X.pts →+ Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R :=
  ⟨⟨Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV, lift_zero⟩, lift_add⟩

def infMap (X : AV) (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R →+ Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV S :=
  ⟨⟨fun p => Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p f, zero_map f⟩, fun p q => add_map p q f⟩

lemma infBase_apply (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : infBase X R p = p.base := rfl
lemma infLift_apply (x : X.pts) : infLift X R x = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV x := rfl
lemma infMap_apply (f : R →ₐ[ℂ] S) (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) :
    infMap X f p = Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p f := rfl

lemma base_neg (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : (-p).base = -p.base := map_neg (infBase X R) p
lemma lift_neg (p : X.pts) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV (-p) : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) =
      -Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV p := map_neg (infLift X R) p
lemma neg_map (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map (-p) f = -Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p f := map_neg (infMap X f) p
lemma base_sub (p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : (p - q).base = p.base - q.base := map_sub (infBase X R) p q
lemma lift_sub (p q : X.pts) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV (p - q) : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) =
      Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV p - Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV q := map_sub (infLift X R) p q
lemma sub_map (p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map (p - q) f =
      Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p f - Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map q f := map_sub (infMap X f) p q
lemma base_nsmul (n : ℕ) (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : (n • p).base = n • p.base := map_nsmul (infBase X R) n p
lemma lift_nsmul (n : ℕ) (p : X.pts) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV (n • p) : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) =
      n • Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV p := map_nsmul (infLift X R) n p
lemma nsmul_map (n : ℕ) (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map (n • p) f = n • Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p f := map_nsmul (infMap X f) n p
lemma base_zsmul (n : ℤ) (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) : (n • p).base = n • p.base := map_zsmul (infBase X R) n p
lemma lift_zsmul (n : ℤ) (p : X.pts) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV (n • p) : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) =
      n • Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV p := map_zsmul (infLift X R) n p
lemma zsmul_map (n : ℤ) (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map (n • p) f = n • Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map p f := map_zsmul (infMap X f) n p

variable {Z : PV}

lemma push_add (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Z R) {f g : Z → X.pts}
    (hf : Z.Reg X.toPV f) (hg : Z.Reg X.toPV g) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p (SAV.PV.Reg.comp X.reg_add (SAV.PV.Reg.pair hf hg)) =
      Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p hf + Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p hg := by
  exact (SAV.PV.Inf.push_push p (SAV.PV.Reg.pair hf hg) X.reg_add).symm.trans (congrArg (fun u => Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push u X.reg_add) (SAV.PV.Inf.push_pair p hf hg))

lemma push_neg (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Z R) {f : Z → X.pts} (hf : Z.Reg X.toPV f) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p (SAV.PV.Reg.comp X.reg_neg hf) =
      -(Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p hf) := by
  rw [neg_eq, SAV.PV.Inf.push_push]

private lemma models_nsmul (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Z R) {f : Z → X.pts} (hf : Z.Reg X.toPV f)
    (m : ℕ) : Models p (m • Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p hf) (fun z => m • f z) := by
  induction m with
  | zero =>
    simp_rw [zero_smul]
    exact Models.zero
  | succ m ih =>
    simp_rw [succ_nsmul]
    exact ih.add ⟨hf, rfl⟩

lemma push_nsmul (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Z R) {f : Z → X.pts} (hf : Z.Reg X.toPV f)
    (n : ℕ) (h : Z.Reg X.toPV (fun z => n • f z)) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p h = n • Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p hf :=
  ((models_nsmul p hf n).eq ⟨h, rfl⟩ fun _ => rfl).symm

lemma push_zsmul (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Z R) {f : Z → X.pts} (hf : Z.Reg X.toPV f)
    (n : ℤ) (h : Z.Reg X.toPV (fun z => n • f z)) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p h = n • Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p hf := by
  have hm (n : ℤ) : Models p (n • Conjectures.Bsd.ShaAvApproxBaseV1.Inf.push p hf) (fun z => n • f z) := by
    cases n with
    | ofNat n => simpa using models_nsmul p hf n
    | negSucc n => simpa using (models_nsmul p hf (n + 1)).neg
  exact ((hm n).eq ⟨h, rfl⟩ fun _ => rfl).symm

lemma lift_add_eval (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (x : X.pts) {f : X.pts → ℂ}
    (hf : X.toPV.RegAt (x + p.base) f) :
    (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV x + p).eval f = p.eval (fun y => f (x + y)) := by
  have h := SAV.PV.Inf.push_add p (SAV.PV.Reg.const X.toPV X.toPV x) (SAV.PV.Reg.id X.toPV)
  rw [SAV.PV.Inf.push_const, SAV.PV.Inf.push_id] at h
  rw [← h]
  exact SAV.PV.Inf.push_eval p _ hf

lemma add_lift_eval (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) (x : X.pts) {f : X.pts → ℂ}
    (hf : X.toPV.RegAt (p.base + x) f) :
    (p + Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV x).eval f = p.eval (fun y => f (y + x)) := by
  have h := SAV.PV.Inf.push_add p (SAV.PV.Reg.id X.toPV) (SAV.PV.Reg.const X.toPV X.toPV x)
  rw [SAV.PV.Inf.push_const, SAV.PV.Inf.push_id] at h
  rw [← h]
  exact SAV.PV.Inf.push_eval p _ hf

lemma add_eval (p q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV R) {f : X.pts → ℂ}
    (hf : X.toPV.RegAt (p.base + q.base) f) :
    (p + q).eval f = (SAV.PV.Inf.pair p q).eval (fun z => f (z.1 + z.2)) :=
  SAV.PV.Inf.push_eval (SAV.PV.Inf.pair p q) X.reg_add hf

end SAV.PV.Inf
end
end
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
