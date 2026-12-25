import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U04InfCoreB

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV
lemma Normalized.unique {ι : Type} [LinearOrder ι] {u : ι → ℂ} {i j : ι}
    (hi : u i = 1 ∧ ∀ k < i, u k = 0) (hj : u j = 1 ∧ ∀ k < j, u k = 0) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact one_ne_zero (hi.1.symm.trans (hj.2 i h))
  · exact one_ne_zero (hj.1.symm.trans (hi.2 j h))
lemma act_coord_of_exists {X : PV} {g : AutC} {x : X.pts}
    (h : ∃ y, X.coord y = g ∘ X.coord x) (i : X.ι) : X.coord (X.act g x) i = g (X.coord x i) := by
  change X.coord (by classical exact if h' : ∃ y, X.coord y = g ∘ X.coord x then h'.choose else x) i = _
  rw [dite_eq_left h]; exact congrFun h.choose_spec i
lemma act_one {X : PV} (x : X.pts) : X.act 1 x = x :=
  X.coord_injective (funext fun i => by rw [act_coord_of_exists ⟨x, rfl⟩]; rfl)
lemma Stable.inv {X : PV} {g : AutC} (h : X.Stable g) : X.Stable g⁻¹ :=
  ⟨h.coord_act_inv, by simpa using h.coord_act⟩
lemma Stable.one (X : PV) : X.Stable 1 :=
  ⟨fun x i => by rw [act_one]; rfl, fun x i => by simpa using congrFun (congrArg X.coord (act_one x)) i⟩
lemma Stable.mul {X : PV} {g k : AutC} (hg : X.Stable g) (hk : X.Stable k) : X.Stable (g * k) :=
  ⟨fun x i => act_coord_of_exists ⟨X.act g (X.act k x), funext fun j => by rw [hg.coord_act, hk.coord_act]; rfl⟩ i,
   fun x i => act_coord_of_exists ⟨X.act k⁻¹ (X.act g⁻¹ x), funext fun j => by rw [hk.coord_act_inv, hg.coord_act_inv]; rfl⟩ i⟩
lemma Stable.act_mul {X : PV} {g k : AutC} (hg : X.Stable g) (hk : X.Stable k) (x : X.pts) :
    X.act (g * k) x = X.act g (X.act k x) :=
  X.coord_injective (funext fun i => by rw [(hg.mul hk).coord_act, hg.coord_act, hk.coord_act]; rfl)
lemma Stable.act_inv_act {X : PV} {g : AutC} (h : X.Stable g) (x : X.pts) :
    X.act g⁻¹ (X.act g x) = x :=
  X.coord_injective (funext fun i => by rw [h.coord_act_inv, h.coord_act]; exact show g⁻¹ (g _) = _ from by simp)
lemma Stable.act_act_inv {X : PV} {g : AutC} (h : X.Stable g) (x : X.pts) :
    X.act g (X.act g⁻¹ x) = x :=
  X.coord_injective (funext fun i => by rw [h.coord_act, h.coord_act_inv]; exact g.apply_symm_apply _)
lemma Stable.surjective {X : PV} {g : AutC} (h : X.Stable g) : Function.Surjective (X.act g) :=
  fun x => ⟨X.act g⁻¹ x, h.act_act_inv x⟩
end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV




/-! ### Verbatim source: OAI/NumberTheory/ShaAV/AV/Act.lean -/
/-!
# Galois action on coordinates and sections
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV
namespace PV
open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X

variable {X Y : PV} {g h : AutC} {F : Amb}

theorem Normalized.act {ι : Type} [LinearOrder ι] {u : ι → ℂ} (hu : Normalized u)
    (g : AutC) : Normalized (g ∘ u) := by
  obtain ⟨i,hi,hj⟩ := hu
  exact ⟨i, by simp [hi], fun j h => by simp [hj _ h]⟩

theorem Stable.lead_act (hg : X.Stable g) (x : X) :
    X.lead (X.act g x) = X.lead x := by
  apply Normalized.unique (u := X.coord (X.act g x))
  · exact ⟨X.coord_lead _, fun _ h => PVX.coord_before X _ h⟩
  · exact ⟨by simp [hg.coord_act], fun j h => by simp [hg.coord_act, PVX.coord_before X _ h]⟩

private theorem prod_coord_act (hx : X.Stable g) (hy : Y.Stable g) (z : X × Y) :
    (X.prod Y).coord (X.act g z.1, Y.act g z.2) = g ∘ (X.prod Y).coord z := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective k
  change X.coord (X.act g z.1) i * Y.coord (Y.act g z.2) j = g (X.coord z.1 i * Y.coord z.2 j)
  rw [hx.coord_act, hy.coord_act, map_mul]

theorem Stable.prod (hx : X.Stable g) (hy : Y.Stable g) :
    (X.prod Y).Stable g :=
  stable_of_exists (fun z => ⟨_, prod_coord_act hx hy z⟩)
    (fun z => ⟨_, prod_coord_act hx.inv hy.inv z⟩)

theorem Stable.act_prod (hx : X.Stable g) (hy : Y.Stable g) (z : X × Y) :
    (X.prod Y).act g z = (X.act g z.1, Y.act g z.2) :=
  act_eq (prod_coord_act hx hy z)

theorem Defined.prod (hx : X.Defined F) (hy : Y.Defined F) :
    (X.prod Y).Defined F :=
  fun _ hg => (hx hg).prod (hy hg)

theorem rat_prod (X Y : PV) (F : Amb) (z : X × Y) :
    (X.prod Y).Rat F z ↔ X.Rat F z.1 ∧ Y.Rat F z.2 := by
  constructor
  · intro hz
    constructor
    · intro i
      have : X.coord z.1 i * Y.coord z.2 (Y.lead z.2) ∈ F := hz (toLex (i,Y.lead z.2))
      simpa using this
    · intro j
      have : X.coord z.1 (X.lead z.1) * Y.coord z.2 j ∈ F := hz (toLex (X.lead z.1,j))
      simpa using this
  · rintro ⟨hx,hy⟩ k
    exact F.mul_mem (hx _) (hy _)

/-- Conjugation of functions. -/
def gal (X : PV) (g : AutC) : (X → ℂ) →+* (X → ℂ) where
  toFun f x := g (f (X.act g⁻¹ x))
  map_one' := funext fun _ => map_one g
  map_mul' _ _ := funext fun _ => map_mul g _ _
  map_zero' := funext fun _ => map_zero g
  map_add' _ _ := funext fun _ => map_add g _ _

theorem gal_apply (X : PV) (g : AutC) (f : X → ℂ) (x : X) :
    X.gal g f x = g (f (X.act g⁻¹ x)) := rfl

theorem Stable.gal_act (hg : X.Stable g) (f : X → ℂ) (x : X) :
    X.gal g f (X.act g x) = g (f x) := by
  rw [gal_apply, hg.act_inv_act]

theorem Stable.gal_eq_iff (hg : X.Stable g) {f f' : X → ℂ} :
    X.gal g f = f' ↔ ∀ x, f' (X.act g x) = g (f x) := by
  constructor
  · rintro rfl
    exact hg.gal_act _
  · intro e
    funext y
    obtain ⟨x,rfl⟩ := hg.surjective y
    rw [hg.gal_act, e]

theorem gal_smul (X : PV) (g : AutC) (c : ℂ) (f : X → ℂ) :
    X.gal g (c • f) = g c • X.gal g f :=
  funext fun x => map_mul g c (f (X.act g⁻¹ x))

theorem Stable.gal_var (hg : X.Stable g) (i : X.ι) :
    X.gal g (X.var i) = X.var i :=
  hg.gal_eq_iff.mpr (fun x => hg.coord_act x i)

theorem Stable.gal_ev (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) :
    X.gal g (X.ev P) = X.ev (P.map g.toRingHom) := by
  refine hg.gal_eq_iff.mpr fun x => ?_
  change aeval _ _ = g.toRingHom (aeval _ _)
  rw [aeval_eq_eval, aeval_eq_eval, map_eval]
  exact congrArg (fun v => eval v (P.map g.toRingHom)) (funext fun i => hg.coord_act x i)

theorem Stable.gal_mem (hg : X.Stable g) {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) :
    X.gal g f ∈ X.forms d := by
  obtain ⟨P,hP,rfl⟩ := hf
  change X.gal g (X.ev P) ∈ _
  rw [hg.gal_ev]
  exact ⟨_, IsHomogeneous.map hP _, rfl⟩

theorem Stable.gal_mul (hg : X.Stable g) (hh : X.Stable h) (f : X → ℂ) :
    X.gal (g*h) f = X.gal g (X.gal h f) := by
  refine (hg.mul hh).gal_eq_iff.mpr fun x => ?_
  rw [hg.act_mul hh, hg.gal_act, hh.gal_act]
  rfl

@[simp] theorem gal_one (X : PV) (f : X → ℂ) : X.gal 1 f = f := by
  funext x
  rw [gal_apply, inv_one, act_one]
  rfl

theorem Stable.gal_inv_gal (hg : X.Stable g) (f : X → ℂ) :
    X.gal g⁻¹ (X.gal g f) = f := by
  rw [← hg.inv.gal_mul hg, inv_mul_cancel, gal_one]

theorem Stable.gal_gal_inv (hg : X.Stable g) (f : X → ℂ) :
    X.gal g (X.gal g⁻¹ f) = f := by
  rw [← hg.gal_mul hg.inv, mul_inv_cancel, gal_one]

theorem Stable.continuous (hg : X.Stable g) :
    @Continuous X X X.top X.top (X.act g) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨d,f,hf,rfl⟩
  exact TopologicalSpace.GenerateOpen.basic _ ⟨d, _, hg.inv.gal_mem hf, by
    ext x
    change f (X.act g x) ≠ 0 ↔ X.gal g⁻¹ f x ≠ 0
    rw [gal_apply, inv_inv, map_ne_zero_iff _ (g⁻¹ : AutC).injective]⟩

def Stable.homeo (hg : X.Stable g) : @Homeomorph X X X.top X.top :=
  letI := X.top
  { toFun := X.act g
    invFun := X.act g⁻¹
    left_inv := hg.act_inv_act
    right_inv := hg.act_act_inv
    continuous_toFun := hg.continuous
    continuous_invFun := hg.inv.continuous }

theorem Stable.gal_regAt (hg : X.Stable g) {x : X} {f : X → ℂ} (hf : X.RegAt x f) :
    X.RegAt (X.act g x) (X.gal g f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := hf
  refine ⟨d, _, hg.gal_mem ha, ?_, ?_⟩
  · rw [hg.gal_act]
    exact (map_ne_zero _).mpr hax
  · rw [← map_mul]
    exact hg.gal_mem haf

end PV
end Conjectures.Bsd.ShaAvCoarseV1.SAV
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/Group.lean -/
/-!
# Group structure on infinitesimal points

By functoriality the algebraic group laws extend to infinitesimal points over any
augmented algebra, compatibly with algebra maps, reduction and the action on arcs.

-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

variable {X : AV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  [CommRing S] [Algebra ℂ S] [Aug S]

instance : Zero (X.Inf R) := ⟨X.lift 0⟩

instance : Neg (X.Inf R) := ⟨fun p => p.push X.reg_neg⟩

instance : Add (X.Inf R) := ⟨fun p q => (p.pair q).push X.reg_add⟩

private def Models {Z : PV} (t : Z.Inf R) (p : X.Inf R) (f : Z → X) : Prop :=
  ∃ h : Z.Reg X.toPV f, p = t.push h

namespace Models

variable {Z : PV} {t : Z.Inf R} {p q : X.Inf R} {f g : Z → X}

private lemma eq (h : Models t p f) (k : Models t q g) (e : ∀ z, f z = g z) : p = q := by
  obtain ⟨hf,rfl⟩ := h
  obtain ⟨hg,rfl⟩ := k
  exact t.push_congr (funext e)

private lemma add (h : Models t p f) (k : Models t q g) :
    Models t (p+q) (fun z => f z + g z) := by
  obtain ⟨hf,rfl⟩ := h
  obtain ⟨hg,rfl⟩ := k
  refine ⟨X.reg_add.comp (hf.pair hg), ?_⟩
  change ((t.push hf).pair (t.push hg)).push X.reg_add = _
  rw [← t.push_pair hf hg]
  exact t.push_push _ _

private lemma neg (h : Models t p f) : Models t (-p) (fun z => -f z) := by
  obtain ⟨hf,rfl⟩ := h
  exact ⟨X.reg_neg.comp hf, t.push_push _ _⟩

private lemma zero : Models t (0 : X.Inf R) (fun _ => 0) :=
  ⟨.const _ _ _, (t.push_const _).symm⟩

private lemma self (p : X.Inf R) : Models p p id :=
  ⟨.id _, p.push_id.symm⟩

private lemma fst {Y : PV} (h : Models t p f) (s : Y.Inf R) :
    Models (t.pair s) p (fun z => f z.1) := by
  obtain ⟨hf,rfl⟩ := h
  refine ⟨hf.comp (PVX.reg_fst Z Y), ?_⟩
  exact (congrArg (fun u => u.push hf) (t.pair_fst s).symm).trans
    ((t.pair s).push_push _ hf)

private lemma snd {Y : PV} (h : Models t p f) (s : Y.Inf R) :
    Models (s.pair t) p (fun z => f z.2) := by
  obtain ⟨hf,rfl⟩ := h
  refine ⟨hf.comp (PVX.reg_snd Y Z), ?_⟩
  exact (congrArg (fun u => u.push hf) (s.pair_snd t).symm).trans
    ((s.pair t).push_push _ hf)

lemma assoc (p q r : X.Inf R) : (p + q) + r = p + (q + r) := by
  have a := ((self p).fst q).fst r
  have b := ((self q).snd p).fst r
  have c := (self r).snd (p.pair q)
  exact ((a.add b).add c).eq (a.add (b.add c)) fun _ => add_assoc _ _ _

lemma comm (p q : X.Inf R) : p + q = q + p := by
  have a := (self p).fst q
  have b := (self q).snd p
  exact (a.add b).eq (b.add a) fun _ => add_comm _ _

lemma right_unit (p : X.Inf R) : p + 0 = p :=
  ((Models.self p).add Models.zero).eq (Models.self p) fun _ => add_zero _

lemma cancel (p : X.Inf R) : -p + p = 0 :=
  ((Models.self p).neg.add (Models.self p)).eq Models.zero fun _ => neg_add_cancel _

end Models

instance : AddCommGroup (X.Inf R) :=
  { zero_add p := (Models.comm _ _).trans (Models.right_unit p), neg_add_cancel := Models.cancel, nsmul := nsmulRec, zsmul := zsmulRec, add_assoc := Models.assoc, add_comm := Models.comm, add_zero := Models.right_unit }

lemma add_eq (p q : X.Inf R) : p + q = (p.pair q).push X.reg_add := rfl

lemma neg_eq (p : X.Inf R) : -p = p.push X.reg_neg := rfl

@[simp] lemma base_zero : (0 : X.Inf R).base = 0 := rfl
@[simp] lemma base_add (p q : X.Inf R) : (p + q).base = p.base + q.base := rfl

@[simp] lemma lift_zero : (X.lift 0 : X.Inf R) = 0 := rfl

@[simp] lemma lift_add (x y : X) : (X.lift (x+y) : X.Inf R) = X.lift x + X.lift y := by
  rw [add_eq, pair_lift]
  exact (lift_push (X := X.toPV.prod X.toPV) (x, y) X.reg_add).symm

@[simp] lemma zero_map (f : R →ₐ[ℂ] S) : (0 : X.Inf R).map f = 0 := lift_map _ _

@[simp] lemma add_map (p q : X.Inf R) (f : R →ₐ[ℂ] S) :
    (p + q).map f = p.map f + q.map f := by
  rw [add_eq, ← map_push, pair_map, add_eq]

def infBaseAux (X : AV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] :
    X.Inf R →+ X :=
  ⟨⟨base, base_zero⟩, base_add⟩

def infLiftAux (X : AV) (R : Type*) [CommRing R] [Algebra ℂ R] [Aug R] :
    X →+ X.Inf R :=
  ⟨⟨X.lift, lift_zero⟩, lift_add⟩

def infMapAux (X : AV) (f : R →ₐ[ℂ] S) : X.Inf R →+ X.Inf S :=
  ⟨⟨fun p => p.map f, zero_map f⟩, fun p q => add_map p q f⟩





@[simp] lemma infBase_apply (p : X.Inf R) : infBaseAux X R p = p.base := rfl

@[simp] lemma infLift_apply (x : X) : infLiftAux X R x = X.lift x := rfl

@[simp] lemma infMap_apply (f : R →ₐ[ℂ] S) (p : X.Inf R) :
    infMapAux X f p = p.map f := rfl

@[simp] lemma base_neg (p : X.Inf R) :
    (-p).base = -p.base :=
  map_neg (infBaseAux X R) p

@[simp] lemma lift_neg (p : X) :
    (X.lift (-p) : X.Inf R) = -X.lift p :=
  map_neg (infLiftAux X R) p

@[simp] lemma neg_map (p : X.Inf R) (f : R →ₐ[ℂ] S) :
    (-p).map f = -p.map f :=
  map_neg (infMapAux X f) p

@[simp] lemma base_sub (p q : X.Inf R) :
    (p - q).base = p.base - q.base :=
  map_sub (infBaseAux X R) p q

@[simp] lemma lift_sub (p q : X) :
    (X.lift (p - q) : X.Inf R) = X.lift p - X.lift q :=
  map_sub (infLiftAux X R) p q

@[simp] lemma sub_map (p q : X.Inf R) (f : R →ₐ[ℂ] S) :
    (p - q).map f = p.map f - q.map f :=
  map_sub (infMapAux X f) p q

@[simp] lemma base_nsmul (n : ℕ) (p : X.Inf R) :
    (n • p).base = n • p.base :=
  map_nsmul (infBaseAux X R) n p

@[simp] lemma lift_nsmul (n : ℕ) (p : X) :
    (X.lift (n • p) : X.Inf R) = n • X.lift p :=
  map_nsmul (infLiftAux X R) n p

@[simp] lemma nsmul_map (n : ℕ) (p : X.Inf R) (f : R →ₐ[ℂ] S) :
    (n • p).map f = n • p.map f :=
  map_nsmul (infMapAux X f) n p

@[simp] lemma base_zsmul (n : ℤ) (p : X.Inf R) :
    (n • p).base = n • p.base :=
  map_zsmul (infBaseAux X R) n p

@[simp] lemma lift_zsmul (n : ℤ) (p : X) :
    (X.lift (n • p) : X.Inf R) = n • X.lift p :=
  map_zsmul (infLiftAux X R) n p

@[simp] lemma zsmul_map (n : ℤ) (p : X.Inf R) (f : R →ₐ[ℂ] S) :
    (n • p).map f = n • p.map f :=
  map_zsmul (infMapAux X f) n p

variable {Z : PV}

lemma push_add (p : Z.Inf R) {f g : Z → X}
    (hf : Z.Reg X.toPV f) (hg : Z.Reg X.toPV g) :
    p.push (X.reg_add.comp (hf.pair hg)) = p.push hf + p.push hg := by
  rw [add_eq, ← push_pair]
  exact (p.push_push (hf.pair hg) X.reg_add).symm

lemma push_neg (p : Z.Inf R) {f : Z → X} (hf : Z.Reg X.toPV f) :
    p.push (X.reg_neg.comp hf) = -(p.push hf) := by rw [neg_eq, push_push]

private lemma models_nsmul (p : Z.Inf R) {f : Z → X} (hf : Z.Reg X.toPV f)
    (m : ℕ) : Models p (m • p.push hf) (fun z => m • f z) := by
  induction m with
  | zero =>
    simp_rw [zero_smul]
    exact Models.zero
  | succ m ih =>
    simp_rw [succ_nsmul]
    exact ih.add ⟨hf, rfl⟩

lemma push_nsmul (p : Z.Inf R) {f : Z → X} (hf : Z.Reg X.toPV f)
    (n : ℕ) (h : Z.Reg X.toPV (fun z => n • f z)) :
    p.push h = n • p.push hf :=
  ((models_nsmul p hf n).eq ⟨h,rfl⟩ fun _ => rfl).symm

lemma push_zsmul (p : Z.Inf R) {f : Z → X} (hf : Z.Reg X.toPV f)
    (n : ℤ) (h : Z.Reg X.toPV (fun z => n • f z)) :
    p.push h = n • p.push hf := by
  have hm (n : ℤ) : Models p (n • p.push hf) (fun z => n • f z) := by
    cases n with
    | ofNat n => simpa using models_nsmul p hf n
    | negSucc n => simpa using (models_nsmul p hf (n+1)).neg
  exact ((hm n).eq ⟨h,rfl⟩ fun _ => rfl).symm

lemma lift_add_eval (p : X.Inf R) (x : X) {f : X → ℂ}
    (hf : X.RegAt (x + p.base) f) :
    (X.lift x + p).eval f = p.eval (fun y => f (x+y)) := by
  have h := p.push_add (.const _ _ x) (.id _)
  rw [push_const, push_id] at h
  rw [← h]
  exact p.push_eval _ hf

lemma add_lift_eval (p : X.Inf R) (x : X) {f : X → ℂ}
    (hf : X.RegAt (p.base + x) f) :
    (p + X.lift x).eval f = p.eval (fun y => f (y+x)) := by
  have h := p.push_add (.id _) (.const _ _ x)
  rw [push_const, push_id] at h
  rw [← h]
  exact p.push_eval _ hf

lemma add_eval (p q : X.Inf R) {f : X → ℂ} (hf : X.RegAt (p.base + q.base) f) :
    (p + q).eval f = (p.pair q).eval (fun z => f (z.1 + z.2)) :=
  (p.pair q).push_eval X.reg_add hf

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Inf/Action.lean -/
/-!
# Conjugating formal points

A coordinatewise Galois action on arcs. Stability ensures this still lies on the variety.
This is the same convention as for ordinary points (`PV.act`).

-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf

open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X map eval

variable {X : PV} {σ : Type*} {K L : Amb} {g : AutC} {p : X.Arc σ}

/-- Arc coordinates lie in `K⟦σ⟧`. -/
def Rat (p : X.Arc σ) (K : Amb) : Prop :=
  ∀ i d, MvPowerSeries.coeff d (p.coord i) ∈ K

open Classical in
/-- Coordinatewise conjugation, leaving the input unchanged if outside X. -/
def act (p : X.Arc σ) (g : AutC) : X.Arc σ :=
  if h : ∃ q : X.Arc σ, ∀ i, q.coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)
  then h.choose else p

lemma Rat.base (h : p.Rat K) : X.Rat K p.base := fun i => by
  simpa using h i 0

lemma Rat.mono (h : p.Rat K) (hKL : K ≤ L) : p.Rat L := fun i d => hKL (h i d)

lemma act_eq {q : X.Arc σ}
    (h : ∀ i, q.coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)) :
    p.act g = q := by
  unfold act
  split
  · rename_i he
    exact ext fun i => (he.choose_spec i).trans (h i).symm
  · rename_i hn
    exact (hn ⟨q,h⟩).elim

lemma Rat.act (h : p.Rat K) (hg : Fixes g K) : p.act g = p :=
  act_eq fun i => MvPowerSeries.ext fun d => by
    rw [MvPowerSeries.coeff_map]
    exact (hg _ (h i d)).symm

lemma map_series_algebraMap (g : AutC) (c : ℂ) :
    MvPowerSeries.map (g : ℂ →+* ℂ) (algebraMap ℂ (MvPowerSeries σ ℂ) c) =
      algebraMap ℂ (MvPowerSeries σ ℂ) (g c) := by
  simp [MvPowerSeries.algebraMap_apply]

private lemma map_aeval_inv {ι R : Type*} [CommRing R] [Algebra ℂ R]
    (f : R →+* R) (hf : ∀ c, f (algebraMap ℂ R c) = algebraMap ℂ R (g c))
    (v : ι → R) (P : MvPolynomial ι ℂ) :
    aeval (fun i => f (v i)) P =
      f (aeval v (MvPolynomial.map (g.symm : ℂ →+* ℂ) P)) := by
  rw [map_aeval, eval₂Hom_map_hom,
    show (f.comp (algebraMap ℂ R)).comp (g.symm : ℂ →+* ℂ) = algebraMap ℂ R from
      RingHom.ext fun c => by
        change f (algebraMap ℂ R (g.symm c)) = _
        rw [hf, g.apply_symm_apply]]
  rfl

lemma act_lead (hg : X.Stable g) (x : X) : X.lead (X.act g x) = X.lead x := by
  refine Normalized.unique ((X.normalized (X.act g x)).choose_spec) ⟨?_, ?_⟩
  · rw [hg.coord_act, X.coord_lead, map_one]
  · intro j hj
    rw [hg.coord_act, PVX.coord_before X x hj, map_zero]

lemma act_ev (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) (x : X) :
    X.ev P (X.act g x) = g (X.ev (MvPolynomial.map (g.symm : ℂ →+* ℂ) P) x) := by
  change aeval (X.coord (X.act g x)) P = _
  rw [show X.coord (X.act g x) = fun i => g (X.coord x i) from funext (hg.coord_act x)]
  exact map_aeval_inv (g := g) (g : ℂ →+* ℂ) (fun _ => rfl) (X.coord x) P

private lemma act_spec (p : X.Arc σ) (hg : X.Stable g) :
    (p.act g).base = X.act g p.base ∧
    ∀ i, (p.act g).coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i) := by
  let q : X.Arc σ :=
    { base := X.act g p.base
      coord := fun i => MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)
      reduce := fun i => by
        rw [Aug.res_series, MvPowerSeries.constantCoeff_map, constantCoeff_coord, hg.coord_act]
        rfl
      norm := by rw [act_lead hg, p.norm, map_one]
      vanish := by
        intro d P hp h
        rw [map_aeval_inv _ (map_series_algebraMap g),
          p.vanish (hp.map _) _, map_zero]
        intro x
        have e : X.ev P (X.act g x) = 0 := by
          change aeval _ P = _
          simpa using h (X.act g x)
        rw [act_ev hg, map_eq_zero] at e
        change aeval _ _ = _ at e
        simpa using e }
  rw [show p.act g = q from act_eq fun _ => rfl]
  exact ⟨rfl, fun _ => rfl⟩

lemma act_base (p : X.Arc σ) (hg : X.Stable g) :
    (p.act g).base = X.act g p.base := (act_spec p hg).1

lemma act_coord (p : X.Arc σ) (hg : X.Stable g) (i : X.ι) :
    (p.act g).coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i) :=
  (act_spec p hg).2 i

lemma act_aeval (p : X.Arc σ) (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) :
    aeval (p.act g).coord P =
      MvPowerSeries.map (g : ℂ →+* ℂ)
        (aeval p.coord (MvPolynomial.map (g.symm : ℂ →+* ℂ) P)) := by
  rw [show (p.act g).coord = fun i => _ from funext (p.act_coord hg)]
  exact map_aeval_inv _ (map_series_algebraMap g) _ _

lemma map_series_inverse (g : AutC) (r : MvPowerSeries σ ℂ) :
    MvPowerSeries.map (g : ℂ →+* ℂ) (Ring.inverse r) =
      Ring.inverse (MvPowerSeries.map (g : ℂ →+* ℂ) r) := by
  apply Aug.map_inverse_of
  rw [Aug.isUnit_iff, Aug.isUnit_iff, Aug.res_series,
    MvPowerSeries.constantCoeff_map, Aug.res_series]
  exact fun h h0 => h (by rw [h0, map_zero])

lemma act_aff (p : X.Arc σ) (hg : X.Stable g) (i j : X.ι) :
    (p.act g).aff i j = MvPowerSeries.map (g : ℂ →+* ℂ) (p.aff i j) := by
  rw [aff, aff, act_coord p hg, act_coord p hg, map_mul, map_series_inverse]

lemma lift_act (hg : X.Stable g) (x : X) :
    (X.lift x : X.Arc σ).act g = X.lift (X.act g x) := by
  apply Inf.ext; intro i
  rw [act_coord _ hg, lift_coord, lift_coord, hg.coord_act, map_series_algebraMap]

lemma coeff_mem_iff_fixed {r : MvPowerSeries σ ℂ} :
    (∀ d, MvPowerSeries.coeff d r ∈ K) ↔
      ∀ g : AutC, Fixes g K → MvPowerSeries.map (g : ℂ →+* ℂ) r = r := by
  constructor
  · exact fun h g hg => MvPowerSeries.ext fun d => by
      rw [MvPowerSeries.coeff_map]
      exact hg _ (h d)
  · exact fun h d => Gal.mem_iff_fixed.mpr fun g hg => by
      have e := congrArg (MvPowerSeries.coeff d) (h g hg)
      rw [MvPowerSeries.coeff_map] at e
      exact e

lemma rat_lift {x : X} (hx : X.Rat K x) : (X.lift x : X.Arc σ).Rat K :=
  fun i => coeff_mem_iff_fixed.mpr fun g hg => by
    rw [lift_coord, map_series_algebraMap, hg _ (hx i)]

lemma rat_iff (h : X.Defined K) :
    p.Rat K ↔ ∀ g, Fixes g K → p.act g = p := by
  constructor
  · exact fun hp g hg => hp.act hg
  · exact fun hp i => coeff_mem_iff_fixed.mpr fun g hg => by
      rw [← act_coord p (h hg), hp g hg]

lemma Rat.aff (hp : p.Rat K) (i j : X.ι) :
    ∀ d, MvPowerSeries.coeff d (p.aff i j) ∈ K :=
  coeff_mem_iff_fixed.mpr fun g hg => by
    rw [Inf.aff, map_mul, map_series_inverse,
      coeff_mem_iff_fixed.mp (hp i) g hg, coeff_mem_iff_fixed.mp (hp j) g hg]

end Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.Inf
end
end


