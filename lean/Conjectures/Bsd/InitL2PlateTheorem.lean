import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialL2V1

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvInitialL2V1

namespace PlateRealization

-- Use the original wires, with only zero maps and identities. The zones
-- will be the tight cuts themselves, represented as principal lower sets.
private abbrev W (D : Scale) := HX.Little.Wire D

private def emptyWire (D : Scale) : W D := by
  refine ⟨fixed Empty, ⟨?_, ?_⟩⟩
  · constructor
    change (GermKit.gc Prop (Finite Empty)).val = (GermKit.gc Prop True).val
    rw [eq_true (inferInstance : Finite Empty)]
  · have he : hcard (fixed Empty) = std (Nat.card Empty) :=
      (germEquiv ℕ).symm_apply_apply (std (Nat.card Empty))
    refine ⟨0, ?_⟩
    rw [he, show Nat.card Empty = 0 by simp, hnatToReal, hyMap_std, Nat.cast_zero]
    change |(0 : HR)| ≤ _
    simp

private inductive Arrow {D : Scale} (A B : W D) : Type
  | zero
  | ident (eqWire : A = B)

private def compose {D : Scale} {A B E : W D} (g : Arrow B E) (f : Arrow A B) :
    Arrow A E :=
  match g, f with
  | .ident hg, .ident hf => .ident (hf.trans hg)
  | _, _ => .zero

private def signature (D : Scale) : HX.Sig D where
  knobs := {
    Wire := W D
    Arr := Arrow
    ar := fun _ => True
    prodCore := fun A _ => A
    idCore := fun _ => .ident rfl
    compCore := compose
    pairCore := fun f _ => f
    fstCore := fun _ _ => .ident rfl
    sndCore := fun _ _ => .zero
    inlCore := fun _ _ => .ident rfl
    inrCore := fun _ _ => .zero
    piCore := fun _ => emptyWire D
    evalCore := fun _ _ => .zero
    zeroArr := fun _ _ => .zero
    addArr := fun f _ => f
    negArr := fun f => f
  }
  small_ar := fun _ _ => trivial

variable {D G : Scale} {kx : HX.Sig G} {C : HX G kx}
  {h : Scale.leScale D G} {X : C.Obj} (p : HX.Plate C h X)

private abbrev Zone (A : W D) := {U : (p.onObj A).Sub // p.Tight U}

private def bot (A : W D) : Zone p A := ⟨_, p.tight_bot A⟩
private def top (A : W D) : Zone p A := ⟨_, p.tight_top A⟩

variable {A B : W D}

private def meet (u v : Zone p A) : Zone p A :=
  ⟨_, p.tight_inf u.property v.property⟩

private def joinZone (u v : Zone p A) : Zone p A :=
  ⟨_, p.tight_sup u.property v.property⟩

private def lower (u : Zone p A) : Set (Zone p A) :=
  {x | HX.Obj.Sub.leSub x.val u.val}

private theorem selfMem (u : Zone p A) : u ∈ lower p u := Set.Subset.rfl

private theorem botMem (u : Zone p A) : bot p A ∈ lower p u := u.val.lo

private theorem belowTop (u : Zone p A) : u ∈ lower p (top p A) := u.val.hi

private theorem lower_mono {u v : Zone p A} (huv : HX.Obj.Sub.leSub u.val v.val) :
    lower p u ⊆ lower p v := by
  intro x hx
  exact Set.Subset.trans hx huv

private theorem zone_ext {u v : Zone p A} (huv : u ∈ lower p v) (hvu : v ∈ lower p u) :
    u = v := by
  have hz : u.val.zone = v.val.zone := C.ext _ _ (Set.Subset.antisymm huv hvu)
  rcases u with ⟨⟨u, _, _⟩, _⟩
  rcases v with ⟨⟨v, _, _⟩, _⟩
  change u = v at hz
  cases hz
  rfl

private theorem lower_bot (A : W D) : lower p (bot p A) = {bot p A} := by
  ext x
  exact ⟨fun hx => zone_ext p hx (botMem p x), fun hx => hx.symm ▸ selfMem p (bot p A)⟩

private def act (f : Arrow A B) (x : Zone p A) : Zone p B :=
  match f with
  | .zero => bot p _
  | .ident e => e ▸ x

private def cut (u : Zone p A) (f : Arrow A B) : Zone p A :=
  match f with
  | .zero => u
  | .ident _ => bot p _

private theorem compLaw {E : W D} (g : Arrow B E) (f : Arrow A B) (x : Zone p A) :
    act p (compose g f) x = act p g (act p f x) := by
  cases g with
  | zero => cases f <;> rfl
  | ident hg => cases hg; cases f <;> rfl

private theorem imageLaw (u : Zone p A) (f : Arrow A B) (y : Zone p B) :
    y ∈ lower p (act p f u) ↔ ∃ x ∈ lower p u, act p f x = y := by
  cases f with
  | zero =>
    change y ∈ lower p (bot p B) ↔ ∃ _x ∈ lower p u, bot p B = y
    rw [lower_bot, Set.mem_singleton_iff]
    exact ⟨fun e => ⟨u, selfMem p u, e.symm⟩, fun ⟨_, _, e⟩ => e.symm⟩
  | ident e =>
    cases e
    change y ∈ lower p u ↔ ∃ x ∈ lower p u, x = y
    simp

private theorem cutLaw (u : Zone p A) (f : Arrow A B) (x : Zone p A) :
    x ∈ lower p (cut p u f) ↔ x ∈ lower p u ∧ act p f x = bot p B := by
  cases f with
  | zero => exact ⟨fun hx => ⟨hx, rfl⟩, And.left⟩
  | ident e =>
    cases e
    change x ∈ lower p (bot p A) ↔ x ∈ lower p u ∧ x = bot p A
    rw [lower_bot, Set.mem_singleton_iff]
    exact ⟨fun he => ⟨he.symm ▸ botMem p u, he⟩, And.right⟩

private theorem rankLaw (u : Zone p A) (f : Arrow A B) :
    p.length (cut p u f).val + p.length (act p f u).val = p.length u.val := by
  cases f with
  | zero =>
    change p.length u.val + p.length (HX.Obj.Sub.bot (p.onObj B)) = _
    rw [p.length_bot]
    change Scale.R.mk ((p.length u.val).val + 0) = _
    rw [add_zero]
  | ident e =>
    cases e
    change p.length (HX.Obj.Sub.bot (p.onObj A)) + p.length u.val = _
    rw [p.length_bot]
    change Scale.R.mk (0 + (p.length u.val).val) = _
    rw [zero_add]

private def model : HX D (signature D) where
  Pin _ := Zone p
  zeroPin _ := bot p
  addPin x _ := x
  negPin x := x
  Zone := Zone p
  repr _ := lower p
  length u := p.length u.val
  act := act p
  act_add _ _ _ := rfl
  act_id _ := rfl
  act_comp := compLaw p
  act_add_map _ _ _ := rfl
  repr_add_mem _ _ _ _ hx _ := hx
  botZone := bot p
  topZone := top p
  infZone := meet p
  supZone := joinZone p
  imageZone u f := act p f u
  cutZone := cut p
  prodZone u _ := u
  piZone _ _ _ := bot p _
  repr_inf_left u v := lower_mono p (C.repr_inf_left u.val.zone v.val.zone)
  repr_inf_right u v := lower_mono p (C.repr_inf_right u.val.zone v.val.zone)
  subset_repr_inf w u v hu hv := lower_mono p
    (C.subset_repr_inf w.val.zone u.val.zone v.val.zone (hu (selfMem p w)) (hv (selfMem p w)))
  repr_sup_left u v := lower_mono p (C.repr_sup_left u.val.zone v.val.zone)
  repr_sup_right u v := lower_mono p (C.repr_sup_right u.val.zone v.val.zone)
  repr_sup_le u v w hu hv := lower_mono p
    (C.repr_sup_le u.val.zone v.val.zone w.val.zone (hu (selfMem p u)) (hv (selfMem p v)))
  repr_bot A _ := lower_bot p A
  repr_image u f _ y := imageLaw p u f y
  repr_cut u f _ x := cutLaw p u f x
  repr_prod u v _ _ := ⟨fun hx => ⟨hx, botMem p v⟩, And.left⟩
  length_bot := p.length_bot
  length_mono u v hsub := p.length_mono u.property v.property (hsub (selfMem p u))
  rank_length := rankLaw p
  ext u v he := zone_ext p (he ▸ selfMem p u) (he.symm ▸ selfMem p v)

-- The pass map is the inclusion on tight cuts. Its values on other cuts
-- do not enter the three laws of the strict realization.
private noncomputable def pass (u : (p.onObj A).Sub) : Zone p A := by
  classical
  exact if hu : p.Tight u then ⟨u, hu⟩ else bot p A

private theorem pass_of_tight {u : (p.onObj A).Sub} (hu : p.Tight u) :
    pass p u = ⟨u, hu⟩ := by
  simp [pass, hu]

private noncomputable def strictModel : p.Strict where
  sigD := signature D
  K := model p
  wireMap A := A
  pass := pass p
  dim_pass := by
    intro A u hu
    change p.length (pass p u).val = p.length u
    rw [pass_of_tight p hu]
  pass_inf := by
    intro A u v hu hv
    change pass p (HX.Obj.Sub.infSub u v) = meet p (pass p u) (pass p v)
    rw [pass_of_tight p (p.tight_inf hu hv), pass_of_tight p hu, pass_of_tight p hv]
    rfl
  onto := by
    intro P A v
    change ∀ i, Zone p (A i) at v
    exact ⟨fun i => (v i).val, fun i => (v i).property, fun i => pass_of_tight p (v i).property⟩

end PlateRealization
open PlateRealization

theorem Conjectures.Bsd.InitL2PlateTheorem : (Conjectures.Bsd.ShaAvInitialL2V1.BlockPlateTheorem) := by
  intro D G k C h X p
  exact ⟨strictModel p⟩
