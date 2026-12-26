import Conjectures.Bsd.ClosureLowerWaveDV1

/-!
A small closed subcone containing a specified small family of points.
Only countably branching terms are needed for metric completeness.
We include witnesses to the density of capped points as generators
over each term, so tightness does not need a separate continuity lemma.
-/

noncomputable section

namespace CastingBoundary.Hull

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open Filter
open scoped unitInterval

inductive Term (ι : Type) : Type where
  | gen (i : ι)
  | origin
  | meet (a b : Term ι)
  | join (a b : Term ι)
  | move (a : Term ι) (s : ℝ)
  | scale (t : ℝ) (a : Term ι)
  | segment (a b : Term ι) (t : I)
  | bounded (a : Term ι) (ε : Set.Ioi (0 : ℝ))
  | limit (a : ℕ → Term ι)

variable {ι : Type} {X : Type*} [BTCone X] (g : ι → X)

theorem approx (x : X) (ε : Set.Ioi (0 : ℝ)) :
    ∃ y : X, Capped y ∧ dist x y < ε.val :=
  Metric.mem_closure_iff.mp (BT.tight x) ε.val ε.property

def eval : Term ι → X
  | .gen i => g i
  | .origin => 0
  | .meet a b => eval a ⊓ eval b
  | .join a b => eval a ⊔ eval b
  | .move a s => shift (eval a) s
  | .scale t a => dil t (eval a)
  | .segment a b t => chord (eval a) (eval b) t
  | .bounded a ε => (approx (eval a) ε).choose
  | .limit a => limUnder atTop (fun n => eval (a n))

def Carrier : Type := Shrink.{0} (Set.range (eval g))

def coding : Carrier g ≃ Set.range (eval g) := (equivShrink _).symm

variable {g}

def val (x : Carrier g) : X := (coding g x).val

theorem injective : Function.Injective (val (g := g)) :=
  Subtype.val_injective.comp (coding g).injective

def make (g : ι → X) (e : Term ι) : Carrier g :=
  (coding g).symm ⟨eval g e, e, rfl⟩

theorem val_make (e : Term ι) : val (make g e) = eval g e := by
  unfold make val
  rw [Equiv.apply_symm_apply]

def rep (x : Carrier g) := (coding g x).property.choose

theorem val_rep (x : Carrier g) : eval g (rep x) = val x :=
  (coding g x).property.choose_spec

theorem range_val (g : ι → X) : Set.range (val (g := g)) = Set.range (eval g) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨rep y, val_rep y⟩
  · rintro ⟨e, rfl⟩
    exact ⟨make g e, val_make e⟩

theorem closed (g : ι → X) : IsClosed (Set.range (val (g := g))) := by
  rw [range_val]
  apply IsSeqClosed.isClosed
  intro f x hf h
  choose e he using hf
  refine ⟨.limit e, ?_⟩
  rw [eval, show (fun n => eval g (e n)) = f from funext he]
  exact h.limUnder_eq

instance : MetricSpace (Carrier g) := MetricSpace.induced val injective inferInstance

theorem isometry (g : ι → X) : Isometry (val (g := g)) :=
  isometry_iff_dist_eq.mpr fun _ _ => rfl

instance : Zero (Carrier g) := ⟨make g .origin⟩
instance : Min (Carrier g) := ⟨fun a b => make g (.meet (rep a) (rep b))⟩
instance : Max (Carrier g) := ⟨fun a b => make g (.join (rep a) (rep b))⟩
instance : LE (Carrier g) := ⟨fun a b => val a ≤ val b⟩
instance : LT (Carrier g) := ⟨fun a b => val a < val b⟩
instance : Shift (Carrier g) := ⟨fun a s => make g (.move (rep a) s), rate X⟩
instance : Len (Carrier g) := ⟨fun a => len (val a)⟩
instance : Dil (Carrier g) := ⟨fun s a => make g (.scale s (rep a))⟩

theorem val_zero (g : ι → X) : val (0 : Carrier g) = 0 := by
  change val (make g .origin) = 0
  rw [val_make, eval]

theorem val_inf (x y : Carrier g) : val (x ⊓ y) = val x ⊓ val y := by
  change val (make g (.meet (rep x) (rep y))) = _
  rw [val_make, eval, val_rep, val_rep]

theorem val_sup (x y : Carrier g) : val (x ⊔ y) = val x ⊔ val y := by
  change val (make g (.join (rep x) (rep y))) = _
  rw [val_make, eval, val_rep, val_rep]

theorem val_shift (x : Carrier g) (s : ℝ) : val (shift x s) = shift (val x) s := by
  change val (make g (.move (rep x) s)) = _
  rw [val_make, eval, val_rep]

theorem val_dil (s : ℝ) (x : Carrier g) : val (dil s x) = dil s (val x) := by
  change val (make g (.scale s (rep x))) = _
  rw [val_make, eval, val_rep]

theorem len_val' (x : Carrier g) : len x = len (val x) := rfl

theorem dist_val (x y : Carrier g) : dist x y = dist (val x) (val y) := rfl

instance : Lattice (Carrier g) :=
  Function.Injective.lattice val injective (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl)
    val_sup val_inf

instance : Cat (Carrier g) where
  comparison := by
    constructor
    intro a b t
    refine ⟨make g (.segment (rep a) (rep b) t), fun z => ?_⟩
    rw [dist_val, val_make, eval, val_rep, val_rep]
    exact cn (val a) (val b) t (val z)
  complete := (completeSpace_iff_isComplete_range (isometry g).isUniformInducing).mpr
    (closed g).isComplete

end CastingBoundary.Hull
