
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Weil
import Mathlib.Data.Set.Finite.Lattice

/-! # Simultaneous descent through finite quotients -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

variable {ι M : Type*} {W : ι → Type*} [∀ i, Group (W i)] [Monoid M]
  {D : ∀ i, Weil (W i)}

structure Legs (D : ∀ i, Weil (W i)) (M : Type*) [Monoid M] where
  data : ∀ i, (D i).Datum M
  independent : Pairwise fun i j => ∀ x y, Commute ((data i).extend x) ((data j).extend y)
  finiteGeom : ∀ i, (Set.range (data i).geom).Finite
  finitePhase : ∀ i, (Set.range (data i).phase).Finite

variable [Fintype ι] [DecidableEq ι]
namespace Legs
variable (A : Legs D M)

def action : (∀ i, W i) →* M :=
  MonoidHom.noncommPiCoprod (fun i => (A.data i).extend) A.independent

@[simp] theorem single (i : ι) (x : W i) :
    A.action (Pi.mulSingle i x) = (A.data i).extend x :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

def phi (i : ι) := (A.data i).phase step

theorem partial_frob (i : ι) : A.action (Pi.mulSingle i (D i).frob) = A.phi i := by
  rw [single, Weil.frob, Weil.Datum.on_phase]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem commute_phi : Pairwise fun i j => Commute (A.phi i) (A.phi j) := by
  intro i j hij
  simpa [phi] using A.independent hij ((D i).lift step) ((D j).lift step)

omit [DecidableEq ι] in
theorem synchronized :
    A.action (fun i => (D i).frob) =
    Finset.univ.noncommProd A.phi (fun _ _ _ _ h => A.commute_phi h) := by
  unfold action
  rw [MonoidHom.noncommPiCoprod_apply]
  apply Finset.noncommProd_congr rfl
  intro i _
  exact (A.data i).on_phase step

theorem unique (r : (∀ i, W i) →* M)
    (geom : ∀ i (x : (D i).deg.ker), r (Pi.mulSingle i x.val) = (A.data i).geom x)
    (phase : ∀ i z, r (Pi.mulSingle i ((D i).lift z)) = (A.data i).phase z) :
    r = A.action := by
  apply MonoidHom.pi_ext
  intro i w
  rw [single]
  change r (MonoidHom.mulSingle W i w) = _
  conv_lhs => rw [← (D i).normal_form w, map_mul, map_mul]
  exact congrArg₂ (· * ·) (geom i _) (phase i _)

def restrict (D : ∀ i, Weil (W i)) (r : (∀ i, W i) →* M)
    (h : (Set.range r).Finite) : Legs D M where
  data i := Weil.Datum.read (D i) (r.comp (MonoidHom.mulSingle W i))
  independent := by
    intro i j hij x y
    simp only [Weil.Datum.extend_read, MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
    exact (Pi.mulSingle_commute hij x y).map r
  finiteGeom i := h.subset (by rintro _ ⟨x, rfl⟩; exact ⟨Pi.mulSingle i x.val, rfl⟩)
  finitePhase i := h.subset (by rintro _ ⟨z, rfl⟩; exact ⟨Pi.mulSingle i ((D i).lift z), rfl⟩)

@[simp] theorem action_restrict (D : ∀ i, Weil (W i)) (r : (∀ i, W i) →* M)
    (h : (Set.range r).Finite) : (restrict D r h).action = r := by
  symm
  exact (restrict D r h).unique r (fun _ _ => rfl) (fun _ _ => rfl)

omit [Fintype ι] [DecidableEq ι] in
theorem finite_leg (i : ι) : (Set.range (A.data i).extend).Finite :=
  (A.data i).finite_extend (A.finiteGeom i) (A.finitePhase i)

omit [DecidableEq ι] in
theorem finite_action : (Set.range A.action).Finite := by
  let R (i : ι) := Set.range (A.data i).extend
  have ft (i : ι) : Finite (R i) := A.finite_leg i
  let pick (y : ∀ i, R i) (i : ι) : W i := (y i).property.choose
  refine (Set.finite_range fun y => A.action (pick y)).subset ?_
  rintro _ ⟨w, rfl⟩
  let y : ∀ i, R i := fun i => ⟨_, ⟨w i, rfl⟩⟩
  refine ⟨y, ?_⟩
  change A.action (pick y) = A.action w
  unfold action
  rw [MonoidHom.noncommPiCoprod_apply, MonoidHom.noncommPiCoprod_apply]
  apply Finset.noncommProd_congr rfl
  intro i _
  exact (y i).property.choose_spec

theorem restrict_action : restrict D A.action A.finite_action = A := by
  have hd : (restrict D A.action A.finite_action).data = A.data := by
    funext i
    apply (Weil.Datum.equiv _ _).injective
    change (Weil.Datum.read _ _).extend = _
    rw [Weil.Datum.extend_read]
    exact MonoidHom.ext (A.single i)
  cases A
  unfold restrict at *
  congr

def correspondence (D : ∀ i, Weil (W i)) (M : Type*) [Monoid M] :
    Legs D M ≃ {r : (∀ i, W i) →* M // (Set.range r).Finite} where
  toFun a := ⟨a.action, a.finite_action⟩
  invFun r := restrict D r.val r.property
  left_inv a := a.restrict_action
  right_inv _ := Subtype.ext (action_restrict ..)

end Legs

/-- In particular the finite image condition gives a genuine finite group quotient
even when the target is only an endomorphism monoid. -/
theorem finite_quotient {H : Type*} [Group H] (r : H →* M) (h : (Set.range r).Finite) :
    Finite (H ⧸ r.ker) ∧ ∃ q : H ⧸ r.ker →* M, ∀ x : H, q x = r x := by
  let q := QuotientGroup.lift r.ker r le_rfl
  have inj : Function.Injective q := fun a b =>
    Quotient.inductionOn₂' a b fun x y (hxy : r x = r y) =>
      Quotient.sound' <| by
        rw [QuotientGroup.leftRel_apply, MonoidHom.mem_ker, map_mul, ← hxy, ← map_mul,
          inv_mul_cancel, map_one]
  have hi : Set.range q ⊆ Set.range r := by
    rintro _ ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | _ x => exact ⟨x, rfl⟩
  exact ⟨(Set.finite_range_iff inj).mp (h.subset hi),
    q, fun _ => rfl⟩

end LanglandsGaloisGeo.GOSDrinfeld
