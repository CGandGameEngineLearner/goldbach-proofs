import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Near
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildSpec
import Conjectures.CenterManuscripts.FieldDivisionGeometry

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts WeierstrassCurve
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K)
variable {H V : Type} [Field H] [Field V] [Algebra K H] [Algebra K V]
abbrev Pts (H : Type) [Field H] [Algebra K H] := (E.toAffine.baseChange H).Point
variable [DecidableEq H] [DecidableEq V]
abbrev embed (ι : H →ₐ[K] V) : Pts E H →+ Pts E V := Affine.Point.map (W':=E.toAffine) ι
abbrev GalH (K H : Type) [Field K] [Field H] [Algebra K H] := H ≃ₐ[K] H
abbrev Action (σ : GalH K H) := embed E σ.toAlgHom
abbrev Tors (H : Type) [Field H] [Algebra K H] [DecidableEq H] (q : ℕ) :=
    (q • AddMonoidHom.id (Pts E H)).ker
abbrev Cand (H : Type) [Field H] [Algebra K H] [DecidableEq H] (q : ℕ) := GalH K H → Tors E H q
def coc {q : ℕ} (c : Cand E H q) := ∀ σ τ, (c (σ * τ)).val =
  (c σ).val + Action E σ (c τ).val
def equiv (m : ℕ) (c b : Cand E H (2*m)) := ∃ t : Tors E H (2*m), m • t.val = 0 ∧
  ∀ σ, 2 • (c σ).val - 2 • (b σ).val = Action E σ t.val - t.val
def InBox (R : H → Prop) (A : Rows H) := ∀ i j, R (A i j)
def trial {q : ℕ} (c : Cand E H q) (r : ℕ) (R : H → Prop) :=
  ∃ A : Rows H, InBox R A ∧ Frame (probe r) (E.baseChange H) A ∧
    ∀ (σ : GalH K H) (t : Tors E H q),
    ∃ Z : Rows H, InBox R Z ∧ Frame (probe r) (E.baseChange H) Z ∧
      Bridge (probe r) (E.baseChange H) A (row t.val) Z ∧
      Bridge (probe r) (E.baseChange H) Z (row ((c σ).val - t.val)) (move σ A)

lemma row_embed (ι : H →ₐ[K] V) (P : Pts E H) :
    row (embed E ι P) = ι ∘ row P := by
  cases P with
  | zero =>
    change row (embed E ι 0) = _
    rw [map_zero]
    change (![0,1,0] : Vec V) = ι ∘ ![0,1,0]
    funext i;fin_cases i <;> simp
  | some x y h => rw [embed,Affine.Point.map_some];funext i;fin_cases i <;> simp [row]

lemma map_base (ι : H →ₐ[K] V) :
    (E.baseChange H).toProjective.map ι.toRingHom = E.baseChange V := by
  unfold Projective.map toProjective
  ext <;> simp [WeierstrassCurve.baseChange]

lemma move_pt (σ : GalH K H) {v : Vec H} (hv : (E.baseChange H).toProjective.Nonsingular v) :
    (E.baseChange H).toProjective.Nonsingular (σ ∘ v) ∧
    pt (E.baseChange H) (σ ∘ v) = Action E σ (pt (E.baseChange H) v) := by
  have t := ((E.baseChange H).toProjective.map_nonsingular (f:=σ.toAlgHom.toRingHom)
    σ.injective v).mpr hv
  rw [map_base] at t
  refine ⟨t,?_⟩
  have he : σ ∘ v ≈ row (Action E σ (pt (E.baseChange H) v)) := by
    rw [Action,row_embed]
    obtain ⟨u,hu⟩ := repr_eq hv
    refine ⟨Units.map σ.toMonoidHom u,?_⟩
    funext i
    change σ u.val * σ (row (pt (E.baseChange H) v) i) = σ (v i)
    rw [← map_mul,← show u.val * row (pt (E.baseChange H) v) i = v i from congrFun hu i]
  exact (Point.toAffine_of_equiv he).trans (rep _)

lemma real_test [NumberField H] {q : ℕ} {c : Cand E H q} (P : Pts E H)
    (hc : ∀ σ, (c σ).val = Action E σ P - P) {r : ℕ} {R : H → Prop}
    (cover : ∀ x : H, IsIntegral ℤ x → ∃ y, R y ∧ Close (modulus r:H) y x) :
    trial E c r R := by
  have lift (Q : Pts E H) : ∃ A B : Rows H, InBox R A ∧ Near r A B ∧
      system (E.baseChange H) Q B := by
    obtain ⟨B,hB⟩ := project Q
    choose A ha hb using fun i j => cover _ (hB.1 i j)
    exact ⟨A,B,ha,hb,hB⟩
  obtain ⟨A,B,ha,hab,hb⟩ := lift P
  refine ⟨A,ha,close_frame hab (frame_of_system _ hb),fun σ t => ?_⟩
  obtain ⟨Z,D,hz,hzd,hd⟩ := lift (P+t.val)
  refine ⟨Z,hz,close_frame hzd (frame_of_system _ hd),
    close_bridge hab hzd (bridge_of_sum _ hb.2.2 hd.2.2 rfl),
    close_bridge hzd (hab.map σ.toAlgHom.toRingHom) ?_⟩
  have hσ (i) : ∃ x : H, move σ B i = x • row (Action E σ P) := by
    obtain ⟨x,hx⟩ := hb.2.2 i
    refine ⟨σ x,?_⟩
    rw [Action,row_embed]
    funext j
    simp [move,hx]
  exact bridge_of_sum _ hd.2.2 hσ (by rw [hc];abel)
end Witness
end
end PRank
