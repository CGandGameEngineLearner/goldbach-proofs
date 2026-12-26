import Conjectures.Bsd.ClosureLowerWaveDV1

/- The frozen rev field admits every endomap of BookStage. The scaling
   side condition only constrains the object type. Both operations can
   independently erase the admissibility predicate. -/

namespace CastingBoundary

open Conjectures.Bsd.LowerWaveDV1
open Conjectures.Bsd.SeedC02.BookData
open Conjectures.Bsd.SeedC03.HeckeWeil.Information

noncomputable def eraseOk (T : BookStage) : BookStage :=
  { T with ok := fun _ => False }

noncomputable def eraseOps : CastingOps where
  rev := eraseOk
  scaled _ := eraseOk
  scale_pos_compat _ _ _ := rfl

theorem constant_uniform (A : Type) : Uniform (fun _ : A => ()) := by
  rintro ⟨⟩
  let e : {a : A // (fun _ : A => ()) a = ()} ≃ A :=
    ⟨Subtype.val, fun a => ⟨a, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e]
  simp

theorem erased_not_paged (T : BookStage) : ¬ Paged (eraseOk T) := by
  rintro ⟨b⟩
  letI := (eraseOk T).btc ((eraseOk T).powReg b.bit 0)
  exact (b.page 0).read_ok (constant_uniform (Wire 0))

theorem rev_obstruction (h : BookCastingTheory) (T : BookStage) : ¬ Paged T :=
  fun hp => erased_not_paged T (@BookCastingTheory.rev h eraseOps T hp)

theorem scaled_obstruction (h : BookCastingTheory) (T : BookStage) : ¬ Paged T :=
  fun hp => erased_not_paged T (@BookCastingTheory.scaled h eraseOps T hp 1 zero_lt_one)

theorem casting_iff : BookCastingTheory ↔ ∀ T : BookStage, ¬ Paged T := by
  refine ⟨rev_obstruction, fun noPages => ?_⟩
  constructor
  · intro ops T hp
    exact (noPages T hp).elim
  · intro ops T hp c hc
    exact (noPages T hp).elim
  · intro T hp W hW supply
    exact (noPages T hp).elim

end CastingBoundary
