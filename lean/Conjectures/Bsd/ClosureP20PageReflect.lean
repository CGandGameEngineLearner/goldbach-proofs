import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04Full3

/- Adapted from openai/math, BSD/RADCOM/C02/Book/Transport.lean and
   HeckeWeil/Information/Law.lean, Apache License 2.0, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2. Modified for the exported
   page structure, with a direct finite-fiber count for composition. -/
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.Information (Uniform)
namespace ReadLift
variable {A B C : Type}

lemma compose [Finite A] [Nonempty A] {f : A → B} {g : B → C}
    (hg : Uniform g) (hf : Uniform f) : Uniform (fun a => g (f a)) := by
  classical
  have hb : Nonempty B := Nonempty.map f inferInstance
  have fin : Finite B := by
    by_contra hc
    have : Infinite B := not_finite_iff_infinite.mp hc
    exact (Nat.card_pos (α := A)).ne (by simpa using hf (Classical.ofNonempty))
  let := Fintype.ofFinite B
  intro i
  let e : {a // g (f a) = i} ≃ (Σ b : {b // g b = i}, {a // f a = b.val}) :=
    { toFun := fun a => ⟨⟨f a.val, a.prop⟩, ⟨a.val, rfl⟩⟩
      invFun := fun b => ⟨b.2.val, (congrArg g b.2.prop).trans b.1.prop⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨b,h⟩,⟨a,ha⟩⟩
        dsimp at ha
        subst b
        rfl }
  have he : Nat.card {a // g (f a) = i} =
      ∑ b : {b // g b = i}, Nat.card {a // f a = b.val} := by
    let := Fintype.ofFinite A
    rw [Nat.card_congr e]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := B))
  rw [he, mul_right_comm, Finset.sum_mul]
  simp_rw [show ∀ b : B, Nat.card {a // f a = b} * Nat.card B = Nat.card A from hf]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_right_comm, hg i, mul_comm]

lemma uniform_fst (A B : Type*) : Uniform (fun x : A × B => x.1) := by
  intro i
  let e : {x : A × B // x.1 = i} ≃ B :=
    ⟨fun x => x.1.2, fun y => ⟨(i, y), rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, mul_comm]

lemma uniform_snd (A B : Type*) : Uniform (fun x : A × B => x.2) := by
  intro i
  let e : {x : A × B // x.2 = i} ≃ A :=
    ⟨fun x => x.1.1, fun y => ⟨(y, i), rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod]


end ReadLift
open ReadLift


theorem Conjectures.Bsd.ClosureP20PageReflect : (∀ (A X Y : Type) [Finite A] [Nonempty A] [Conjectures.Bsd.SeedC03.HeckeWeil.AR.BTCone X] [Conjectures.Bsd.SeedC03.HeckeWeil.AR.BTCone Y] (p : X → Prop) (q : Y → Prop) (P : Conjectures.Bsd.SeedC02.BookData.Page A Y q) (f : X → Y), f 0 = 0 → (∀ x y : X, dist (f x) (f y) = dist x y) → (∀ x y : X, Conjectures.Bsd.SeedC03.HeckeWeil.AR.displ (f x) (f y) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.displ x y) → (∀ y : Y, q y → ∃ x : X, p x ∧ f x = y) → ∃ Q : Conjectures.Bsd.SeedC02.BookData.Page A X p, ∀ (α : Type) (r : A → α), Conjectures.Bsd.SeedC03.HeckeWeil.Information.Uniform r → f (Q.read r) = P.read r) := by
  intro A X Y _ _ _ _ p q P f hz hd law ok
  have inj := (isometry_iff_dist_eq.mpr hd).injective
  have add := similarity_cadd (c := 1) hz (fun _ _ => by rw [hd, one_mul])
  classical
  let back (y : Y) : X := if h : q y then (ok y h).choose else 0
  have good {y} (h : q y) : p (back y) ∧ f (back y) = y := by
    simpa only [back, dite_eq_left h] using (ok y h).choose_spec
  have read {α : Type} {r : A → α} (hr : Uniform r) :
      f (back (P.read r)) = P.read r := (good (P.read_ok hr)).2
  exact ⟨{
    read r := back (P.read r)
    read_map hr e := congrArg _ (P.read_map hr e)
    read_joint {α β r s} h := by
      apply inj
      rw [read h, add, read (compose (uniform_fst _ _) h), read (compose (uniform_snd _ _) h)]
      exact P.read_joint h
    read_ok hr := (good (P.read_ok hr)).1
    displ_zero hr := by rw [← law, hz, read hr, P.displ_zero hr]
    opp hr := by
      obtain ⟨y,hy,hl,ha⟩ := P.opp hr
      refine ⟨back y, (good hy).1, ?_, ?_⟩
      · rw [← law, hz, (good hy).2, hl]
      · apply inj; rw [add, read hr, (good hy).2, ha, hz]
    displ_read hr hs := by rw [← law, ← hd, read hr, read hs, P.displ_read hr hs]
    dist_le_info hr hs := by
      rw [← hd, read hr, read hs]
      exact P.dist_le_info hr hs
  }, fun _ _ hr => read hr⟩
