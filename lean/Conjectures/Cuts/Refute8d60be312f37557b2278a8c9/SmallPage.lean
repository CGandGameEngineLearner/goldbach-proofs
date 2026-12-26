import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.HullCone

/-!
Universe reduction for a Page on a nonempty finite alphabet.
The relabeling and marginal arguments come from the verified
Conjectures.Bsd.ClosureBook2PageTransportTheory. Its two cones have the same
universe. Here the source of the projection is the small hull of the readings.
-/

noncomputable section

namespace CastingBoundary

open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.Information
open Conjectures.Bsd.SeedC02.BookData

variable {A : Type}

theorem relabel {α β : Type} {r : A → α} (h : Uniform r) (e : α ≃ β) :
    Uniform (fun a => e (r a)) := by
  intro j
  obtain ⟨i, rfl⟩ := e.surjective j
  have he : {a // e (r a) = e i} ≃ {a // r a = i} :=
    Equiv.subtypeEquivRight fun a => e.injective.eq_iff
  rw [Nat.card_congr he, ← Nat.card_congr e]
  exact h i
variable [Finite A] [Nonempty A]

theorem marginal {α β : Type} (r : A → α) (s : A → β)
    (h : Uniform (fun a => (r a, s a))) : Uniform r := by
  intro i
  let a₀ : A := Classical.arbitrary A
  have hb : Nat.card β ≠ 0 := by
    intro hzero
    have ha := h (r a₀, s a₀)
    rw [Nat.card_prod, hzero, mul_zero, mul_zero] at ha
    exact (Nat.card_pos (α := A)).ne' ha.symm
  let _ : Finite β := Nat.finite_of_card_ne_zero hb
  let _ : Fintype β := Fintype.ofFinite β
  let split : {a // r a = i} ≃ (Σ j : β, {a // (r a, s a) = (i, j)}) :=
    { toFun := fun a => ⟨s a.val, a.val, Prod.ext a.property rfl⟩
      invFun := fun b => ⟨b.2.val, congrArg Prod.fst b.2.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨j, a, ha⟩
        have hj : s a = j := congrArg Prod.snd ha
        subst j
        rfl }
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hb)
  rw [Nat.card_congr split, Nat.card_sigma, Nat.mul_assoc, ← Nat.card_prod,
    Finset.sum_mul]
  calc
    _ = ∑ _j : β, Nat.card A := Finset.sum_congr rfl fun j _ => h (i, j)
    _ = Nat.card A * Nat.card β := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, Nat.mul_comm]

omit [Finite A] [Nonempty A] in
theorem precompose {α : Type} {f : A → α} (hf : Uniform f) (e : Equiv.Perm A) :
    Uniform (f ∘ e) := by
  intro a
  have E : {x // (f ∘ e) x = a} ≃ {x // f x = a} :=
    e.subtypeEquiv (fun x => Iff.rfl)
  rw [Nat.card_congr E]
  exact hf a

theorem finite_target {α : Type} {r : A → α} (h : Uniform r) : Finite α := by
  apply Nat.finite_of_card_ne_zero
  intro hz
  have e := h (r (Classical.arbitrary A))
  rw [hz, mul_zero] at e
  exact (Nat.card_pos (α := A)).ne' e.symm

namespace Hull

variable {X : Type*} [BTCone X] {ok : X → Prop} (P : Page A X ok)

def opposite (x : X) : X :=
  Classical.epsilon fun y => displ 0 y = displ 0 x ∧ cadd x y = 0

omit [Finite A] [Nonempty A] in
theorem opposite_spec {α : Type} {r : A → α} (h : Uniform r) :
    displ 0 (opposite (P.read r)) = displ 0 (P.read r) ∧
      cadd (P.read r) (opposite (P.read r)) = 0 := by
  apply Classical.epsilon_spec (p := fun y => displ 0 y = displ 0 (P.read r) ∧ cadd (P.read r) y = 0)
  obtain ⟨y, _, hy, ha⟩ := P.opp h
  exact ⟨y, hy.trans (P.displ_zero h).symm, ha⟩

def generators : (Σ n : ℕ, A → Fin n) × Bool → X
  | (⟨_, r⟩, true) => P.read r
  | (⟨_, r⟩, false) => opposite (P.read r)

abbrev Model := Carrier (generators P)

theorem in_model {α : Type} {r : A → α} (h : Uniform r) :
    P.read r ∈ Set.range (val (g := generators P)) ∧
      opposite (P.read r) ∈ Set.range (val (g := generators P)) := by
  let _ := finite_target h
  let _ := Fintype.ofFinite α
  let e := Fintype.equivFin α
  let u : Σ n : ℕ, A → Fin n := ⟨_, fun a => e (r a)⟩
  rw [range_val]
  constructor
  · refine ⟨.gen (u, true), ?_⟩
    rw [eval]
    exact P.read_map h e
  · refine ⟨.gen (u, false), ?_⟩
    rw [eval]
    exact congrArg opposite (P.read_map h e)

def project (x : X) : Model P := Function.invFun val x

theorem project_read {α : Type} {r : A → α} (h : Uniform r) :
    val (project P (P.read r)) = P.read r :=
  Function.invFun_eq (in_model P h).1

def smallPage : Page A (Model P) (fun _ => True) where
  read r := project P (P.read r)
  read_map h e := congrArg (project P) (P.read_map h e)
  read_joint := by
    intro α β r s h
    have hr := marginal r s h
    have hs := marginal s r (relabel h (Equiv.prodComm α β))
    apply injective
    rw [project_read P h, val_cadd, project_read P hr, project_read P hs, P.read_joint h]
  read_ok _ := trivial
  displ_zero := by
    intro α r h
    rw [val_displ, val_zero, project_read P h, P.displ_zero h]
  opp := by
    intro α r h
    obtain ⟨y, hy⟩ := (in_model P h).2
    obtain ⟨hdispl, hadd⟩ := opposite_spec P h
    refine ⟨y, trivial, ?_, ?_⟩
    · rw [val_displ, val_zero, hy, hdispl, P.displ_zero h]
    · apply injective
      rw [val_cadd, project_read P h, hy, val_zero, hadd]
  displ_read := by
    intro α β r s hr hs
    rw [val_displ, dist_val, project_read P hr, project_read P hs]
    exact P.displ_read hr hs
  dist_le_info := by
    intro α _ r s hr hs
    rw [dist_val, project_read P hr, project_read P hs]
    exact P.dist_le_info hr hs

end Hull

end CastingBoundary
