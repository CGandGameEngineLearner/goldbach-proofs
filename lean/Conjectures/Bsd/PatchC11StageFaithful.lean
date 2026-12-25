import Mathlib
import Conjectures.Bsd.ClosurePatchRadcomC09C13Faithful

/- In the exported interface wordRename ignores the bijection. The identity
and the transposition must therefore implement the same translation. The
covariance of Grid.B detects the difference already on the integer part of one coordinate. -/
namespace GridSwap

open Conjectures.Bsd Conjectures.Bsd.PatchC09C13Faithful
open Conjectures.Bsd.PatchC09C13Faithful.C11
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet

variable {C : Sheet}

theorem cancel {X : C.Ob} {g h : X.End} {f : C.Arr} (hf : f.On X X)
    (hi : f.Iso) (eq : Arr.comp f g.arr = Arr.comp f h.arr) : g = h := by
  apply Ob.Hom.ext
  apply Arr.ext (g.on.src.trans h.on.src.symm) (g.on.tgt.trans h.on.tgt.symm)
  intro x
  apply sub_eq_zero.mp
  apply Arr.mono_iff.mp hi.1
  · rw [hf.src]
    apply Cut.sub_mem
    · change g.arr.run x ∈ C.fiber X
      simpa only [g.on.tgt] using (C.tgt_rule g.arr.good x)
    · change h.arr.run x ∈ C.fiber X
      simpa only [h.on.tgt] using (C.tgt_rule h.arr.good x)
  · rw [map_sub, sub_eq_zero]
    exact congrArg (fun u : C.Arr => u.run x) eq

theorem live [C.Length] {X : C.Ob} (hr : X.rk = 1) : (0 : X.End) ≠ 1 := by
  intro e
  have h : X.full = ⊥ := by
    apply bot_unique
    intro x hx
    apply Cut.mem_bot.mpr
    have ee : (0 : C.El) = C.pr X x := congrArg (fun a : X.End => a.arr.run x) e
    exact (C.pr_self X hx).symm.trans ee.symm
  unfold Ob.rk at hr
  rw [h] at hr
  exact zero_ne_one ((Charge.zero (Length.toCharge (C := C))).symm.trans hr)

theorem square_rank [C.Tensor] [C.Length] [C.Rectangle] [C.ProductLength]
    {X : C.Ob} (hr : X.rk = 1) : (wordOb X Bool).rk = 1 := by
  have sq : wordOb X Bool = X * X := by
    simp [wordOb, finTen, List.map_const, List.prod_replicate, pow_two]
  rw [sq, Ob.rk, Rectangle.full_mul, ProductLength.len_mul (X := X) (Y := X) le_rfl le_rfl]
  change X.rk * X.rk = 1
  rw [hr, one_mul]

theorem shifts [C.Tensor] [C.Linear KB] {X : C.Ob} {α Λ Γ : Type} [AddCommGroup Γ]
    (g : WordGrid X α Λ Γ) (h : g.Valid) (a : Bool × α → Γ) :
    (g.word Bool).σ a = (g.word Bool).σ (fun v => a (!v.1, v.2)) := by
  let i := h.rename (Equiv.refl Bool)
  let j := h.rename (Equiv.swap false true)
  have e : (fun v : Bool × α => a (!v.1, v.2)) =
      fun v => a (Equiv.prodCongr (Equiv.swap false true) (Equiv.refl α) v) := by
    funext v
    obtain ⟨_ | _, _⟩ := v <;> rfl
  rw [e]
  exact cancel i.1 i.2.1 ((i.2.2.1 a).symm.trans (j.2.2.1 a))

theorem bad [C.Tensor] [C.Linear KB] [C.Length] [C.Rectangle] [C.ProductLength]
    {X : C.Ob} (hr : X.rk = 1) {α Λ : Type} (u : α) {r : ℕ} (v : Fin r)
    (g : WordGrid X α Λ (Fin r → ℝ)) (h : g.Valid) : False := by
  let R := g.word Bool
  let a : Bool × α → Fin r → ℝ := fun z _ => if z.1 then 0 else 1
  let b : Bool × α → Fin r → ℝ := fun z => a (!z.1, z.2)
  let f : (Bool → Λ) × (Bool × α → Fin r → ℝ) → KB :=
    fun w => (⌊w.2 (false,u) v⌋ : ℤ)
  have ha : (fun w => f (w.1, w.2 - a)) = f - 1 := by
    funext w
    simp [f, a, Int.floor_sub_one]
  have hb : (fun w => f (w.1, w.2 - b)) = f := by
    funext w
    simp [f, b, a]
  have hs : R.σ a = R.σ b := shifts g h a
  have A := R.σ_mul_B a f
  have B := R.σ_mul_B b f
  rw [ha, hs] at A
  rw [hb] at B
  have E := congrArg (fun z => z * R.σ (-b)) (A.symm.trans B)
  change R.B (f - 1) * R.σ b * R.σ (-b) = R.B f * R.σ b * R.σ (-b) at E
  rw [mul_assoc, mul_assoc, ← R.σ_add, add_neg_cancel, R.σ_zero, mul_one, mul_one,
    map_sub, map_one] at E
  exact live (square_rank hr) (sub_eq_self.mp E).symm

theorem impossible [C.Tensor] [C.Linear KB] [C.Length] [C.Complete] [C.Rectangle]
    [C.ProductLength] {β : SeedC10C13.Beta} {A : ℕ → StageA C}
    (h : StageA.ValidSeq β Filter.atTop A) : False := by
  obtain ⟨K, γ, ε, _, _, _, ok⟩ := h.valid
  have hv := (ok 0).2
  letI := (A 0).fintype
  exact bad (A 0).P.rk_total (Sum.inr ()) ⟨0,hv.lane.pos⟩ (A 0).grid hv.grid

end GridSwap

theorem Conjectures.Bsd.PatchC11StageFaithful : (
Conjectures.Bsd.PatchC09C13Faithful.C11.Stage
) := by
  constructor
  intro _ T _ G hG W V D _ _ _ _ _ _ Φ _ hs Uj _ J δ _ _ ι U _ L _ hl rig a β ha hb A hA
  exact (GridSwap.impossible hA).elim
