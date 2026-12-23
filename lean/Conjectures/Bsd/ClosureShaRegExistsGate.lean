import Mathlib
import Conjectures.Bsd.ClosureShaSeed01

open OAI.NumberTheory.ShaFiniteness

theorem Conjectures.Bsd.ClosureShaRegExistsGate : (∀ {α : Type*} (q : OAI.NumberTheory.ShaFiniteness.Reg α) {g : OAI.NumberTheory.ShaFiniteness.Gate}, g.On (q.bits : Set ℕ) → ∃ p : Equiv.Perm α, q.gate p = g) := by
  intro α q g hg
  let w₀ : TapeBits := fun _ => false
  let f : α → α := fun a => q (g (q.put w₀ a))
  have read (w : TapeBits) : f (q w) = q (g w) := by
    apply congrArg q.code
    funext i
    apply hg.agree _ i i.prop
    intro j hj
    change q.put w₀ (q.code (fun u => w u)) j = w j
    simp [Reg.put, show j ∈ q.bits from hj]
  have sur : Function.Surjective f := by
    intro a
    refine ⟨q (g.perm.symm (q.put w₀ a)), ?_⟩
    rw [read, g.perm.apply_symm_apply]
    apply q.code.eq_symm_apply.mp
    funext i
    exact dite_eq_left i.prop
  letI : Finite α := Finite.of_equiv _ q.code
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp sur)
  refine ⟨e, ?_⟩
  have extg {x y : Gate} (h : ∀ w, x w = y w) : x = y := by
    cases x; cases y; congr; exact Equiv.ext h
  apply extg
  intro w
  change q.put w (f (q w)) = g w
  rw [read]
  funext i
  by_cases hi : i ∈ q.bits
  · change q.put w (q.code (fun u => g w u)) i = g w i
    simp [Reg.put, hi]
  · rw [hg.out w hi]
    exact dite_eq_right hi
