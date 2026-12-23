import Mathlib
import Conjectures.Bsd.ClosureShaSeed01

open OAI.NumberTheory.ShaFiniteness Filter

theorem Conjectures.Bsd.ClosureShaProbGateInvariant : (∀ (p : OAI.NumberTheory.ShaFiniteness.TapeBits → Prop) (g : OAI.NumberTheory.ShaFiniteness.Gate), OAI.NumberTheory.ShaFiniteness.prob (fun w => p (g w)) = OAI.NumberTheory.ShaFiniteness.prob p) := by
  intro p g
  classical
  obtain ⟨S, hS⟩ := g.finite
  unfold prob
  apply congrArg lim
  apply Filter.map_congr
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop S] with I hI
  -- On any finite window containing the support, the gate permutes the
  -- configurations extended by false outside that window.
  let f : (I → Bool) → I → Bool := fun x i => g (truncBits x) i
  have act (x : I → Bool) : truncBits (f x) = g (truncBits x) := by
    funext i
    by_cases hi : i ∈ I
    · simp [truncBits, hi, f]
    · rw [hS.out _ (show i ∉ (S : Set ℕ) from fun h => hi (hI h))]
      simp [truncBits, hi]
  have hf : Function.Injective f := by
    intro x y h
    have e := g.perm.injective ((act x).symm.trans ((congrArg truncBits h).trans (act y)))
    funext i
    simpa [truncBits, i.prop] using congrFun e i.val
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have cardEq : Nat.card {x : I → Bool // p (g (truncBits x))} =
      Nat.card {x : I → Bool // p (truncBits x)} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e (fun x => ?_)
    change p (g (truncBits x)) ↔ p (truncBits (f x))
    rw [act]
  unfold frac
  rw [cardEq]
