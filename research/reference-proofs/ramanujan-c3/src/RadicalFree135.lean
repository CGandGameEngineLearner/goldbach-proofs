import Rootless135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {L U : Subgroup (GLPoints m ℂ)} {s : Finset (Weight r)}
  (hs : ∀ x, x ∈ s ↔ Positive D.target U x)
variable {v₀ : Ramanujan.Place F} {C : PinnedAction D} {p : PlaceLift v₀}
    {S : StandardLevi (G.group.localPoints v₀) r} (K : DualLeviAt C p S)

  (hn : NormalIn U (leviGroup K))

open MvPolynomial
theorem bot_closed : ZClosed (⊥ : Subgroup (GLPoints m ℂ)) := by
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply Units.ext
  ext i j
  have e := hx (X (true,i,j) - MvPolynomial.C ((1 : Square m) i j)) (by
    intro y hy
    rw [Subgroup.mem_bot.mp hy]
    simp [entriesInv])
  simpa [entriesInv,sub_eq_zero] using e

theorem levi_radical_free : LeviRadicalFree K := by
  intro U hc hi hn hu
  apply le_bot_iff.mp
  apply subgroup_of_lie U ⊥ hc hi bot_closed bot_le
  intro Y hy
  have hl := hn.1.trans (levi_le K)
  have ht (t) := hn.2 _ ((leviTorus K).inside ⟨t,rfl⟩)
  have hg := rootless_fixed (T := D.target) hc hl ht (radical_no_root K hn hc hu) hy
  rw [fixed_uni_zero hc hl hu hy hg]
  exact Submodule.zero_mem _

theorem dual_levi_radical : DualLeviRadicalGoal := by
  intro F _ n m r v G B D C p S K
  exact levi_radical_free K

#print axioms dual_levi_radical
