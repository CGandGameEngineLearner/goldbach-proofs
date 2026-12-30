import DualDot135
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

def sumElement (D : BasedDual G B r) (s : Finset (Weight r)) :=
  D.target.t (coEval (dualDot D (∑ x ∈ s, x)) rotation)

theorem sum_root_commute (hu : RootMap D.target (neutral B) b u)
    (hz : rootDot D (∑ x ∈ s, x) b = 0) (z : ℂ) :
    Commute (sumElement D s) (u z) := by
  have h := hu.2.2.2.2.2.2 (coEval (dualDot D (∑ x ∈ s, x)) rotation) z
  rw [eval_pair,dualDot_pairing,hz,zpow_zero,Units.val_one,one_mul] at h
  exact mul_inv_eq_iff_eq_mul.mp h

include hs hn in
theorem sum_central (x : GLPoints m ℂ) (hx : x ∈ leviGroup K) :
    Commute (sumElement D s) x := by
  change asGL m x ∈ K.frame.J at hx
  rw [K.generated] at hx
  obtain ⟨y,hy,he⟩ := hx
  have ey : y = x := (asGL m).injective he
  subst x
  clear he
  induction hy using Subgroup.closure_induction with
  | one => exact Commute.one_right _
  | mul _ _ _ _ h k => exact h.mul_right k
  | inv _ _ h => exact h.inv_right
  | mem g h =>
    rcases h with ⟨t,rfl⟩|⟨a,b,f,z,h₁,h₂,h₃,hf,rfl⟩
    · exact (Commute.all _ _).map D.target.t
    have pos (u) (h : RootMap D.target (neutral B) b u) :=
      levi_root_mem K a b h₁ h₂ h₃ u (Or.inl h)
    have neg (u) (h : RootMap D.target (neutral B) (-b) u) :=
      levi_root_mem K a b h₁ h₂ h₃ u (Or.inr h)
    rcases hf with h|h
    · exact sum_root_commute h (paired_sum_zero hs (levi_le K) hn h pos neg) z
    exact sum_root_commute h (paired_sum_zero hs (levi_le K) hn h neg (by rwa [neg_neg])) z

#print axioms sum_central
