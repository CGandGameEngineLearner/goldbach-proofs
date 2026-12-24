import Conjectures.Bsd.ClosureDotPort03.DOT3_R546_Compatible
import Conjectures.Goldbach.BsdClosureExportTowerV2
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower AG AG.Space CategoryTheory Filter
variable {K : Type} [Field K] {X : Space K} [Space.Group (X := X)]
def frameTest_R547 (q : ℕ → X (LR.self K)) (L : ℕ → Line X) (x : K) : Prop :=
  ∀ᶠ d in divFilter, ∃ s, (L d).Rigid 0 s ∧ s (q d) = x
theorem frame_character_congr_R547 {q : ℕ → X (LR.self K)}
    {f : (ℕ → Line X) →+ Additive Kˣ}
    (hf : ∀ L x, frameTest_R547 q L x → ((f L).toMul : K) = x)
    {L M : ℕ → Line X} (e : L =ᶠ[divFilter] M) : f L = f M := by
  rw [← sub_eq_zero,← map_sub]
  apply Additive.toMul.injective
  apply Units.ext
  change (↑((f (L-M)).toMul) : K) = 1
  apply hf
  refine e.mono fun d hd => ?_
  change ∃ s, ((L-M) d).Rigid 0 s ∧ s (q d) = 1
  rw [Pi.sub_apply,hd,sub_self]
  exact ⟨1,Line.Rigid.one,rfl⟩
def frameTrans_R547 (d : ℕ) (L : Line X) (m : ℕ) : Line X := L.pull ((m/d) • 𝟙 X)
theorem frameTrans_compat_R547 {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (L : Line X) :
    frameTrans_R547 d L =ᶠ[divFilter] frameTrans_R547 (d*n) (L.pull (n • 𝟙 X)) := by
  refine (divFilter.eventually_dvd (Nat.mul_pos hd hn)).mono ?_
  rintro _ ⟨k,rfl⟩
  unfold frameTrans_R547
  rw [← Line.pull_comp,Nat.mul_div_cancel_left _ (Nat.mul_pos hd hn),mul_assoc,Nat.mul_div_cancel_left _ hd]
  apply congrArg (fun u : X ⟶ X => L.pull u)
  apply Hom.ext
  intro R x
  change (n*k) • x = n • (k • x)
  exact mul_smul n k x
end Dot3Private
