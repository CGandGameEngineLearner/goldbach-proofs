import Conjectures.LanglandsBridges.Assembly.LiuV4.TargetFrame
namespace LiuGlobalTransfer.Target
open RPar RPar.Roots TcV
set_option maxHeartbeats 8000000
variable {n r : ℕ} {B : Type} [Field B] [IsAlgClosed B]
    {G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ} {w : Fin n → X r} {D : Finset (X r × X r)}
theorem gram (H : Shape G w D) {a b : X r} (hd : (a,b) ∈ D) (c : X r) :
    2 * (∑ i, pair (w i) c * pair (w i) b) = (∑ i, pair (w i) b ^ 2) * pair a c := by
  have t := SatakeData.model.gram_identity (G:=G) (w:=w) (D:=D) H c hd
  rw [SatakeData.pairing_dualHeight] at t
  exact t

theorem equalFromGram (hw : Span w) {b c : X r}
    (t : 2 * (∑ i, pair (w i) c * pair (w i) b) = (∑ i, pair (w i) b ^ 2) * 2)
    (s : 2 * (∑ i, pair (w i) b * pair (w i) c) = (∑ i, pair (w i) c ^ 2) * 2) : b=c := by
  have eq : ∑ i, (pair (w i) b - pair (w i) c)^2 = 0 := by
    calc
      _ = (∑ i, pair (w i) b ^ 2) + (∑ i, pair (w i) c ^ 2) -
          (∑ i, pair (w i) b * pair (w i) c) - (∑ i, pair (w i) c * pair (w i) b) := by
        rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by omega
  apply hw.sep
  intro i
  rw [pair_comm b,pair_comm c]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (pair (w j) b - pair (w j) c))).mp eq i (Finset.mem_univ _)))

theorem coroot (H : Shape G w D) (α β : Autom r) (s : Equiv.Perm (Fin n))
    (dual : ∀ x y, pair (α x) (β y) = pair x y) (wt : ∀ i,α (w i) = w (s i))
    {a b c : X r} (hd : (a,b) ∈ D) (he : (α a,c) ∈ D) : β b = c := by
  have h2 : Two D := (RootS.model_data (G:=G) (w:=w) (D:=D) H).1
  have z (i) (v) : pair (w (s i)) (β v) = pair (w i) v := by rw [← wt,dual]
  apply equalFromGram (w:=w) H.2.2.2.1
  · have t := gram H hd (β.symm c)
    have q : pair a (β.symm c) = 2 := by
      rw [←dual,LinearEquiv.apply_symm_apply]
      exact h2 _ he
    rw [q] at t
    rw [← Equiv.sum_comp s (fun i => pair (w i) c * pair (w i) (β b)),
        ← Equiv.sum_comp s (fun i => pair (w i) (β b)^2)]
    have cc (i) : pair (w (s i)) c = pair (w i) (β.symm c) := by
      simpa using z i (β.symm c)
    simp only [cc,z]
    exact t
  · have t := gram H he (β b)
    rw [dual,show pair a b=2 from h2 _ hd] at t
    exact t
#print axioms coroot
end LiuGlobalTransfer.Target
