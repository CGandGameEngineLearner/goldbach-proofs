import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspCommonAverage
import Conjectures.LanglandsBridges.Assembly.LiuV4.AutomorphicRep
namespace LiuGlobalTransfer.Parabolic
open Form
variable {A : Type} [Group A] {U : A → Prop}

theorem vanishesAdd (hu : CommonAverage U) {f g : A → ℂ}
    (hf : Vanishes f U) (hg : Vanishes g U) : Vanishes (f+g) U := by
  classical
  intro x
  obtain ⟨S,hs,us,fs⟩ := hf x
  obtain ⟨R,hr,ur,gr⟩ := hg x
  obtain ⟨T,ht,ut,mt⟩ := hu.2 (S ∪ R) (fun a h =>
    (Finset.mem_union.mp h).elim (us a) (ur a))
  refine ⟨T,ht,ut,?_⟩
  intro z hz
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  rw [enlarge hu f x S T hs fs ut (fun a h => mt a (Finset.mem_union_left _ h)) z hz,
      enlarge hu g x R T hr gr ut (fun a h => mt a (Finset.mem_union_right _ h)) z hz,add_zero]

theorem vanishesCyclic (hu : CommonAverage U) {f : A → ℂ} (hf : Vanishes f U)
    {g : A → ℂ} (hg : g ∈ cyclic f) : Vanishes g U := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    intro x
    obtain ⟨S,hs,us,fs⟩ := hf (x*a)
    refine ⟨S,hs,us,?_⟩
    intro z hz
    change (∑ t ∈ S, f (t*z*x*a))=0
    simp only [mul_assoc] at fs ⊢
    exact fs z hz
  | zero =>
    intro x
    obtain ⟨S,hs,us,_⟩ := hf x
    exact ⟨S,hs,us,fun _ _ => by simp⟩
  | add _ _ _ _ h k => exact vanishesAdd hu h k
  | smul a y _ h =>
    intro x
    obtain ⟨S,hs,us,fs⟩ := h x
    refine ⟨S,hs,us,?_⟩
    intro z hz
    simp only [Pi.smul_apply,← Finset.smul_sum,fs z hz,smul_zero]
#print axioms vanishesCyclic
end LiuGlobalTransfer.Parabolic
