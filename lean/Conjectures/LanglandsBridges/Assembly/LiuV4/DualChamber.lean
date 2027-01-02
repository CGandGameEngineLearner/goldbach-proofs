import Conjectures.LanglandsBridges.Assembly.LiuV4.DualModels
namespace LiuGlobalTransfer.Dual
open PinnedJet PinBundle PinHeight PinPair
variable {k Γ : Type} [Field k] [Group Γ] {n r : ℕ}
  {G : Subgroup (M k n)ˣ} {w : Fin n → Xr r}
  {D : Finset (Xr r × Xr r)} {h : Xr r}
noncomputable def dualHeight (D : Finset (Xr r × Xr r)) (h : Xr r) :=
  heightVec (gram (D.image Prod.swap) h)

theorem dualChamber [IsAlgClosed k] (m : Model G w (D.image Prod.swap))
    (reg : ∀ d ∈ D, PinCheck.dot d.1 h ≠ 0) :
    (∀ d ∈ D.image Prod.swap, PinCheck.dot d.1 (dualHeight D h) ≠ 0) ∧
    (chosen (D.image Prod.swap) (dualHeight D h)).image Prod.fst = (chosen D h).image Prod.snd := by
  classical
  have hr : ∀ d ∈ D.image Prod.swap, PinCheck.dot d.1 (dualHeight D h) ≠ 0 := by
    rintro ⟨x,y⟩ hx
    rw [dualHeight,dot_height]
    apply (gram_sign m hx h).2.mpr
    have hy : (y,x) ∈ D := by simpa using hx
    exact reg _ hy
  obtain ⟨T,ht⟩ := PinLines.torus m
  have eq : height (dualHeight D h) = gram (D.image Prod.swap) h := by
    apply AddMonoidHom.ext
    intro x
    exact dot_height _ x
  refine ⟨hr,?_⟩
  ext x
  rw [PinExtreme.primary_iff m ht _ hr,PinExtreme.dual_iff m ht h reg,eq]

theorem dualInvariant (α β : Γ →* LAut r)
    (pair : ∀ g x y, PinCheck.dot (α g x) (β g y) = PinCheck.dot x y)
    (fixed : ∀ g, β g h = h)
    (st : ∀ g, ∀ d ∈ D, (α g d.1,β g d.2) ∈ D)
    (g : Γ) (x : Xr r) :
    PinCheck.dot (β g x) (dualHeight D h) = PinCheck.dot x (dualHeight D h) := by
  classical
  have comm (x y : Xr r) : PinCheck.dot x y = PinCheck.dot y x :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have perm (a : Γ) : ∀ d ∈ D.image Prod.swap, (β a d.1,α a d.2) ∈ D.image Prod.swap := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨_,st a z hz,rfl⟩
  rw [dualHeight,dot_height,dot_height]
  symm
  change (∑ d ∈ D.image Prod.swap, PinCheck.dot x d.2 * PinCheck.dot h d.2) =
    ∑ d ∈ D.image Prod.swap, PinCheck.dot (β g x) d.2 * PinCheck.dot h d.2
  refine Finset.sum_nbij' (fun d => (β g d.1,α g d.2)) (fun d => (β g⁻¹ d.1,α g⁻¹ d.2))
    (perm g) (perm g⁻¹) (by intros;simp) (by intros;simp) ?_
  intro d hd
  have he := pair g d.2 h
  rw [fixed] at he
  dsimp only
  rw [comm (β g x),pair,comm h (α g d.2),he,comm x,comm h]
#print axioms dualChamber
#print axioms dualInvariant
end LiuGlobalTransfer.Dual
