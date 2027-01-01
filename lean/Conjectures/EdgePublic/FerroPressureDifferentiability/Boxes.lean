import Conjectures.EdgePublic.FerroPressureDifferentiability.Core

noncomputable section
namespace FTOD.Press
open Equiv Finset Filter Axis EndWindow
open scoped Classical Topology

variable {r l : ℕ} {β h : ℝ}

def copies {J : Type} [Fintype J] [DecidableEq J] (r : ℕ)
    (e : (J × X r) × Fin 3) : Perm (J × X r) :=
  swap e.1 (e.1.1, FSM.tip (e.1.2,e.2))

private lemma copies_equiv {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (r : ℕ) (e : J ≃ K) (β h : ℝ) :
    FSM.totf (copies (J := K) r) (β/2) (weight h) =
      FSM.totf (copies (J := J) r) (β/2) (weight h) := by
  let f := e.prodCongr (Equiv.refl (X r))
  rw [totf_equiv f (f.prodCongr (Equiv.refl (Fin 3))) (copies r) _ (by
    intro x
    unfold copies
    rw [permCongr_swap]
    rfl)]
  simp only [weight_permCongr]

private lemma copies_option {J : Type} [Fintype J] [DecidableEq J]
    (r : ℕ) (β h : ℝ) :
    FSM.totf (copies (J := Option J) r) (β/2) (weight h) =
      part r β h * FSM.totf (copies (J := J) r) (β/2) (weight h) := by
  let f : X r ⊕ J × X r ≃ Option J × X r := optionProdEquiv.symm
  let g (e : (J × X r) × Fin 3) := (e.1.1,FSM.tip (e.1.2,e.2))
  have hh : copies (J := Option J) r = seam f FSM.tip g := by
    funext e
    obtain ⟨⟨_|j,x⟩,i⟩ := e
    · exact (seam_left f FSM.tip g x i).symm
    · exact (seam_right f FSM.tip g (j,x) i).symm
  obtain ⟨j,hj⟩ := seam_letters f FSM.tip g
  rw [hh,totf_equiv f j _ _ hj]
  exact totf_disjoint (tau r) (copies r) (β/2) (weight h) (weight h)
    (fun w => weight h (f.permCongr w))
    (fun u v => (weight_permCongr _ f _).trans (weight_sumCongr _ u v))

theorem copies_part (r : ℕ) (β h : ℝ) (J : Type) [Fintype J] [DecidableEq J] :
    FSM.totf (copies (J := J) r) (β/2) (weight h) =
      part r β h ^ Fintype.card J := by
  suffices hh : ∀ (A : Type) [Fintype A] [DecidableEq A],
      FSM.totf (copies (J := A) r) (β/2) (weight h) =
      part r β h ^ Fintype.card A from hh J
  intro A inst
  refine Fintype.induction_empty_option (P := fun B => ∀ [DecidableEq B],
    FSM.totf (copies (J := B) r) (β/2) (weight h) =
      part r β h ^ Fintype.card B) ?_ ?_ ?_ A
  · intro U W instW e ih _
    let inU : Fintype U := Fintype.ofEquiv W e.symm
    rw [copies_equiv r e,ih,Fintype.card_congr e]
  · intro _
    rw [FSM.totf,tsum_eq_single 0]
    · simp [weight]
    intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp
  · intro U _ ih d
    let inU : DecidableEq U := Classical.typeDecidableEq U
    rw [Fintype.card_option,pow_succ']
    have hdec : d = @Option.instDecidableEq U inU := Subsingleton.elim _ _
    subst d
    exact (copies_option (J:=U) r β h).trans (congrArg (part r β h * ·) (ih))

def atlas (hr : r+3 ∣ l+3) : ↥(grid r l) × X r ≃ X l :=
  Equiv.ofBijective (fun z => coord z.2 + z.1.val) (by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      obtain ⟨h₁,h₂⟩ := grid_unique hr i.property j.property (u:=x) (v:=y) h
      exact Prod.ext (Subtype.ext h₂) h₁
    · intro z
      have h : z ∈ (grid r l).biUnion (slide (boxSites r l)) := by rw [grid_cover];simp
      obtain ⟨x,hx,hy⟩ := mem_biUnion.mp h
      obtain ⟨u,hu⟩ := slide_box_mem.mp hy
      exact ⟨(⟨x,hx⟩,u),hu⟩)

def seamSet (r l : ℕ) : Finset (X l × Fin 3) :=
  (grid r l ×ˢ upperEdges r).image fun z => (coord z.2.1 + z.1,z.2.2)

def layer (hr : r+3 ∣ l+3) (p : X l × Fin 3) :=
  let y := (atlas hr).symm p.1
  swap p.1 (atlas hr (y.1,FSM.tip (y.2,p.2)))

theorem layer_part (hr : r+3 ∣ l+3) (β h : ℝ) :
    FSM.totf (layer hr) (β/2) (weight h) = part r β h ^ (grid r l).card := by
  rw [totf_equiv (atlas hr) ((atlas hr).prodCongr (Equiv.refl (Fin 3))) (copies r) _ (by
    rintro ⟨y,i⟩
    change layer hr (atlas hr y,i) = _
    simp only [layer,copies,Equiv.symm_apply_apply,permCongr_swap])]
  simp only [weight_permCongr,copies_part,Fintype.card_coe]

theorem layer_agree (hr : r+3 ∣ l+3) (p : X l × Fin 3) (hp : p ∉ seamSet r l) :
    tau l p = layer hr p := by
  obtain ⟨x,i⟩ := p
  obtain ⟨⟨j,u⟩,rfl⟩ := (atlas hr).surjective x
  have hu : (u,i) ∉ upperEdges r :=
    fun hh => hp (mem_image.mpr ⟨(j.val,u,i),mem_product.mpr ⟨j.property,hh⟩,rfl⟩)
  simp only [layer,tau,FSM.tau,Equiv.symm_apply_apply]
  congr 1
  change FSM.tip (coord u + j.val,i) = (coord (FSM.tip (u,i)) : X l) + j.val
  rw [← tip_coord l u i hu]
  funext k
  simp only [FSM.tip,Pi.add_apply]
  ring

end FTOD.Press
