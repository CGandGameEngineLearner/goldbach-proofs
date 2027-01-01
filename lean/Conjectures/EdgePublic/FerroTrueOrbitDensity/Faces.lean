import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic

noncomputable section
namespace FTOD
open Finset
open scoped Classical

variable {r l : ℕ}

def coord (x : X r) : X l := fun i => ((x i).val : ZMod (l+3))

def boxSites (r l : ℕ) : Finset (X l) := univ.image (@coord r l)

def sideEquiv (r : ℕ) : X r ≃ (Fin 3 → Fin (r+3)) where
  toFun x i := ⟨(x i).val,ZMod.val_lt _⟩
  invFun y i := ((y i).val : ZMod (r+3))
  left_inv x := funext fun i => ZMod.natCast_zmod_val (x i)
  right_inv y := funext fun i => Fin.ext (ZMod.val_natCast_of_lt (y i).isLt)

theorem coord_eq_md (l : ℕ) (x : X r) :
    coord x = md l (Cub (r+2) (sideEquiv r x)) := by
  funext i
  simp [coord,md,FSM.md,Cub,sideEquiv]

theorem coord_symm_eq_md (r l : ℕ) (x : Fin 3 → Fin (r+3)) :
    coord ((sideEquiv r).symm x) = md l (Cub (r+2) x) := by
  rw [coord_eq_md l,Equiv.apply_symm_apply]

theorem coord_val (hr : r ≤ l) (x : X r) (i : Fin 3) :
    ((coord x : X l) i).val = (x i).val :=
  ZMod.val_natCast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (by omega))

theorem coord_injective (hr : r ≤ l) : Function.Injective (@coord r l) := by
  intro x y h
  funext i
  apply ZMod.val_injective
  rw [← coord_val hr x i,← coord_val hr y i,h]

theorem coord_mem (l : ℕ) (x : X r) : coord x ∈ boxSites r l :=
  mem_image_of_mem _ (mem_univ _)

theorem boxSites_card (hr : r ≤ l) : (boxSites r l).card = V r := by
  rw [boxSites,card_image_of_injective _ (coord_injective hr),card_univ,
    Fintype.card_congr (sideEquiv r)]
  simp [V]

def upperEdges (r : ℕ) : Finset (X r × Fin 3) :=
  univ.filter fun e => (e.1 e.2).val = r+2

theorem upperEdges_card (r : ℕ) : (upperEdges r).card ≤ 3 * (r+3)^2 := by
  let f : X r × Fin 3 → Fin 3 × (Fin 2 → ZMod (r+3)) :=
    fun e => (e.2, fun j => e.1 (e.2.succAbove j))
  have hi : Set.InjOn f (↑(upperEdges r) : Set (X r × Fin 3)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    have h : i = j := congrArg Prod.fst he
    subst j
    refine Prod.ext ?_ rfl
    change x = y
    funext k
    by_cases hk : k = i
    · subst k
      exact ZMod.val_injective _ ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq hk
      exact congrFun (congrArg Prod.snd he) m
  have h := card_le_card_of_injOn (s:=upperEdges r) (t:=univ) f (fun _ _ => mem_univ _) hi
  simpa [ZMod.card] using h

theorem tip_coord (l : ℕ) (x : X r) (i : Fin 3) (h : (x,i) ∉ upperEdges r) :
    FSM.tip (coord x,i) = (coord (FSM.tip (x,i)) : X l) := by
  have hne : (x i).val ≠ r + 2 := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
  have h1 : (1:ZMod (r+3)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (by omega)]
  have hlt : (x i).val + (1:ZMod (r+3)).val < r+3 := by
    have := ZMod.val_lt (x i)
    omega
  funext j
  by_cases he : j = i
  · subst j
    simp only [FSM.tip,coord,ite_true,ZMod.val_add_of_lt hlt,h1,Nat.cast_add,Nat.cast_one]
  · simp [FSM.tip,coord,he]

end FTOD

end

noncomputable section
namespace FTOD
open Finset
open scoped Classical

variable {r l : ℕ}

def coordEdge (e : X r × Fin 3) : X l × Fin 3 := (coord e.1,e.2)

theorem coordEdge_injective (hr : r ≤ l) : Function.Injective (@coordEdge r l) := by
  intro a b h
  have hs := congrArg Prod.snd h
  exact Prod.ext (coord_injective hr (congrArg Prod.fst h)) hs

def edgeStep (e : X l × Fin 3) : X l × Fin 3 := (FSM.tip e,e.2)

theorem edgeStep_injective (l : ℕ) : Function.Injective (@edgeStep l) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have hi : i = j := congrArg Prod.snd h
  subst j
  refine Prod.ext ?_ rfl
  change x = y
  funext k
  have hk : FSM.tip (x,i) k = FSM.tip (y,i) k := congrFun (congrArg Prod.fst h) k
  exact add_right_cancel hk

def fromBox (r l : ℕ) : Finset (X l × Fin 3) := boxSites r l ×ˢ univ

theorem mem_fromBox {e : X l × Fin 3} :
    e ∈ fromBox r l ↔ e.1 ∈ boxSites r l := by
  simp [fromBox]

theorem coordEdge_mem (l : ℕ) (e : X r × Fin 3) : coordEdge e ∈ fromBox r l :=
  mem_fromBox.mpr (coord_mem l e.1)

theorem fromBox_eq (r l : ℕ) :
    fromBox r l = univ.image (@coordEdge r l) := by
  ext e
  constructor
  · intro he
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_fromBox.mp he)
    exact mem_image.mpr ⟨(x,e.2),mem_univ _,Prod.ext hx rfl⟩
  · intro he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact coordEdge_mem l x

def topEdges (r l : ℕ) : Finset (X l × Fin 3) :=
  (upperEdges r).image (@coordEdge r l)

def entryEdges (r l : ℕ) : Finset (X l × Fin 3) :=
  univ.filter fun e => e.1 ∉ boxSites r l ∧ FSM.tip e ∈ boxSites r l

def cutEdges (r l : ℕ) : Finset (X l × Fin 3) := topEdges r l ∪ entryEdges r l

theorem topEdges_card (r l : ℕ) : (topEdges r l).card ≤ 3 * (r+3)^2 :=
  card_image_le.trans (upperEdges_card r)

theorem tip_mem_of_not_top {e : X l × Fin 3} (h : e ∈ fromBox r l)
    (ht : e ∉ topEdges r l) : FSM.tip e ∈ boxSites r l := by
  rw [fromBox_eq] at h
  obtain ⟨⟨x,i⟩,_,rfl⟩ := mem_image.mp h
  have hh : (x,i) ∉ upperEdges r := fun hh =>
    ht (mem_image.mpr ⟨(x,i),hh,rfl⟩)
  change FSM.tip (coord x,i) ∈ boxSites r l
  rw [tip_coord l x i hh]
  exact coord_mem _ _

theorem entryEdges_card (r l : ℕ) : (entryEdges r l).card ≤ 3 * (r+3)^2 := by
  let S := fromBox r l
  let T := S.image edgeStep
  have hin : (entryEdges r l).image edgeStep ⊆ S \ T := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp he).2
    refine mem_sdiff.mpr ⟨mem_fromBox.mpr h₂,fun h => ?_⟩
    obtain ⟨g,hg,hg'⟩ := mem_image.mp h
    obtain rfl := edgeStep_injective l hg'
    exact h₁ (mem_fromBox.mp hg)
  have hout : T \ S ⊆ (topEdges r l).image edgeStep := by
    intro f hf
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    apply mem_image_of_mem
    by_contra h
    exact hs (mem_fromBox.mpr (tip_mem_of_not_top he h))
  have eq : S.card = T.card := (card_image_of_injective S (edgeStep_injective l)).symm
  calc
    _ = ((entryEdges r l).image edgeStep).card :=
      (card_image_of_injective _ (edgeStep_injective l)).symm
    _ ≤ (S \ T).card := card_le_card hin
    _ = (T \ S).card := card_sdiff_comm eq
    _ ≤ ((topEdges r l).image edgeStep).card := card_le_card hout
    _ ≤ _ := card_image_le.trans (topEdges_card r l)

theorem cutEdges_card (r l : ℕ) : (cutEdges r l).card ≤ 6 * (r+3)^2 := by
  refine (card_union_le _ _).trans ?_
  have h1 := topEdges_card r l
  have h2 := entryEdges_card r l
  omega

theorem cutEdges_inside (x : X r) (i : Fin 3) (h : (coord x,i) ∉ cutEdges r l) :
    FSM.tip (coord x,i) = (coord (FSM.tip (x,i)) : X l) :=
  tip_coord l x i (fun he => h (mem_union_left _ (mem_image.mpr ⟨(x,i),he,rfl⟩)))

theorem cutEdges_outside (e : X l × Fin 3) (h : e ∉ cutEdges r l)
    (hx : e.1 ∉ boxSites r l) : FSM.tip e ∉ boxSites r l :=
  fun ht => h (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx,ht⟩))

abbrev BoxOutside (r l : ℕ) := {x : X l // x ∉ boxSites r l}

def boxEquiv (hr : r ≤ l) : X r ≃ {x : X l // x ∈ boxSites r l} :=
  Equiv.ofBijective (fun x => ⟨coord x,coord_mem l x⟩) (by
    constructor
    · intro x y h
      exact coord_injective hr (congrArg Subtype.val h)
    · rintro ⟨z,hz⟩
      obtain ⟨x,_,hx⟩ := mem_image.mp hz
      exact ⟨x,Subtype.ext hx⟩)

def boxSplit (hr : r ≤ l) : X r ⊕ BoxOutside r l ≃ X l :=
  (Equiv.sumCongr (boxEquiv hr) (Equiv.refl (BoxOutside r l))).trans
    (Equiv.sumCompl (fun x => x ∈ boxSites r l))

theorem boxSplit_inl (hr : r ≤ l) (x : X r) :
    boxSplit hr (Sum.inl x) = coord x := rfl

theorem boxSplit_inr (hr : r ≤ l) (x : BoxOutside r l) :
    boxSplit hr (Sum.inr x) = x.val := rfl

def edgeSplit (hr : r ≤ l) :
    (X r × Fin 3) ⊕ (BoxOutside r l × Fin 3) ≃ X l × Fin 3 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans ((boxSplit hr).prodCongr (Equiv.refl _))

theorem edgeSplit_inl (hr : r ≤ l) (e : X r × Fin 3) :
    edgeSplit hr (Sum.inl e) = coordEdge e := rfl

theorem edgeSplit_inr (hr : r ≤ l) (e : BoxOutside r l × Fin 3) :
    edgeSplit hr (Sum.inr e) = (e.1.val,e.2) := rfl

end FTOD

end
