import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorLaw

noncomputable section
namespace FTOD.FLC
open Finset FixedClock Equiv
open scoped Classical Topology

variable {l D : ℕ} {β t : ℝ}

namespace Color

def extent (A : Finset Z) := A.card * A.card + 1
abbrev Hue (A : Finset Z) := Fin (extent A)

def Distinct (A : Finset Z) (c : X l → Hue A) (S : Finset (X l)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i j : A, x + md l i.val = y + md l j.val → c x = c y → x = y

lemma paint (A : Finset Z) (S : Finset (X l)) : ∃ c : X l → Hue A, Distinct A c S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, Nat.zero_lt_succ _⟩, by simp [Distinct]⟩
  | @insert x S hx ih =>
    obtain ⟨c,hc⟩ := ih
    let badHue (p : A × A) := c (x + md l p.1.val - md l p.2.val)
    have hb : (univ.image badHue).card < (univ : Finset (Hue A)).card := by
      refine card_image_le.trans_lt ?_
      rw [card_univ,card_univ,Fintype.card_prod,Fintype.card_coe]
      unfold Hue extent
      rw [Fintype.card_fin]
      exact Nat.lt_succ_self _
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hb
    have hd (y : X l) (i j : A) (he : x + md l i.val = y + md l j.val) : a ≠ c y := by
      intro hv
      exact ha (mem_image.mpr ⟨(i,j),mem_univ _, by
        simp only [badHue,he,add_sub_cancel_right,hv]⟩)
    refine ⟨Function.update c x a,?_⟩
    intro y hy z hz i j he hh
    rcases mem_insert.mp hy with rfl|hy'
    · rcases mem_insert.mp hz with rfl|hz'
      · rfl
      rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hz' hx)] at hh
      exact (hd z i j he hh).elim
    rcases mem_insert.mp hz with rfl|hz'
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hy' hx)] at hh
      exact (hd y j i he.symm hh.symm).elim
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hy' hx),
        Function.update_of_ne (ne_of_mem_of_not_mem hz' hx)] at hh
    exact hc _ hy' _ hz' i j he hh

lemma representatives (B : Finset Z) (l : ℕ) :
    ∃ A : Finset Z, A ∈ B.powerset ∧ Set.InjOn (md l) A ∧
      ∀ z ∈ B, ∃ a : A, md l a.val = md l z := by
  obtain ⟨A,hA,hi,hu⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f:=md l) (B : Set Z) (B.image (md l)) (by
      exact fun _ hx => mem_image.mp hx)
  refine ⟨A,mem_powerset.mpr hA,hi,?_⟩
  intro z hz
  have he : md l z ∈ A.image (md l) := hu.symm ▸ mem_image_of_mem _ hz
  obtain ⟨i,hx,hf⟩ := mem_image.mp he
  exact ⟨⟨i,hx⟩,hf⟩

abbrev Zone (D : ℕ) (A : Finset Z) := T D × A

def tile (D : ℕ) (A : Finset Z) (x : X l) (q : Zone D A) : T D × X l :=
  (q.1, x + md l q.2.val)

abbrev Part {A : Finset Z} (c : X l → Hue A) (j : Hue A) := {x : X l // c x = j}

def picks (D : ℕ) {A : Finset Z} (c : X l → Hue A) (j : Hue A)
    (p : Part c j × Zone D A) := tile D A p.1.val p.2

lemma picks_inj {A : Finset Z} (hi : Set.InjOn (md l) A)
    {c : X l → Hue A} (hc : Distinct A c univ) (j : Hue A) :
    Function.Injective (picks D c j) := by
  rintro ⟨x,i,p⟩ ⟨y,k,q⟩ hh
  have ht : i = k := congrArg Prod.fst hh
  have he : x.val + md l p.val = y.val + md l q.val := congrArg Prod.snd hh
  have hx : x.val = y.val := hc _ (mem_univ _) _ (mem_univ _) p q he
    (x.property.trans y.property.symm)
  rw [hx] at he
  have hd : p = q := Subtype.ext (hi p.property q.property (add_left_cancel he))
  exact Prod.ext (Subtype.ext hx) (Prod.ext ht hd)

end Color

end FTOD.FLC
