import Conjectures.EdgePublic.FerroFixedLengthConcentration.SortScore

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {l D : ℕ}

namespace Walk
def Within (S : Finset Z) (x y : X l) : Prop := ∃ z ∈ S, y = x + md l z

def Pair (S B : Finset Z) := S ∪ S.biUnion fun z => B.image (fun w => z + w)

lemma self {S : Finset Z} (hs : 0 ∈ S) (x : X l) : Within S x x := by
  refine ⟨0,hs,?_⟩
  have he : md l 0 = 0 := by funext i; simp [md,FSM.md]
  rw [he,add_zero]

lemma plus_md (l : ℕ) (z w : Z) : md l z + md l w = md l (z+w) := by
  funext i
  simp [md,FSM.md]

lemma pair_in {S B : Finset Z} {x y z : X l} (h : Within S x y) (g : Within B y z) :
    Within (Pair S B) x z := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u+v,mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ hv⟩),
    by rw [add_assoc,plus_md]⟩

def Around (S : Finset Z) (x : X l) (b c : Bits l D) : Prop :=
  ∀ (i : T D) (z : Z), z ∈ S → ∀ d : Fin 3, b (i,x + md l z,d) = c (i,x + md l z,d)

lemma Around.mono {S B : Finset Z} {x : X l} {b c : Bits l D}
    (h : Around B x b c) (hs : S ⊆ B) : Around S x b c :=
  fun i z hz d => h i z (hs hz) d

lemma Around.translate {S B : Finset Z} {x y : X l} {b c : Bits l D}
    (h : Around (Pair S B) x b c) (hy : Within S x y) : Around B y b c := by
  obtain ⟨z,hz,rfl⟩ := hy
  intro i v hv d
  rw [add_assoc,plus_md]
  exact h i (z+v) (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hv⟩)) d

def eStep (d : Fin 3) : Z := fun i => if i=d then 1 else 0

def star : Finset Z := insert 0 (univ.image eStep ∪ univ.image (fun d => -(eStep d)))

lemma tip_pos (e : E l) : tip e = e.1 + md l (eStep e.2) := by
  funext i
  by_cases h : i = e.2 <;> simp [tip,FSM.tip,md,FSM.md,eStep,h]

lemma adjacent (e : E l) {x y : X l} (hx : endsAt e x) (hy : endsAt e y) :
    Within star x y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact self (mem_insert_self _ _) _
  · exact ⟨eStep e.2,mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_univ _))),tip_pos e⟩
  · refine ⟨-(eStep e.2),mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem (fun d => -eStep d) (mem_univ _))),?_⟩
    rw [tip_pos,add_assoc,plus_md,add_neg_cancel]
    have he : md l 0 = 0 := by funext i; simp [md,FSM.md]
    rw [he,add_zero]
  exact self (mem_insert_self _ _) _

lemma round_move (S : Finset (E l)) (x : X l) :
    Within star x (roundPerm S x) := by
  by_cases h : ∃ e, picks S e x
  · obtain ⟨e,he⟩ := h
    rw [round_eq he]
    exact adjacent e he.2.2 (ends_swap he.2.2)
  rw [round_fix h]
  exact self (mem_insert_self _ _) _

def Local (S : Finset Z) (F : ∀ l, Bits l D → Perm (X l)) :=
  ∀ (l : ℕ) (x : X l) (b : Bits l D),
    Within S x (F l b x) ∧ ∀ c, Around S x b c → F l b x = F l c x

lemma single_local (i : T D) :
    Local (Pair star star) (fun _ b => roundPerm (layer b i)) := by
  intro l x b
  refine ⟨?_,fun c hc => round_local x ?_⟩
  · obtain ⟨y,hy,he⟩ := round_move (layer b i) x
    exact ⟨y,mem_union_left _ hy,he⟩
  intro e he d hd
  obtain ⟨y,hy,hy'⟩ := meet_ends hd
  obtain ⟨z,hz,h⟩ := pair_in (adjacent e he hy') (adjacent d hy (Or.inl rfl))
  rw [layer_mem,layer_mem]
  have hm : d = (x + md l z, d.2) := Prod.ext h rfl
  have hbc := hc i z hz d.2
  rw [← hm] at hbc
  rw [hbc]

lemma identity_local (D : ℕ) :
    Local {0} (fun (l : ℕ) (_ : Bits l D) => (1 : Perm (X l))) :=
  fun _ x _ => ⟨self (mem_singleton_self _) x,fun _ _ => rfl⟩

lemma Local.mul {S B : Finset Z} {F G : ∀ l, Bits l D → Perm (X l)}
    (hF : Local S F) (hG : Local B G) :
    Local (Pair B S) (fun l b => F l b * G l b) := by
  intro l x b
  obtain ⟨h1,h2⟩ := hG l x b
  obtain ⟨h3,h4⟩ := hF l (G l b x) b
  refine ⟨pair_in h1 h3,?_⟩
  intro c hc
  rw [Perm.mul_apply,Perm.mul_apply,h4 c (hc.translate h1),h2 c (hc.mono subset_union_left)]

lemma list_local (u : List (T D)) :
    ∃ B : Finset Z, Local B (fun (l : ℕ) (b : Bits l D) =>
      (u.map fun i => roundPerm (layer b i)).prod) := by
  induction u with
  | nil => exact ⟨_,identity_local D⟩
  | cons i u ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨_,(single_local i).mul hS⟩

lemma power_local (D k : ℕ) :
    ∃ B : Finset Z, Local B (fun (l : ℕ) (b : Bits l D) => (sorted b)^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact ⟨_,identity_local D⟩
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨S,hS⟩ := list_local (D:=D) (List.finRange (D+1))
    simp only [pow_succ]
    exact ⟨_,hB.mul hS⟩

end Walk

theorem sorted_local (D k : ℕ) :
    ∃ B : Finset Z, ∀ (l : ℕ) (x : X l) (b c : Bits l D),
      (∀ (i : T D) (z : Z), z ∈ B → ∀ d : Fin 3,
        b (i,x + md l z,d) = c (i,x + md l z,d)) →
      long k (sorted b) x = long k (sorted c) x := by
  choose S hS using Walk.power_local D
  refine ⟨(range (k+1)).biUnion S,fun l x b c h => ?_⟩
  refine long_agree fun i hi => (hS i l x b).2 c ?_
  intro j z hz d
  exact h j z (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hz⟩) d

end FTOD.FLC
