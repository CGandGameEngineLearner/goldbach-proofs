import Mathlib
namespace SC32
open Finset
open scoped Classical
noncomputable section

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Table (X : Type) := Sample X → X → Bool
variable {X : Type} {n : ℕ}
def fits (f : X → Bool) (S : Sample X) := ∀ x y, (x,y) ∈ S → f x = y
def vc (H : Set (X → Bool)) (d : ℕ) :=
  ∀ D : Finset X, (∀ f : X → Bool, ∃ h ∈ H, ∀ x ∈ D, h x = f x) → D.card ≤ d
def valid (H : Set (X → Bool)) (m : ℕ) (S : Sample X) :=
  (∃ h ∈ H, fits h S) ∧ S.card = m
def served (D : Table X) (k : ℕ) (S : Sample X) :=
  ∃ T : Sample X, T ⊆ S ∧ T.card = k ∧ fits (D T) S
def partialR (C : ℕ) :=
  ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d m : ℕ),
    0 < d → vc H d → 2*(C*d) ≤ m →
    ∀ F : Finset (Sample X), (∀ S ∈ F, valid H m S) →
      ∃ D : Table X, F.card ≤ m.choose (C*d) * (F.filter (served D (C*d))).card

def blocks (H : Set (X → Bool)) (n : ℕ) : Set (Fin n × X → Bool) :=
  {h | ∀ i, (fun x => h (i,x)) ∈ H}

variable [Fintype X]

lemma blocks_vc {H : Set (X → Bool)} {d : ℕ} (hv : vc H d) :
    vc (blocks H n) (n*d) := by
  intro D hD
  let B (i : Fin n) := univ.filter fun x : X => (i,x) ∈ D
  have hb (i : Fin n) : (B i).card ≤ d := by
    apply hv
    intro f
    obtain ⟨h,mh,e⟩ := hD (fun p => f p.2)
    exact ⟨_,mh i,fun x hx => e (i,x) (mem_filter.mp hx).2⟩
  have hc : D ⊆ univ.biUnion (fun i => (B i).image (Prod.mk i)) := by
    rintro ⟨i,x⟩ hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨x,by simp [B,hx],rfl⟩⟩
  exact (card_le_card hc).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i _ => card_image_le.trans (hb i))).trans (by simp)))

def assemble (s : Fin n → Sample X) : Sample (Fin n × X) :=
  univ.biUnion (fun i => (s i).image (fun p => ((i,p.1),p.2)))

@[simp] lemma member (s : Fin n → Sample X) (i : Fin n) (x : X) (y : Bool) :
    ((i,x),y) ∈ assemble s ↔ (x,y) ∈ s i := by
  simp [assemble]

lemma inj : Function.Injective (assemble (n := n) (X := X)) := by
  intro s t e
  funext i
  ext ⟨x,y⟩
  rw [← member,← member,e]

lemma size (s : Fin n → Sample X) : (assemble s).card = ∑ i, (s i).card := by
  unfold assemble
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_iff.mpr (by intro a _ b _ h; simpa [Prod.ext_iff] using h)
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,e⟩ := mem_image.mp hq
    exact ne (congrArg (fun z : (Fin n × X) × Bool => z.1.1) e.symm)

lemma assemble_valid {H : Set (X → Bool)} {m : ℕ} {s : Fin n → Sample X}
    (h : ∀ i, valid H m (s i)) : valid (blocks H n) (n*m) (assemble s) := by
  choose f hf he using fun i => (h i).1
  refine ⟨⟨fun p => f p.1 p.2,hf,?_⟩,?_⟩
  · rintro ⟨i,x⟩ y hy
    exact he i x y ((member ..).mp hy)
  · simp [size,fun i => (h i).2]

lemma split_key (T : Sample (Fin n × X)) : ∃ t : Fin n → Sample X, assemble t = T := by
  refine ⟨fun i => univ.filter (fun p : X × Bool => ((i,p.1),p.2) ∈ T),?_⟩
  ext ⟨⟨i,x⟩,y⟩
  simp

end
end SC32
