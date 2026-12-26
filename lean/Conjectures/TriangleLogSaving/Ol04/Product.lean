import Conjectures.TriangleLogSaving.Ol04.Test
namespace OL.Product
open Finset
open scoped Classical

abbrev Tail := ℕ × ℕ × ℕ × ℕ
abbrev Sextet := ℕ × ℕ × Tail
def pack (f : ℕ → ℕ) : Sextet := (f 21, f 22, f 44, f 96, f 102, f 122)

def read (p : Sextet) (i : ℕ) : ℕ :=
  if i = 21 then p.1 else if i = 22 then p.2.1 else if i = 44 then p.2.2.1 else
  if i = 96 then p.2.2.2.1 else if i = 102 then p.2.2.2.2.1 else p.2.2.2.2.2

theorem coordinates (P : ℕ → Prop) :
    (∀ i ∈ L, P i) ↔ P 21 ∧ P 22 ∧ P 44 ∧ P 96 ∧ P 102 ∧ P 122 := by
  simp [L]

theorem graph_ext {f g : ℕ → ℕ} (h : graph f = graph g) :
    ∀ i ∈ L, f i = g i := by
  intro i hi
  have hi' : (i, f i) ∈ graph f := Finset.mem_image.mpr ⟨i, hi, rfl⟩
  rw [h] at hi'
  obtain ⟨j, _, he⟩ := Finset.mem_image.mp hi'
  obtain ⟨rfl,hji⟩ := Prod.mk.inj he
  exact hji.symm

def imageGraph (p : Sextet) := graph (read p)

theorem image_pack (f : ℕ → ℕ) : imageGraph (pack f) = graph f := by
  apply Finset.image_congr
  exact (coordinates _).mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem image_inj : Function.Injective imageGraph := by
  intro p q h
  have hh := (coordinates _).mp (graph_ext h)
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := hh
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc (Prod.ext hd (Prod.ext he hf))))

theorem graph_card (s : Finset Sextet) :
    (s.image imageGraph).card = s.card :=
  Finset.card_image_of_injective s image_inj

def allOpts : Finset Sextet :=
  (opts 21).toFinset ×ˢ (opts 22).toFinset ×ˢ (opts 44).toFinset ×ˢ
  (opts 96).toFinset ×ˢ (opts 102).toFinset ×ˢ (opts 122).toFinset

theorem mem_opts (f : ℕ → ℕ) :
    pack f ∈ allOpts ↔ ∀ i ∈ L, f i ∈ opts i := by
  simp only [allOpts, pack, Finset.mem_product, List.mem_toFinset, coordinates]

theorem all_card : allOpts.card = 810000 := by
  simp only [allOpts, Finset.card_product]
  decide +kernel

def tails : Finset Tail :=
  (allowed 44).toFinset ×ˢ (allowed 96).toFinset ×ˢ
  (allowed 102).toFinset ×ˢ (allowed 122).toFinset

def avoiding : Finset Tail :=
  ((allowed 44).toFinset.erase 134) ×ˢ ((allowed 96).toFinset.erase 134) ×ˢ
  ((allowed 102).toFinset.erase 134) ×ˢ ((allowed 122).toFinset.erase 134)

theorem tails_card : tails.card = 2744 := by
  simp only [tails, Finset.card_product]
  decide +kernel

theorem avoiding_card : avoiding.card = 1512 := by
  simp only [avoiding, Finset.card_product]
  decide +kernel

theorem mem_avoiding (p : Tail) :
    p ∈ avoiding ↔ p ∈ tails ∧
      ¬(p.1 = 134 ∨ p.2.1 = 134 ∨ p.2.2.1 = 134 ∨ p.2.2.2 = 134) := by
  simp only [avoiding, tails, Finset.mem_product, Finset.mem_erase, not_or]
  tauto

theorem containing_card : (tails \ avoiding).card = 1232 := by
  have hs : avoiding ⊆ tails := fun p hp => ((mem_avoiding p).mp hp).1
  rw [Finset.card_sdiff_of_subset hs, tails_card, avoiding_card]

def sideA : Finset Sextet := {134} ×ˢ {105} ×ˢ (tails \ avoiding)
def sideB : Finset Sextet := {151} ×ˢ (({105} ×ˢ (tails \ avoiding)) ∪ ({151} ×ˢ tails))

theorem sideA_card : sideA.card = 1232 := by
  simp only [sideA, Finset.card_product, Finset.card_singleton, containing_card, one_mul]

theorem sideB_card : sideB.card = 3976 := by
  have hd : Disjoint (({105} : Finset ℕ) ×ˢ (tails \ avoiding)) ({151} ×ˢ tails) := by
    simp only [Finset.disjoint_left, Finset.mem_product, Finset.mem_singleton]
    rintro p ⟨h1,_⟩ ⟨h2,_⟩
    omega
  rw [sideB, Finset.card_product, Finset.card_union_of_disjoint hd,
    Finset.card_product, Finset.card_product, tails_card, containing_card]
  decide

theorem total_card : (sideA ∪ sideB).card = 5208 := by
  have hd : Disjoint sideA sideB := by
    simp only [sideA, sideB, Finset.disjoint_left, Finset.mem_product, Finset.mem_singleton]
    rintro p ⟨h1,_⟩ ⟨h2,_⟩
    omega
  rw [Finset.card_union_of_disjoint hd, sideA_card, sideB_card]

end OL.Product

namespace OL.Product
open Finset

theorem mem_sides (f : ℕ → ℕ) :
    (pack f ∈ sideA ↔ shape f ∧ f 21 = 134) ∧
    (pack f ∈ sideB ↔ shape f ∧ f 21 ≠ 134) := by
  let p := (f 44, f 96, f 102, f 122)
  let H := f 44 = 134 ∨ f 96 = 134 ∨ f 102 = 134 ∨ f 122 = 134
  have htail : p ∈ tails \ avoiding ↔ p ∈ tails ∧ H := by
    rw [Finset.mem_sdiff, mem_avoiding]
    change (p ∈ tails ∧ ¬(p ∈ tails ∧ ¬ H)) ↔ _
    tauto
  dsimp only [p] at htail
  have ha : pack f ∈ sideA ↔ f 21 = 134 ∧ f 22 = 105 ∧ p ∈ tails ∧ H := by
    simp only [sideA, pack, Finset.mem_product, Finset.mem_singleton]
    rw [htail]
  have hb : pack f ∈ sideB ↔ f 21 = 151 ∧
      ((f 22 = 105 ∧ p ∈ tails ∧ H) ∨ (f 22 = 151 ∧ p ∈ tails)) := by
    simp only [sideB, pack, Finset.mem_product, Finset.mem_union, Finset.mem_singleton]
    rw [htail]
  have hd : (∀ i ∈ L, f i ∈ allowed i) ↔
      (f 21 = 134 ∨ f 21 = 151) ∧ (f 22 = 105 ∨ f 22 = 151) ∧ p ∈ tails := by
    rw [coordinates]
    have h21 : allowed 21 = [134,151] := by decide
    have h22 : allowed 22 = [105,151] := by decide
    simp only [h21,h22,tails,p,Finset.mem_product,List.mem_toFinset,
      List.mem_cons,List.not_mem_nil,or_false]
  rw [ha, hb]
  unfold shape
  rw [hd]
  dsimp only [H]
  by_cases ha₀ : f 21 = 134
  · by_cases hb₀ : f 22 = 105
    · simp [ha₀,hb₀,and_comm]
    · by_cases hb₁ : f 22 = 151
      · simp [ha₀,hb₁]
      · simp [ha₀,hb₀,hb₁]
  · by_cases ha₁ : f 21 = 151
    · by_cases hb₀ : f 22 = 105
      · simp [ha₁,hb₀]
      · by_cases hb₁ : f 22 = 151
        · simp [ha₁,hb₁]
        · simp [ha₁,hb₀,hb₁]
    · simp [ha₀,ha₁]

theorem mem_pass (f : ℕ → ℕ) : pack f ∈ sideA ∪ sideB ↔ shape f := by
  rw [Finset.mem_union, (mem_sides f).1, (mem_sides f).2]
  tauto

theorem shape_opts (f : ℕ → ℕ) (hs : shape f) : ∀ i ∈ L, f i ∈ opts i := by
  have ha : ∀ i ∈ L, ∀ u ∈ allowed i, u ∈ opts i := by decide +kernel
  exact fun i hi => ha i hi (f i) (hs.1 i hi)

end OL.Product
