import Conjectures.TriangleLogSaving.Ol04.Product
namespace OL
open Finset Product
open scoped Classical

private theorem represented (s : Finset Sextet) (P : (ℕ → ℕ) → Prop)
    (hs : ∀ f, pack f ∈ s ↔ P f) (g : Finset (ℕ × ℕ)) :
    g ∈ s.image imageGraph ↔ ∃ f, g = graph f ∧ P f := by
  constructor
  · intro hg
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨Product.read p, rfl, (hs _).mp (show pack (Product.read p) ∈ s from hp)⟩
  · rintro ⟨f, rfl, hf⟩
    exact Finset.mem_image.mpr ⟨pack f, (hs f).mpr hf, image_pack f⟩

private theorem admissible_graph
    (hc : ∀ f : ℕ → ℕ, (∀ i ∈ L, f i ∈ D ∧ f i ∉ r i ∧ ok (row f i)) ↔ ∀ i ∈ L, f i ∈ opts i)
    (g : Finset (ℕ × ℕ)) :
    g ∈ choices ↔ ∃ f, g = graph f ∧ ∀ i ∈ L, f i ∈ opts i := by
  constructor
  · intro hg
    obtain ⟨f,he,hf⟩ := (Finset.mem_filter.mp hg).2
    exact ⟨f,he,(hc f).mp hf⟩
  · rintro ⟨f,rfl,hf⟩
    have he := (hc f).mpr hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, f, rfl, he⟩
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hi,(he i hi).1⟩

private theorem transfer_opts {f g : ℕ → ℕ} (he : graph f = graph g)
    (hf : ∀ i ∈ L, f i ∈ opts i) : ∀ i ∈ L, g i ∈ opts i := by
  intro i hi
  rw [← graph_ext he i hi]
  exact hf i hi

theorem tally
    (hc : ∀ f : ℕ → ℕ, (∀ i ∈ L, f i ∈ D ∧ f i ∉ r i ∧ ok (row f i)) ↔ ∀ i ∈ L, f i ∈ opts i)
    (hp : ∀ f : ℕ → ℕ, (∀ i ∈ L, f i ∈ opts i) → (passes I (row f) ↔ shape f))
    (hr : ∀ f : ℕ → ℕ, shape f → ∀ i ∈ L, risk (row f i) ↔ i ≠ 21 ∨ f 21 ≠ 134) :
    choices.card = 810000 ∧ passing.card = 5208 ∧ count 5 = 1232 ∧ count 6 = 3976 := by
  have hec : choices = allOpts.image imageGraph := by
    ext g
    rw [admissible_graph hc, represented allOpts _ mem_opts]
  have hpassing (g : Finset (ℕ × ℕ)) : g ∈ passing ↔ ∃ f, g = graph f ∧ shape f := by
    constructor
    · intro hg
      obtain ⟨hg,f,rfl,hf⟩ := Finset.mem_filter.mp hg
      obtain ⟨f',he,hf'⟩ := (admissible_graph hc _).mp hg
      exact ⟨f, rfl, (hp f (transfer_opts he.symm hf')).mp hf⟩
    · rintro ⟨f,rfl,hf⟩
      have hopt := shape_opts f hf
      exact Finset.mem_filter.mpr ⟨(admissible_graph hc _).mpr ⟨f,rfl,hopt⟩,f,rfl,
        (hp f hopt).mpr hf⟩
  have hep : passing = (sideA ∪ sideB).image imageGraph := by
    ext g
    rw [hpassing, represented _ _ mem_pass]
  have hsize (f : ℕ → ℕ) (hs : shape f) :
      (L.filter fun i => risk (row f i)).card = if f 21 = 134 then 5 else 6 := by
    by_cases hh : f 21 = 134
    · have h : (L.filter fun i => risk (row f i)) = L.erase 21 := by
        ext i
        by_cases hi : i ∈ L
        · simp [hi, hr f hs i hi, hh]
        · simp [hi]
      rw [h, ite_eq_left hh]
      decide
    · have h : (L.filter fun i => risk (row f i)) = L := by
        ext i
        by_cases hi : i ∈ L
        · simp [hi, hr f hs i hi, hh]
        · simp [hi]
      rw [h, ite_eq_right hh]
      decide
  have hclasses (n : ℕ) (s : Finset Sextet)
      (hm : ∀ f, pack f ∈ s ↔ shape f ∧ (if f 21 = 134 then 5 else 6) = n) :
      count n = s.card := by
    let W := passing.filter fun g => ∃ f, g = graph f ∧ (L.filter fun i => risk (row f i)).card = n
    have he : W = s.image imageGraph := by
      ext g
      rw [represented s _ hm]
      constructor
      · intro hg
        obtain ⟨hg,f,rfl,hf⟩ := Finset.mem_filter.mp hg
        obtain ⟨f',he,hf'⟩ := (hpassing _).mp hg
        have hpack : pack f = pack f' := by
          apply Product.image_inj
          rw [image_pack, image_pack, he]
        have hs := (mem_pass f).mp (hpack.symm ▸ (mem_pass f').mpr hf')
        exact ⟨f,rfl,hs,(hsize f hs).symm.trans hf⟩
      · rintro ⟨f,rfl,hs,hf⟩
        exact Finset.mem_filter.mpr ⟨(hpassing _).mpr ⟨f,rfl,hs⟩,
          f,rfl,(hsize f hs).trans hf⟩
    change W.card = s.card
    rw [he, graph_card]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hec, graph_card, all_card]
  · rw [hep, graph_card, total_card]
  · rw [hclasses 5 sideA, sideA_card]
    intro f
    rw [(mem_sides f).1]
    by_cases h : f 21 = 134 <;> simp [h]
  · rw [hclasses 6 sideB, sideB_card]
    intro f
    rw [(mem_sides f).2]
    by_cases h : f 21 = 134 <;> simp [h]

end OL
