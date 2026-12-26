import Conjectures.TriangleLogSaving.Oh01
import Conjectures.TriangleLogSaving.Oe02.Row
import Conjectures.TriangleLogSaving.Oe02.PopProof

/-!
Use zcxiaobao's injectivity lemma from OH01 for the first 166 columns
and their complements. Normalize the chosen representative on 171
points by taking the smaller of its two sides.
-/

namespace O4
open Finset OE JG13KPrime

def Side (f : ℕ → ℕ) (V U : Finset ℕ) :=
  cut0 V = U.image f ∨ cut0 V = Q0 \ U.image f

def Small (f : ℕ → ℕ) (V U : Finset ℕ) :=
  U ⊆ D ∧ U.card ≤ 85 ∧ Side f V U

lemma img_comp {f : ℕ → ℕ} (hf : bij f) {U : Finset ℕ} (hu : U ⊆ D) :
    (D \ U).image f = Q0 \ U.image f := by
  ext q
  rw [mem_sdiff,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    refine ⟨hf.mapsTo hx,?_⟩
    intro hin
    obtain ⟨y,hy,he⟩ := mem_image.mp hin
    exact h ((hf.injOn (hu hy) hx he) ▸ hy)
  rintro ⟨hq,hn⟩
  obtain ⟨x,hx,rfl⟩ := hf.surjOn hq
  exact ⟨x,mem_sdiff.mpr ⟨hx,fun h => hn (mem_image_of_mem f h)⟩,rfl⟩

lemma img_inj {f : ℕ → ℕ} (hf : bij f) {U V : Finset ℕ} (hu : U ⊆ D) (hv : V ⊆ D)
    (he : U.image f = V.image f) : U = V := by
  have aux (S T : Finset ℕ) (hs : S ⊆ D) (ht : T ⊆ D)
      (h : S.image f = T.image f) : S ⊆ T := by
    intro x hx
    obtain ⟨y,hy,ey⟩ := mem_image.mp (show f x ∈ T.image f by rw [← h]; exact mem_image_of_mem _ hx)
    exact (hf.injOn (ht hy) (hs hx) ey) ▸ hy
  exact Subset.antisymm (aux U V hu hv he) (aux V U hv hu he.symm)

lemma small_exists {f : ℕ → ℕ} (hf : bij f) (V : Finset ℕ) : ∃ U, Small f V U := by
  let A := D.filter fun x => f x ∈ cut0 V
  have hs : A ⊆ D := filter_subset _ _
  have sq : cut0 V ⊆ Q0 := filter_subset _ _
  have he : A.image f = cut0 V := by
    ext q
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    · intro h
      obtain ⟨x,hx,rfl⟩ := hf.surjOn (sq h)
      exact mem_image_of_mem f (mem_filter.mpr ⟨hx,h⟩)
  by_cases h : A.card ≤ 85
  · exact ⟨A,hs,h,.inl he.symm⟩
  refine ⟨D \ A,sdiff_subset,?_,.inr ?_⟩
  · rw [card_sdiff_of_subset hs, D, card_range]
    omega
  rw [img_comp hf hs,he]
  ext q
  have := @sq q
  simp only [mem_sdiff]
  grind only

lemma small_unique {f : ℕ → ℕ} (hf : bij f) {V S T : Finset ℕ} (hs : Small f V S)
    (ht : Small f V T) : S = T := by
  have nc (A B : Finset ℕ) (ha : Small f V A) (hb : Small f V B)
      (e : A.image f = (D \ B).image f) : False := by
    have hc : (D \ B).card = 171 - B.card := by
      rw [card_sdiff_of_subset hb.1,D,card_range]
    rw [← img_inj hf ha.1 sdiff_subset e] at hc
    have := ha.2.1
    have := hb.2.1
    omega
  have e := hs.2.2
  have e' := ht.2.2
  rw [Side,← img_comp hf hs.1] at e
  rw [Side,← img_comp hf ht.1] at e'
  rcases e with a|a <;> rcases e' with b|b
  · exact img_inj hf hs.1 ht.1 (a.symm.trans b)
  · exact (nc S T hs ht (a.symm.trans b)).elim
  · exact (nc T S ht hs (b.symm.trans a)).elim
  have hc : D \ S = D \ T := img_inj hf sdiff_subset sdiff_subset (a.symm.trans b)
  ext x
  have h := Finset.ext_iff.mp hc x
  have h1 := @hs.1 x
  have h2 := @ht.1 x
  simp only [mem_sdiff] at h
  grind only
end O4
