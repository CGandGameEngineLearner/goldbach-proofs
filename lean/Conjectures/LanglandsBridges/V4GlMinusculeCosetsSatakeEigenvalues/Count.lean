import Conjectures.LanglandsBridges.V4GlMinusculeCosetsSatakeEigenvalues.Base

namespace Glc

variable {F : Type} [Field F] {O : ValuationSubring F} {p : F} {ord : F → ℤ}
  {T : Finset F} {n : ℕ}

private theorem oneCell (v : Disc O p ord T) (S : Finset (Fin n)) :
    ∃ B : Finset (G F n), (∀ g, g ∈ B ↔ Cell p T S g) ∧
      B.card = T.card ^ (∑ i ∈ S,
        ((Finset.univ : Finset (Fin n)).filter (fun j => i < j ∧ j ∉ S)).card) := by
  classical
  let L := fun i : Fin n => (Finset.univ : Finset (Fin n)).filter (fun j => i < j ∧ j ∉ S)
  let J := Σ i : ↥S, ↥(L i.val)
  let slot := fun (i j : Fin n) (h : i < j ∧ i ∈ S ∧ j ∉ S) =>
    (⟨⟨i,h.2.1⟩,⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,h.2.2⟩⟩⟩ : J)
  have good (t : J) : t.1.val < t.2.val ∧ t.1.val ∈ S ∧ t.2.val ∉ S := by
    have hh := (Finset.mem_filter.mp t.2.property).2
    exact ⟨hh.1,t.1.property,hh.2⟩
  let A := fun f : J → ↥T => (Matrix.of fun i j : Fin n =>
    if i = j then idx p S i else
      if h : i < j ∧ i ∈ S ∧ j ∉ S then (f (slot i j h)).val else 0)
  have hd (f : J → ↥T) (i : Fin n) : A f i i = idx p S i := by simp [A]
  have he (f : J → ↥T) (i j : Fin n) (h : i < j ∧ i ∈ S ∧ j ∉ S) :
      A f i j = (f (slot i j h)).val := by
    simp only [A, Matrix.of_apply, if_neg h.1.ne, dif_pos h]
  have hz (f : J → ↥T) (i j : Fin n) (hij : i ≠ j) (h : ¬(i < j ∧ i ∈ S ∧ j ∉ S)) :
      A f i j = 0 := by
    simp only [A, Matrix.of_apply, if_neg hij, dif_neg h]
  have hu (f : J → ↥T) : IsUnit (A f).det := by
    have ht : (A f).IsUpperTriangular := by
      intro i j hj
      have hji : j < i := hj
      exact hz f i j hji.ne' (fun h => (not_lt.mpr hji.le) h.1)
    rw [Matrix.det_of_isUpperTriangular ht, isUnit_iff_ne_zero]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [hd,idx]
    split
    · exact v.nz
    · exact one_ne_zero
  let u : (J → ↥T) → G F n := fun f => Matrix.nonsingInvUnit (A f) (hu f)
  have enc (f : J → ↥T) : Cell p T S (u f) := by
    refine ⟨hd f, ?_⟩
    intro i j hij
    split
    · rename_i h
      change A f i j ∈ T
      rw [he f i j h]
      exact (f _).property
    · exact hz f i j hij ‹_›
  have dec (g : G F n) (hg : Cell p T S g) : ∃ f, u f = g := by
    have mem (t : J) : g.val t.1.val t.2.val ∈ T := by
      have h := hg.2 _ _ (good t).1.ne
      rw [if_pos (good t)] at h
      exact h
    let f := fun t : J => (⟨g.val t.1.val t.2.val, mem t⟩ : ↥T)
    refine ⟨f, Units.ext ?_⟩
    ext i j
    change A f i j = g.val i j
    by_cases hij : i = j
    · subst j
      rw [hd,hg.1]
    by_cases h : i < j ∧ i ∈ S ∧ j ∉ S
    · rw [he f i j h]
    · have h' := hg.2 i j hij
      rw [if_neg h] at h'
      rw [hz f i j hij h,h']
  have hi : Function.Injective u := by
    intro f f' h
    funext t
    apply Subtype.ext
    have hh : A f t.1.val t.2.val = A f' t.1.val t.2.val :=
      congrArg (fun a : G F n => a.val t.1.val t.2.val) h
    rw [he f _ _ (good t), he f' _ _ (good t)] at hh
    exact hh
  refine ⟨Finset.univ.image u, ?_, ?_⟩
  · intro g
    rw [Finset.mem_image]
    constructor
    · rintro ⟨f,_,rfl⟩
      exact enc f
    · intro hg
      obtain ⟨f,hf⟩ := dec g hg
      exact ⟨f,Finset.mem_univ _,hf⟩
  · have hJ : Fintype.card J = ∑ i ∈ S, (L i).card := by
      simp only [J, Fintype.card_sigma, Fintype.card_coe]
      exact Finset.sum_coe_sort S (fun i => (L i).card)
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, hJ]

theorem count (v : Disc O p ord T) (r : ℕ) : (by
    classical
    exact
      let sets := fun r : ℕ => (Finset.univ : Finset (Fin n)).powersetCard r
      ∃ R : Finset (G F n),
        (∀ g, g ∈ R ↔ ∃ S ∈ sets r, Cell p T S g) ∧
        (∀ S ∈ sets r, (R.filter (Cell p T S)).card =
          T.card ^ (∑ i ∈ S, ((Finset.univ : Finset (Fin n)).filter (fun j => i < j ∧ j ∉ S)).card))) := by
  classical
  let sets := (Finset.univ : Finset (Fin n)).powersetCard r
  choose B hB using fun S : Finset (Fin n) => oneCell v S
  let R := sets.biUnion B
  refine ⟨R, ?_, ?_⟩
  · intro g
    simp only [R,Finset.mem_biUnion,fun S => (hB S).1]
    rfl
  · intro S hS
    have h : R.filter (Cell p T S) = B S := by
      ext g
      rw [Finset.mem_filter]
      exact ⟨fun a => ((hB S).1 g).mpr a.2, fun a =>
        ⟨Finset.mem_biUnion.mpr ⟨S,hS,a⟩, ((hB S).1 g).mp a⟩⟩
    rw [h]
    exact (hB S).2

end Glc
