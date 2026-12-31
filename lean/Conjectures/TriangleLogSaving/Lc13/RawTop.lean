import Conjectures.TriangleLogSaving.Lc13.Lift
import Conjectures.TriangleLogSaving.Lc13.Cap

namespace LeafD
open Finset
open scoped Classical

private theorem rowCount (N d : ℕ) (C : Finset (Finset ℕ))
    (hc : ∀ U ∈ C, U ⊆ Icc 2 (D N) ∧ U ≠ ∅ ∧ U.card ≤ d) :
    C.card ≤ (N+2)^d := by
  let decode (g : Fin d → Fin (N+2)) := univ.image fun i => (g i).val
  have sub : C ⊆ univ.image decode := by
    intro U hu
    obtain ⟨hU,hne,hd⟩ := hc U hu
    have : Nonempty ↥U := (nonempty_iff_ne_empty.mpr hne).to_subtype
    obtain ⟨e⟩ : Nonempty (↥U ↪ Fin d) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hd)
    let w := Function.invFun e
    have le (x : ↥U) : x.val < N+2 := by
      have h := (mem_Icc.mp (hU x.property)).2
      unfold D at h
      have := Nat.sqrt_le_self (N/2)
      omega
    refine mem_image.mpr ⟨fun i => ⟨(w i).val,le _⟩,mem_univ _,?_⟩
    ext x
    change x ∈ univ.image (fun i => (w i).val) ↔ x ∈ U
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (w i).property
    · intro hx
      refine mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,?_⟩
      exact congrArg Subtype.val (Function.leftInverse_invFun e.injective (⟨x,hx⟩ : ↥U))
  simpa [Fintype.card_fun] using (card_le_card sub).trans card_image_le

theorem raw_upper (N d : ℕ) (h : ∃ f : Finset (Fin (D N + 1)) → ℝ,
    Rep d f ∧ binaryV f ∧ f ∅ = 0 ∧
      ∀ T, T.Nonempty → T.card ≤ 2 → f T = 1) :
    raw (D N) (B N) ((N+2)^d) := by
  obtain ⟨f,⟨a,ha,rep⟩,hb,hz,ho⟩ := h
  let r (x : ℕ) : Fin (D N + 1) := ⟨min x (D N), by omega⟩
  have back (T : Finset ℕ) (ht : T ⊆ Icc 2 (D N)) :
      (T.image r).image Fin.val = T := by
    rw [image_image]
    exact (image_congr (g := id) fun x hx => min_eq_left (mem_Icc.mp (ht hx)).2).trans image_id
  have ev (T : Finset ℕ) (ht : T ⊆ Icc 2 (D N)) :
      (∑ U ∈ T.powerset, a (U.image r)) = f (T.image r) := by
    rw [rep, powerset_image, sum_image]
    intro U hu W hw eq
    exact (back U ((mem_powerset.mp hu).trans ht)).symm.trans
      ((congrArg (fun Z : Finset (Fin (D N + 1)) => Z.image Fin.val) eq).trans
        (back W ((mem_powerset.mp hw).trans ht)))
  refine ⟨fun U => a (U.image r), ?_, ?_, ?_⟩
  · intro T ht
    dsimp only
    rw [ev T (mem_powerset.mp ht)]
    exact hb _
  · intro T ht
    obtain ⟨hs,hc⟩ := cap N T ht
    dsimp only
    rw [ev T hs]
    split
    · subst T
      simpa using hz
    · rename_i hn
      exact ho _ ((nonempty_iff_ne_empty.mpr hn).image r) (card_image_le.trans hc)
  · apply rowCount
    intro U hu
    obtain ⟨hU,hne,hu'⟩ := mem_filter.mp hu
    have sub := mem_powerset.mp hU
    refine ⟨sub,hne,?_⟩
    calc
      U.card = ((U.image r).image Fin.val).card := congrArg card (back U sub).symm
      _ ≤ (U.image r).card := card_image_le
      _ ≤ d := ha _ hu'

end LeafD
