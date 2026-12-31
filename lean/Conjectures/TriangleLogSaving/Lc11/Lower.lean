import Conjectures.TriangleLogSaving.Lc11.Defs
import Conjectures.TriangleLogSaving.Lc11.Pull

open Finset
namespace LCbl

theorem lower {D h s : ℕ} {B J : Finset F} (hB : ∀ T ∈ B, T ⊆ base D) (hJ : J ⊆ B)
    (he : ∅ ∉ J) (hd : ∀ U ∈ J, ∀ V ∈ J, U ≠ V → Disjoint U V) (hc : J.card = h)
    (hf : Fits D B s) : Fits (h+1) (model h) s := by
  let I := base (h+1)
  have hcard : Fintype.card I = Fintype.card J := by
    rw [Fintype.card_coe, Fintype.card_coe, hc]
    unfold I base
    rw [Nat.card_Icc]
    omega
  let e : I ≃ J := Fintype.equivOfCardEq hcard
  let φ : F → F := fun T => (univ.filter fun i : I => i.val ∈ T).biUnion fun i => (e i).val
  have mem (T : F) (x : ℕ) : x ∈ φ T ↔ ∃ i : I, i.val ∈ T ∧ x ∈ (e i).val := by
    simp [φ]
  have sub : Subst (h+1) D φ := by
    refine ⟨by simp [φ], ?_, ?_⟩
    · intro T _ x hx
      obtain ⟨i, _, hi⟩ := (mem T x).mp hx
      exact hB _ (hJ (e i).property) hi
    intro X Y
    ext x
    rw [mem_inter, mem, mem, mem]
    constructor
    · rintro ⟨i, hi, hxi⟩
      exact ⟨⟨i, (mem_inter.mp hi).1, hxi⟩, i, (mem_inter.mp hi).2, hxi⟩
    rintro ⟨⟨i, hi, hxi⟩, j, hj, hxj⟩
    have hij : i = j := by
      apply e.injective
      apply Subtype.ext
      by_contra hn
      exact disjoint_left.mp (hd _ (e i).property _ (e j).property hn) hxi hxj
    subst j
    exact ⟨i, mem_inter.mpr ⟨hi, hj⟩, hxi⟩
  obtain ⟨f, hg, hs, hone⟩ := hf
  refine ⟨fun T => f (φ T), ⟨by simp [sub.1, hg.1], fun T ht => hg.2 _ (sub.2.1 T ht)⟩,
    pull sub hs, ?_⟩
  intro T ht hn
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ((mem_insert.mp ht).resolve_left hn)
  let j : I := ⟨i, hi⟩
  have eq : φ {i} = (e j).val := by
    ext x
    rw [mem]
    constructor
    · rintro ⟨l, hl, hx⟩
      have hlj : l = j := Subtype.ext (mem_singleton.mp hl)
      exact hlj ▸ hx
    exact fun hx => ⟨j, mem_singleton.mpr rfl, hx⟩
  have hj : φ {i} ∈ J := eq.symm ▸ (e j).property
  exact hone _ (hJ hj) (fun hz => he (hz ▸ hj))

end LCbl
