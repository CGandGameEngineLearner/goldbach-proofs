import Conjectures.TriangleLogSaving.Lc11.Blocks
import Conjectures.TriangleLogSaving.Lc11.Exist
import Conjectures.TriangleLogSaving.Lc11.RawEq
import Conjectures.TriangleLogSaving.Lc11.Lower
import Conjectures.TriangleLogSaving.Lc11.Upper

theorem Conjectures.TriangleLogSaving.Lc11 : (open scoped Classical in
let raw := fun (D : ℕ) (B : Finset (Finset ℕ)) (s : ℕ) =>
  let cube := (Finset.Icc 2 D).powerset
  ∃ a : Finset ℕ → ℝ,
    let f := fun T : Finset ℕ => ∑ U ∈ T.powerset, a U
    (∀ T ∈ cube, f T = 0 ∨ f T = 1) ∧
    (∀ T ∈ B, f T = if T = ∅ then 0 else 1) ∧
    (cube.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
∀ (D : ℕ) (L : Finset (Finset ℕ)), (∀ T ∈ L, T ⊆ Finset.Icc 2 D ∧ T.card ≤ 2) →
let B := L.biUnion fun U => L.image fun V => U ∩ V
∅ ∈ B →
let pack := fun J : Finset (Finset ℕ) => J ⊆ B ∧ ∅ ∉ J ∧
  ∀ U ∈ J, ∀ V ∈ J, U ≠ V → Disjoint U V
∀ h : ℕ, 2 ≤ h → (∃ J, pack J ∧ J.card = h) → (∀ J, pack J → J.card ≤ h) →
let S := sInf {s : ℕ | raw D B s}
let E := sInf {s : ℕ | raw (h+1) (insert ∅ ((Finset.Icc 2 (h+1)).image fun i => {i})) s}
let l := sInf {j : ℕ | h < 2^j}
E ≤ S ∧ 1+S ≤ (1+E)^l) := by
  classical
  intro raw D L hL B he pack h _ hm hmax S E l
  obtain ⟨J, ⟨hJ,hE,hd⟩, hc⟩ := hm
  obtain ⟨hb, P,hp,hh⟩ := LCbl.blocks D L hL h hmax
  have hB : ∀ T ∈ B, T ⊆ LCbl.base D := fun T ht => (hb T ht).1
  have rb := LCbl.rawEq D B hB he
  have rm := LCbl.rawEq (h+1) (LCbl.model h) (LCbl.modelBound h) (Finset.mem_insert_self _ _)
  obtain ⟨s, hs⟩ := LCbl.existFit h
  have hl : h < 2^l := Nat.sInf_mem (s := {j : ℕ | h < 2^j}) ⟨h, Nat.lt_two_pow_self⟩
  have fe : LCbl.Fits (h+1) (LCbl.model h) E := (rm E).mp
    (Nat.sInf_mem (s := {t | LCbl.Raw (h+1) (LCbl.model h) t}) ⟨s, (rm s).mpr hs⟩)
  have hu := (rb _).mpr (LCbl.upper hl hp hh hb fe)
  have fs : LCbl.Fits D B S := (rb S).mp
    (Nat.sInf_mem (s := {t | LCbl.Raw D B t}) ⟨_, hu⟩)
  have hu' : S ≤ (1+E)^l-1 := Nat.sInf_le (s := {t | LCbl.Raw D B t}) hu
  refine ⟨Nat.sInf_le (s := {t | LCbl.Raw (h+1) (LCbl.model h) t})
    ((rm S).mpr (LCbl.lower hB hJ hE hd hc fs)), ?_⟩
  have : 0 < (1+E)^l := by positivity
  omega
