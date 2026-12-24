import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Blend
-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0
Once the unused coordinates are fixed, each non-root label degree
uniquely determines one independent coordinate of the box.
-/

open Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter

variable {L n : ℕ} {x y : Box L} {i : I} {j : Option I}

def Offset (S : Block) (m : Box L → I → ℕ) :=
  ∃ p : I → Coord, Set.InjOn p (↑(S.erase 0) : Set I) ∧
    ∀ x y : Box L, (∀ k ∉ (S.erase 0).image p, x k = y k) →
      ∀ i ∈ S.erase 0, (m x i = m y i ↔ x (p i) = y (p i))

def pFive (i : I) : Coord := ⟨i.val,by have := i.isLt; omega⟩

theorem mFive_eq (n : ℕ) (hi : i ≠ 0) (x y : Box L) :
    mFive n x i = mFive n y i ↔ x (pFive i) = y (pFive i) := by
  have hh : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    fin_cases i <;> first | exact (hi rfl).elim | decide
  rcases hh with rfl|rfl|rfl|rfl
  · change 100200*L+(x 1).val = 100200*L+(y 1).val ↔ x 1 = y 1
    rw [Nat.add_left_cancel_iff,Fin.val_inj]
  · change 100400*L+(x 2).val = 100400*L+(y 2).val ↔ x 2 = y 2
    rw [Nat.add_left_cancel_iff,Fin.val_inj]
  · change 100800*L+(x 3).val = 100800*L+(y 3).val ↔ x 3 = y 3
    rw [Nat.add_left_cancel_iff,Fin.val_inj]
  change 101600*L+(x 4).val = 101600*L+(y 4).val ↔ x 4 = y 4
  rw [Nat.add_left_cancel_iff,Fin.val_inj]

theorem offsetFive (n L : ℕ) : Offset five (mFive (L := L) n) :=
  ⟨pFive,fun _ _ _ _ he => Fin.ext (congrArg (fun k : Coord => k.val) he),
    fun x y _ _ hi => mFive_eq n (mem_erase.mp hi).1 x y⟩

def firstCoord (j : Option I) : Coord := match j with
  | none => 1
  | some i => if i = 0 then 1 else pFive i

def pFour (j : Option I) : I → Coord := ![0,firstCoord j,5,6,0]

theorem fc_bound (j : Option I) : (firstCoord j).val ≤ 4 := by
  cases j with
  | none => decide
  | some i => fin_cases i <;> decide

theorem four_nonroot {i : I} : i ∈ four.erase 0 ↔ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

theorem pFour_inj (j : Option I) : Set.InjOn (pFour j) (↑(four.erase 0) : Set I) := by
  have h₅ : firstCoord j ≠ 5 := by
    intro he
    have hb := fc_bound j
    rw [he] at hb
    exact (by decide : ¬ (5:Coord).val ≤ 4) hb
  have h₆ : firstCoord j ≠ 6 := by
    intro he
    have hb := fc_bound j
    rw [he] at hb
    exact (by decide : ¬ (6:Coord).val ≤ 4) hb
  intro i hi l hl he
  rcases four_nonroot.mp hi with rfl|rfl|rfl <;> rcases four_nonroot.mp hl with rfl|rfl|rfl
    <;> first | rfl | exact (h₅ he).elim | exact (h₆ he).elim | exact (h₅ he.symm).elim |
      exact (h₆ he.symm).elim | exact ((show (5:Coord) ≠ 6 by decide) he).elim | exact ((show (6:Coord) ≠ 5 by decide) he).elim

theorem Frame.sharedEq (h : Frame n L) (j : Option I) (x y : Box L)
    (hxy : ∀ k ∉ (four.erase 0).image (pFour j), x k = y k) :
    shared n x j = shared n y j ↔ x (firstCoord j) = y (firstCoord j) := by
  cases j with
  | none =>
    change 115000*L+(x 1).val = 115000*L+(y 1).val ↔ x 1 = y 1
    rw [Nat.add_left_cancel_iff,Fin.val_inj]
  | some i =>
    by_cases hi : i = 0
    · subst i
      have h₂ := hxy 2 (by decide)
      have h₃ := hxy 3 (by decide)
      have h₄ := hxy 4 (by decide)
      change n - Counter.tally x = n - Counter.tally y ↔ x 1 = y 1
      have hx := h.tally x
      have hy := h.tally y
      unfold Counter.tally at *
      rw [h₂,h₃,h₄] at hx ⊢
      omega
    simp only [shared,firstCoord,ite_eq_right hi]
    exact mFive_eq n hi x y

theorem Frame.offsetFour (h : Frame n L) (j : Option I) : Offset four (mFour (L := L) n j) := by
  refine ⟨pFour j,pFour_inj j,fun x y hxy i hi => ?_⟩
  rcases four_nonroot.mp hi with rfl|rfl|rfl
  · exact h.sharedEq j x y hxy
  · change 131000*L+(x 5).val = 131000*L+(y 5).val ↔ x 5 = y 5
    rw [Nat.add_left_cancel_iff,Fin.val_inj]
  change 133000*L+(x 6).val = 133000*L+(y 6).val ↔ x 6 = y 6
  rw [Nat.add_left_cancel_iff,Fin.val_inj]

end GenThree.Counter
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Deleting one coordinate for each block not containing the root is
injective after fixing the block sums. This saves a full factor of
the window length for each deleted coordinate.
-/

open Finset
open scoped Classical
noncomputable section
namespace GenThree.Counter

variable {L n : ℕ} {x y : Box L} {i : I} {S B C D : Block} {P : Family}
  {m : Box L → I → ℕ}

def pivot (B : Block) : I := if h : B.Nonempty then h.choose else 0

theorem pivot_mem (h : B.Nonempty) : pivot B ∈ B := by
  rw [pivot,dite_eq_left h]; exact h.choose_spec

theorem Tiling.nonroot (t : Tiling S P) (hD : D ∈ P) (hr : 0 ∈ D) (hb : B ∈ P.erase D) :
    B ⊆ S.erase 0 := by
  obtain ⟨hn,h⟩ := mem_erase.mp hb
  intro i hi
  exact mem_erase.mpr ⟨fun he => hn (t.unique _ _ h _ hD hi (he.symm ▸ hr)),t.sub h hi⟩

theorem Tiling.selInj (t : Tiling S P) (hD : D ∈ P) (hr : 0 ∈ D) {p : I → Coord}
    (hp : Set.InjOn p (↑(S.erase 0) : Set I)) :
    Set.InjOn (fun B => p (pivot B)) (↑(P.erase D) : Set Block) := by
  intro B hb C hc he
  have h₁ := (mem_erase.mp hb).2
  have h₂ := (mem_erase.mp hc).2
  have h₃ := pivot_mem (t.pos _ h₁)
  have h₄ := pivot_mem (t.pos _ h₂)
  have he' := hp (t.nonroot hD hr hb h₃) (t.nonroot hD hr hc h₄) he
  exact t.unique _ _ h₁ _ h₂ h₃ (he'.symm ▸ h₄)

theorem box_count (E : Finset (Box L)) (U : Finset Coord)
    (h : ∀ x ∈ E, ∀ y ∈ E, (∀ k ∉ U, x k = y k) → x = y) :
    E.card * L^U.card ≤ Fintype.card (Box L) := by
  let f : E × (U → Fin L) → Box L := fun e k => if hk : k ∈ U then e.2 ⟨k,hk⟩ else e.1.val k
  have hf : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,a⟩ ⟨⟨y,hy⟩,b⟩ he
    have ex : x = y := h x hx y hy (by
      intro k hk
      simpa [f,hk] using congrFun he k)
    have ea : a = b := by
      ext ⟨k,hk⟩
      have ek : a ⟨k,hk⟩ = b ⟨k,hk⟩ := by simpa [f,hk] using congrFun he k
      exact congrArg Fin.val ek
    subst y b
    rfl
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    Fintype.card_coe] at hle
  exact hle

theorem Offset.fibre (a : Offset S m) (hr : 0 ∈ S) (t : Tiling S P)
    (E : Finset (Box L))
    (he : ∀ x ∈ E, ∀ y ∈ E, ∀ B ∈ P, degreeOf (m x) B = degreeOf (m y) B) :
    E.card * L^(P.card-1) ≤ Fintype.card (Box L) := by
  obtain ⟨p,hp,hw⟩ := a
  obtain ⟨D,hD,h₀⟩ := t.cover hr
  let U := (P.erase D).image (fun B => p (pivot B))
  have hU : U.card = P.card-1 :=
    (card_image_of_injOn (t.selInj hD h₀ hp)).trans (card_erase_of_mem hD)
  have hs : U ⊆ (S.erase 0).image p := by
    intro k hk
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hk
    exact mem_image_of_mem _ (t.nonroot hD h₀ hb (pivot_mem (t.pos _ (mem_erase.mp hb).2)))
  rw [← hU]
  refine box_count E U fun x hx y hy hxy => ?_
  have ha := hw x y (fun k hk => hxy k (mt (@hs k) hk))
  funext k
  by_cases hk : k ∈ U
  · obtain ⟨B,hb,rfl⟩ := mem_image.mp hk
    have hb' := (mem_erase.mp hb).2
    have hi := pivot_mem (t.pos _ hb')
    have hB := t.nonroot hD h₀ hb
    apply (ha _ (hB hi)).mp
    have he' := he x hx y hy B hb'
    have heq : ∑ i ∈ B.erase (pivot B), m x i = ∑ i ∈ B.erase (pivot B), m y i := by
      refine sum_congr rfl fun i h => ?_
      obtain ⟨hne,hmem⟩ := mem_erase.mp h
      apply (ha i (hB hmem)).mpr
      apply hxy
      intro hu
      obtain ⟨C,hc,ep⟩ := mem_image.mp hu
      have hc' := (mem_erase.mp hc).2
      have hj := pivot_mem (t.pos _ hc')
      have ex := hp (t.nonroot hD h₀ hc hj) (hB hmem) ep
      have eB := t.unique i _ hc' _ hb' (ex ▸ hj) hmem
      exact hne (ex.symm.trans (congrArg pivot eB))
    unfold degreeOf at he'
    rw [← add_sum_erase B (m x) hi,← add_sum_erase B (m y) hi,heq] at he'
    exact Nat.add_right_cancel he'
  exact hxy _ hk

end GenThree.Counter
end
end
