import Conjectures.TriangleLogSaving.Gb04.PairCard

-- Adapted from our GB03 with original credits.
open Finset
open scoped Classical
noncomputable section
namespace ReedK
open PairAux

theorem pairOK {N m : ℕ} {v : V} {U : USet} {t : Picks} (h : Ready N m v U t) {E : Finset ℕ}
   (hz : ∀ x ∈ wide v (board v U t), 1 ≤ x - S v ∧ x + S v < spanN v)
   (hl : ∀ x ∈ board v U t, ∀ d ∈ arms v, x+d ∈ mirror (spanN v) E)
   (cov : ∀ r : ℤ, (∀ x ∈ core v U t, x+r ∈ mirror (spanN v) E) → r ∈ arms v)
   (w : ℕ → ℝ)
   (hw : ∀ x ∈ E, 2*w x = panel (spanN v) v (board v U t) 3 x + panel (spanN v) v (board v U t) 4 x) :
   let P := front (spanN v) (S v) (wide v (board v U t))
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
let pair := fun w : ℕ → ℝ =>
 ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
   ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
   ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)
pair w := by
  intro P ind Pz Ez ext tr pair
  let n : ℤ := spanN v
  let X := wide v (board v U t)
  have ep (z : ℤ) : z ∈ Pz ↔ ∃ x ∈ P, z = (x:ℤ) := by
    simp [Pz,Finset.bind_def,eq_comm]
  have ee (z : ℤ) : z ∈ Ez ↔ ∃ x ∈ E, z = (x:ℤ) := by
    simp [Ez,Finset.bind_def,eq_comm]
  have mir (z : ℤ) : z ∈ Ez ↔ n-z ∈ mirror (spanN v) E := by
    rw [ee]
    unfold mirror
    simp only [Set.mem_ofPred_eq,n,sub_right_inj]
  have frontZ (z : ℤ) : z ∈ Pz ↔ n-z-S v ∈ X := by
    rw [ep]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have hy' := hz y hy
      rw [show n-(face (spanN v) (y+S v):ℤ)-S v = y by unfold n face; omega]
      exact hy
    · intro hy
      have hy' := hz _ hy
      refine ⟨_,mem_image_of_mem (fun y => face (spanN v) (y+S v)) hy,?_⟩
      unfold face
      unfold n at *
      omega
  have moves (k : ℤ) : tr k ↔ S v-k = midR v ∨ S v-k = -midR v := by
    rw [← armTest v h.ds h.kp]
    constructor
    · intro hk b hb
      refine cov _ fun x hx => ?_
      have hy : x+b ∈ X := mem_biUnion.mpr ⟨x,mem_insert_of_mem hx,mem_image_of_mem _ hb⟩
      have hp : n-(x+b)-S v ∈ Pz := (frontZ _).mpr (by
        rw [show n-(n-(x+b)-S v)-S v = x+b by omega]; exact hy)
      have he := (mir _).mp (hk _ hp)
      rwa [show x+(b+(S v-k)) = n-(n-(x+b)-S v+k) by omega]
    · intro hk p hp
      apply (mir _).mpr
      obtain ⟨x,hx,hy⟩ := mem_biUnion.mp ((frontZ _).mp hp)
      obtain ⟨b,hb,he⟩ := mem_image.mp hy
      rw [show n-(p+k) = x+(b+(S v-k)) by omega]
      exact hl _ hx _ (hk _ hb)
  let j := S v - midR v
  let k := S v + midR v
  have hp := midPos v h.ds
  have hj : tr j := (moves j).mpr (by unfold j; omega)
  have hk : tr k := (moves k).mpr (by unfold k; omega)
  have mj (z : ℤ) : z-j ∈ Pz ↔ n-z-midR v ∈ X := by
    rw [frontZ, show n-(z-j)-S v = n-z-midR v by unfold j; omega]
  have mk (z : ℤ) : z-k ∈ Pz ↔ n-z+midR v ∈ X := by
    rw [frontZ, show n-(z-k)-S v = n-z+midR v by unfold k; omega]
  refine ⟨j,k,by unfold j k; omega,hj,hk,?_,?_,?_⟩
  · intro l htr
    have := (moves l).mp htr
    unfold j k
    omega
  · apply two h n
    intro z
    have im (a : ℤ) : z ∈ Pz.image (fun x => x+a) ↔ z-a ∈ Pz := by
      simp [sub_eq_add_neg]
    rw [mem_inter,im,im,mj,mk]
  · intro z
    by_cases he : z ∈ Ez
    · obtain ⟨x,hx,rfl⟩ := (ee _).mp he
      rw [show ext w (x:ℤ) = w x by simp [ext,he],hw x hx]
      unfold panel
      rw [← readWide h]
      simp only [ind,mj,mk,n,X]
    · have hno (l : ℤ) (ht : tr l) : z-l ∉ Pz := by
        intro hm
        exact he (by simpa using ht _ hm)
      simp [ext,he,ind,hno j hj,hno k hk]

end ReedK
