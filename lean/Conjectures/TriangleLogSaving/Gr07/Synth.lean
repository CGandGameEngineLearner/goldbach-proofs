import Conjectures.TriangleLogSaving.Gr07.Board
import Conjectures.TriangleLogSaving.Gr07.Signed

-- Adapted from our GB04 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

-- The cast and reflection identify the integer indicator, as in our GB03 pair proof.
private theorem front_wide {v : V} {Z : Finset ℤ} {n : ℕ}
    (hz : ∀ x ∈ wide v Z, 1 ≤ x - S v ∧ x + S v < n)
    (hp : 0 < B v)
    (hi : ∀ x ∈ Z, ∀ b ∈ wings v, ∀ z ∈ Z, ∀ a ∈ wings v, x+b = z+a → x=z ∧ b=a) :
    let P := front n (S v) (wide v Z)
    let Pz := P.image (fun x => (x:ℤ))
    let f := fun u : ℤ => sumInd Z (n-u)
    ∀ u, sumInd Pz u = f (u+S v+B v)+f (u+S v-B v) := by
  intro P Pz f u
  let y := (n:ℤ)-u-S v
  have ep : u ∈ Pz ↔ ∃ x ∈ P, u = (x:ℤ) := by
    simp [Pz,Finset.bind_def,eq_comm]
  have wideP : u ∈ Pz ↔ y ∈ wide v Z := by
    rw [ep]
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
      have := hz z hz'
      have eq : y=z := by unfold y; unfold face at e; omega
      rwa [eq]
    · intro hy
      have := hz _ hy
      refine ⟨_,mem_image_of_mem (fun x => face n (x+S v)) hy,?_⟩
      unfold face y at *
      omega
  have pm : B v ∈ wings v := by simp [wings]
  have mn : -B v ∈ wings v := by simp [wings]
  have dec : u ∈ Pz ↔ y-B v ∈ Z ∨ y+B v ∈ Z := by
    rw [wideP]
    constructor
    · intro hy
      obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
      obtain ⟨b,hb,e⟩ := mem_image.mp hxy
      simp only [wings,mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl
      · exact Or.inl (by rwa [← e,add_sub_cancel_right])
      exact Or.inr (by rw [show y+B v = x by omega]; exact hx)
    · rintro (h|h)
      · exact mem_biUnion.mpr ⟨_,h,mem_image.mpr ⟨_,pm,by omega⟩⟩
      exact mem_biUnion.mpr ⟨_,h,mem_image.mpr ⟨_,mn,by omega⟩⟩
  have bad (l : y-B v ∈ Z) (r : y+B v ∈ Z) : False := by
    have := (hi _ l _ pm _ r _ mn (by omega)).2
    omega
  unfold f sumInd
  rw [show (n:ℤ)-(u+S v+B v) = y-B v by unfold y; omega,
    show (n:ℤ)-(u+S v-B v) = y+B v by unfold y; omega]
  by_cases h : y-B v ∈ Z
  · simp [dec,h,show y+B v ∉ Z from bad h]
  simp [dec,h]

theorem synth {ι : Type*} [Fintype ι] [Nonempty ι] {v : V} {Z : Finset ℤ} {n : ℕ}
    {E : Finset ℕ} (hz : ∀ x ∈ wide v Z, 1 ≤ x - S v ∧ x + S v < n)
    (hp : 0 < B v) (hne : Z.Nonempty)
    (hi : ∀ x ∈ Z, ∀ b ∈ wings v, ∀ z ∈ Z, ∀ a ∈ wings v, x+b = z+a → x=z ∧ b=a)
    (hl : ∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E)
    (k : ℕ) (a : ι → ℕ) (ha : ∀ i, 2*k ≤ a i) (he : ∀ i, Even (a i))
    (idx : ι → Fin 4) (hd : ∀ i, D v (idx i) = (2*(a i:ℤ)+1)*B v)
    (b : ι → ℝ) (hb : 0 < ∑ i, b i) (u : ℕ → ℝ)
    (hu : ∀ x ∈ E, u x = ∑ i, b i * panel n v Z (idx i) x) :
    let P := front n (S v) (wide v Z)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
(∃ C v, rep u C v) ∧ ∀ C v, rep u C v → k ≤ (C.filter fun j => v j < 0).card := by
  intro P cv ind Pz Ez ext rep
  let f := fun z : ℤ => sumInd Z (n-z)
  have hn : Pz.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    have hy : x+B v ∈ wide v Z :=
      mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (by simp [wings] : B v ∈ wings v)⟩
    have hz' : face n (x+B v+S v) ∈ P := mem_image_of_mem _ hy
    exact ⟨(face n (x+B v+S v):ℤ),by simp only [Pz,Finset.bind_def]; simpa using hz'⟩
  have ee (z : ℤ) : z ∈ Ez ↔ ∃ x ∈ E, z = (x:ℤ) := by simp [Ez,Finset.bind_def,eq_comm]
  apply signed Pz f (S v) (B v) hn hp (front_wide hz hp hi) k a ha he b hb (ext u)
  intro z
  have c (i : ι) :
      f (z+(2*(a i:ℤ)+1)*B v) + f (z-(2*(a i:ℤ)+1)*B v) =
      mark Z v (idx i) (n-z) := by
    rw [← hd i]
    unfold f sumInd mark col
    rw [show (n:ℤ)-(z+D v (idx i)) = (n:ℤ)-z-D v (idx i) by omega,
        show (n:ℤ)-(z-D v (idx i)) = (n:ℤ)-z+D v (idx i) by omega]
  simp_rw [c]
  unfold ext
  split
  · rename_i h
    obtain ⟨x,hx,rfl⟩ := (ee _).mp h
    rw [Int.toNat_natCast]
    exact hu _ hx
  rename_i h
  symm
  apply sum_eq_zero
  intro i _
  have bad (d : ℤ) (hd : d ∈ arms v) : (n:ℤ)-z-d ∉ Z := by
    intro hm
    obtain ⟨x,hx,e⟩ := hl _ hm _ hd
    exact h ((ee _).mpr ⟨x,hx,by omega⟩)
  have p := bad (D v (idx i)) (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have q := bad (-D v (idx i)) (mem_union_right _ (mem_image_of_mem (fun j => -D v j) (mem_univ (idx i))))
  rw [sub_neg_eq_add] at q
  simp [mark,col,p,q]

end OrbitH
