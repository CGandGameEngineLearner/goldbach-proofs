import Conjectures.TriangleLogSaving.Gr07.Synth

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace OrbitH

open scoped Topology

theorem allWeights {v : V} {Z : Finset ℤ} {n : ℕ} {E : Finset ℕ}
    (hz : ∀ x ∈ wide v Z, 1 ≤ x - S v ∧ x + S v < n)
    (hp : 0 < B v) (hne : Z.Nonempty)
    (hi : ∀ x ∈ Z, ∀ b ∈ wings v, ∀ z ∈ Z, ∀ a ∈ wings v, x+b = z+a → x=z ∧ b=a)
    (hl : ∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E)
    (b : Fin 4 → ℝ) (hb : ∀ i, 0 ≤ b i) (u : ℕ → ℝ)
    (hu : ∀ x ∈ E, u x = ∑ i, b i * panel n v Z i x) (hu' : ∃ x ∈ E, 0 < u x) :
    let P := front n (S v) (wide v Z)
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
(∃ C v, rep u C v) ∧ ∀ C f, rep u C f → v.k ≤ (C.filter fun j => f j < 0).card := by
  have hpos : 0 < ∑ i, b i := by
    by_contra! h
    have hzero (i : Fin 4) : b i = 0 := le_antisymm
      ((single_le_sum (s:=univ) (f:=b) (fun j _ => hb j) (mem_univ i)).trans h) (hb i)
    obtain ⟨x,hx,hx'⟩ := hu'
    simp [hu x hx,hzero] at hx'
  let a : Fin 4 → ℕ := ![4*v.k,40*v.k,400*v.k,2000*v.k]
  have ha : ∀ i, 2*v.k ≤ a i := by intro i; fin_cases i <;> norm_num [a] <;> omega
  have he : ∀ i, Even (a i) := by
    intro i
    rw [Nat.even_iff]
    fin_cases i <;> norm_num [a] <;> omega
  have hd : ∀ i, D v i = (2*(a i:ℤ)+1)*B v := by
    intro i
    unfold D B
    congr 1
    fin_cases i <;> norm_num [a,ds] <;> ring
  exact synth (v:=v) (Z:=Z) (n:=n) hz hp hne hi hl v.k a ha he id hd b hpos u hu
end OrbitH
