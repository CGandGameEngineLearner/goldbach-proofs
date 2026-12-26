import Conjectures.TriangleLogSaving.Oh04.Dual

namespace OI
open Finset OE

private lemma coords (g : Four →ₗ[ℝ] ℝ) :
    ∃ a b c d : ℝ, ∀ x y z t : ℝ, g (x,y,z,t) = a*x + b*y + c*z + d*t := by
  refine ⟨g (1,0,0,0), g (0,1,0,0), g (0,0,1,0), g (0,0,0,1), ?_⟩
  intro x y z t
  have he : ((x,y,z,t) : Four) = x • ((1,0,0,0) : Four) + y • ((0,1,0,0) : Four) +
      z • ((0,0,1,0) : Four) + t • ((0,0,0,1) : Four) := by
    ext <;> simp
  rw [he]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

def wb (a : ℝ) (A : Finset ℕ) (x : ℕ) := if x ∈ A then a else 0

theorem weights {A B C U : Finset ℕ}
    (hx : ∃ x ∈ U, x ∈ A ∧ x ∈ B ∧ x ∈ C)
    (hy : ∃ y ∈ D, y ∉ U ∧ y ∉ A ∧ y ∉ B ∧ y ∉ C)
    (hu : U ⊆ D)
    (hn : ¬ ∃ m : ℕ → ℝ, (∀ i ∈ D, 0 < m i) ∧ lin A m = 0 ∧ lin B m = 0 ∧
      lin C m = 0 ∧ lin U m = 0) :
    ∃ a b c d : ℝ, 0 < a * lin A 1 + b * lin B 1 + c * lin C 1 + d * lin U 1 ∧
      a+b+c+d = 0 ∧ ∀ i ∈ D, wb a A i + wb b B i + wb c C i + wb d U i ≤ 0 := by
  let L := (functional A).prod ((functional B).prod ((functional C).prod (functional U)))
  obtain ⟨g,hg,hi⟩ := linear_sep L (by
    rintro ⟨m,hm,he⟩
    change (lin A m,lin B m,lin C m,lin U m) = ((0,0,0,0) : Four) at he
    exact hn ⟨m,hm,by simpa only [Prod.mk.injEq] using he⟩)
  obtain ⟨a,b,c,d,h⟩ := coords g
  have he (i : ℕ) (h' : i ∈ D) :
      0 ≤ a*sign A i + b*sign B i + c*sign C i + d*sign U i := by
    have e := hi i h'
    change 0 ≤ g (functional A (Pi.single i 1), functional B (Pi.single i 1),
      functional C (Pi.single i 1), functional U (Pi.single i 1)) at e
    rw [h, functional_single A h', functional_single B h', functional_single C h',
      functional_single U h'] at e
    exact e
  have hz : a+b+c+d=0 := by
    obtain ⟨x,hxu,hxa,hxb,hxc⟩ := hx
    obtain ⟨y,hy',hyu,hya,hyb,hyc⟩ := hy
    have e := he _ (hu hxu)
    have f := he _ hy'
    simp [sign,hxu,hxa,hxb,hxc] at e
    simp [sign,hyu,hya,hyb,hyc] at f
    linarith
  refine ⟨a,b,c,d,?_,hz,?_⟩
  · change 0 < g (lin A 1,lin B 1,lin C 1,lin U 1) at hg
    rwa [h] at hg
  · intro i e
    have eq (a : ℝ) (S : Finset ℕ) : a*sign S i = a - 2*wb a S i := by
      unfold sign wb
      split <;> ring
    have e' := he i e
    simp only [eq] at e'
    linarith
end OI
