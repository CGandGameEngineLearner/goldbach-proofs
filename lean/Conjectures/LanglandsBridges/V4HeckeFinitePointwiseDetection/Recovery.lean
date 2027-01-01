import Mathlib
namespace HFD
variable {A : Type} [Group A]

theorem collect {m : ℕ} (v : A → A → ℂ) (pt : A) (f : A → ℂ)
    (z : Fin m → ℂ) (b : Fin m → A)
    (he : ∀ x g, (∑ j, z j * v g (x*b j)) = v g pt * f x)
    (h : A → ℂ) (hh : h∈Submodule.span ℂ (Set.range v)) :
    ∀ x, (∑ j, z j * h (x*b j)) = h pt * f x := by
  intro x
  induction hh using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    exact he x g
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hp,hq,add_mul]
  | smul c p _ hp =>
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [mul_assoc,← hp, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem vanish (f : A → ℂ) (rad : A → Prop) (S : Finset A → Finset A)
    (hs : ∀ W, (S W).Nonempty ∧ ∀ a∈S W, rad a)
    (he : ∀ W : Finset A, ∀ x∈W, ∀ y, rad y → (∑ a∈S W, f (a*y*x)) = 0)
    (h : A → ℂ) (hh : h ∈ Submodule.span ℂ (Set.range fun g : A => fun x => f (x*g))) (x : A) :
    ∃ W : Finset A, W.Nonempty ∧ (∀ a∈W, rad a) ∧
      ∀ y, rad y → (∑ a∈W, h (a*y*x)) = 0 := by
  classical
  have aux : ∃ L : Finset A, ∀ W : Finset A, L ⊆ W → ∀ y, rad y → (∑ a∈S W, h (a*y*x)) = 0 := by
    induction hh using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g,rfl⟩ := hu
      refine ⟨{x*g},?_⟩
      intro W hw y hy
      simpa only [mul_assoc] using he W (x*g) (hw (Finset.mem_singleton_self _)) y hy
    | zero => exact ⟨∅,fun _ _ _ _ => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨L,hL⟩ := hu
      obtain ⟨L',hL'⟩ := hv
      refine ⟨L ∪ L',?_⟩
      intro W hw y hy
      rw [Finset.union_subset_iff] at hw
      simp only [Pi.add_apply, Finset.sum_add_distrib, hL W hw.1 y hy, hL' W hw.2 y hy, add_zero]
    | smul c u _ hu =>
      obtain ⟨L,hL⟩ := hu
      refine ⟨L,?_⟩
      intro W hw y hy
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hL W hw y hy,mul_zero]
  obtain ⟨W,hW⟩ := aux
  exact ⟨S W,(hs W).1,(hs W).2,hW W (Finset.Subset.refl W)⟩
end HFD