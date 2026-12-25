import Mathlib

open Finset

/-- One maximum per fiber preserves all upper sections, even after further identifications. -/
private theorem fiberMaxima {α β γ : Type} [LinearOrder γ] (I : Finset α) (f : α → β)
    (w : α → γ) :
    ∃ X ⊆ I, Set.InjOn f (↑X : Set α) ∧
      ∀ {δ : Type} [DecidableEq δ] (g : α → δ), (∀ x y, f x = f y → g x = g y) →
        ∀ z, ((X.filter (fun x => z ≤ w x)).image g) =
          ((I.filter (fun x => z ≤ w x)).image g) := by
  classical
  let B := (I.image f).attach
  have hm (b : ↥(I.image f)) : ∃ x ∈ I, f x = b.val ∧
      ∀ y ∈ I, f y = b.val → w y ≤ w x := by
    have ne : (I.filter fun x => f x = b.val).Nonempty := by
      obtain ⟨y,hy,ey⟩ := mem_image.mp b.property
      exact ⟨y,mem_filter.mpr ⟨hy,ey⟩⟩
    obtain ⟨x,hx,best⟩ := exists_max_image _ w ne
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,
      fun y hy e => best y (mem_filter.mpr ⟨hy,e⟩)⟩
  choose pick h using hm
  have sub : B.image pick ⊆ I := by
    intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact (h b).1
  refine ⟨_,sub,?_,?_⟩
  · intro x hx y hy e
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := mem_image.mp hy
    rw [(h b).2.1,(h c).2.1] at e
    exact congrArg pick (Subtype.ext e)
  · intro δ _ g hg z
    apply Subset.antisymm (image_mono g (filter_subset_filter _ sub))
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨hi,hz⟩ := mem_filter.mp hx
    let b : ↥(I.image f) := ⟨f x,mem_image_of_mem f hi⟩
    exact mem_image.mpr ⟨pick b,mem_filter.mpr
      ⟨mem_image_of_mem pick (mem_attach _ b),hz.trans ((h b).2.2 x hi rfl)⟩,
      hg _ _ (h b).2.1⟩

theorem Conjectures.Collatz.ImageFiberMaxima : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => V i x % 2 = 1)).card; let P : ℕ → ℕ → ℕ × ℕ := fun t x => (V t x, J t x); let d : ℕ → ℕ → ℝ := fun j x => (3 : ℝ) ^ J j x / 2 ^ j; let μ : ℕ → ℕ → ℝ := fun A x => (Finset.range (A + 1)).inf' (by simp) (fun j => d j x); ∀ t A : ℕ, ∀ I : Finset ℕ, ∃ X ⊆ I, Set.InjOn (P t) (↑X : Set ℕ) ∧ ∀ z : ℝ, ((X.filter (fun x => z ≤ μ A x)).image (P t)) = ((I.filter (fun x => z ≤ μ A x)).image (P t)) ∧ ∀ r : ℕ, ((X.filter (fun x => z ≤ μ A x)).image (P (t + r))) = ((I.filter (fun x => z ≤ μ A x)).image (P (t + r))))) := by
  intro T V J P _d μ t A I
  obtain ⟨X,s,i,all⟩ := fiberMaxima I (P t) (μ A)
  refine ⟨X,s,i,fun z => ⟨all _ (fun _ _ h => h) z,fun r => all _ ?_ z⟩⟩
  intro x y e
  have js (n x) : J (n+1) x = J n x + if V n x % 2 = 1 then 1 else 0 := by
    simp [J, Finset.range_add_one,Finset.filter_insert]
    split <;> simp_all
  induction r with
  | zero => exact e
  | succ r ih =>
    obtain ⟨v,j⟩ := Prod.mk.inj ih
    change (T (V (t+r) x), J ((t+r)+1) x) = (T (V (t+r) y), J ((t+r)+1) y)
    rw [js,js,v,j]
