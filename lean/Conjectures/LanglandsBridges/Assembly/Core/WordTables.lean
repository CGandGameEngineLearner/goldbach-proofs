import Conjectures.LanglandsBridges.Assembly.Core.WordSpace
noncomputable section
namespace ExcLabel
open Module
variable {k Γ J P : Type} [Field k] [Group Γ] [Group J] [Group P]
  {n : ℕ} (r : J →* Matrix (Fin n) (Fin n) k)
  (p : J →* P) (δ : Γ →* P) (τ : Γ → k)
  (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
  (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k)

def WordData (S : Finset Γ) (x : Γ → J) :=
  (∀ a ∈ wordSpace r S x, (∀ b ∈ wordSpace r S x, (a*b).trace = 0) → a = 0) ∧
  (∀ g ∈ S, p (x g) = δ g) ∧
  (∀ l ∈ Words S, (r (wordEval x l)).trace = τ l.prod) ∧
  ∀ l (y : Fin l → Γ), (∀ j, y j ∈ S) → ∀ u ∈ inv l, u (fun j => x (y j)) = ev l y u

variable {r p δ τ inv ev}
theorem WordData.pair {S : Finset Γ} {x : Γ → J}
    (h : WordData r p δ τ inv ev S x) (a b : Γ) (ha : a ∈ S) (hb : b ∈ S) :
    (r (x a) * r (x b)).trace = τ (a*b) := by
  simpa [wordEval] using h.2.2.1 [a,b] (by simp [Words,ha,hb])

theorem WordData.table {S : Finset Γ} {x : Γ → J}
    (h : WordData r p δ τ inv ev S x) (hr : Function.Injective r)
    (he : alg J n r (x '' (S : Set Γ)) = wordSpace r S x) :
    Table r p δ τ inv ev S x := by
  have rd : red n (alg J n r (x '' (S : Set Γ))) := by
    rw [he]
    exact ⟨(wordClosed r S x).1,(wordClosed r S x).2,h.1⟩
  refine ⟨rd,h.2.1,fun a ha b hb => h.pair a b ha hb,?_,h.2.2.2⟩
  intro a ha b hb hab
  apply hr
  rw [map_mul]
  have letter (g) (hg : g ∈ S) : r (x g) ∈ alg J n r (x '' (S : Set Γ)) :=
    Submodule.subset_span ⟨_,⟨g,hg,rfl⟩,rfl⟩
  apply row_unique r S x rd (letter _ hab) (rd.2.1 _ (letter _ ha) _ (letter _ hb))
  funext c
  change (r (x (a*b)) * r (x c.val)).trace = (r (x a) * r (x b) * r (x c.val)).trace
  rw [h.pair _ _ hab c.property,mul_assoc]
  symm
  simpa [wordEval,mul_assoc] using h.2.2.1 [a,b,c.val] (by simp [Words,ha,hb,c.property])

theorem cofinalTables (hr : Function.Injective r)
    (reps : ∀ U : Finset Γ, ∃ x, WordData r p δ τ inv ev U x) (U : Finset Γ) :
    ∃ (S : Finset Γ) (x : Γ → J), U ⊆ S ∧ Table r p δ τ inv ev S x := by
  classical
  let sizes : Set ℕ := {d | ∃ (S : Finset Γ) (x : Γ → J),
    WordData r p δ τ inv ev S x ∧ finrank k (wordSpace r S x) = d}
  have hbd : BddAbove sizes := by
    refine ⟨finrank k (Matrix (Fin n) (Fin n) k), ?_⟩
    rintro _ ⟨S,x,_,rfl⟩
    exact Submodule.finrank_le _
  have hne : sizes.Nonempty := by
    obtain ⟨x,hx⟩ := reps U
    exact ⟨_,U,x,hx,rfl⟩
  obtain ⟨_,⟨S,x,hx,rfl⟩,hmax⟩ := hbd.exists_isGreatest_of_nonempty hne
  obtain ⟨T,hT,he⟩ := wordSpan r S x
  let V := U ∪ T.image List.prod
  obtain ⟨y,hy⟩ := reps V
  have prod (l : List Γ) (hl : l ∈ T) : l.prod ∈ V :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
  have rd : red n (alg J n r (wordEval x '' (T : Set (List Γ)))) := by
    rw [← he]
    exact ⟨(wordClosed r S x).1,(wordClosed r S x).2,hx.1⟩
  have le := row_rank r T (wordEval x) (fun l => y l.prod) rd (by
    intro a ha b hb
    rw [hy.pair _ _ (prod a ha) (prod b hb)]
    have hw : a ++ b ∈ Words S := fun g hg =>
      (List.mem_append.mp hg).elim (hT ha g) (hT hb g)
    simpa [wordEval] using hx.2.2.1 _ hw)
  rw [← he] at le
  have incl : alg J n r ((fun l : List Γ => y l.prod) '' (T : Set (List Γ))) ≤
      alg J n r (y '' (V : Set Γ)) := by
    apply Submodule.span_mono
    rintro _ ⟨_,⟨l,hl,rfl⟩,rfl⟩
    exact ⟨_,⟨_,prod l hl,rfl⟩,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le (letters_le r V y)
    ((hmax (show finrank k (wordSpace r V y) ∈ sizes from ⟨V,y,hy,rfl⟩)).trans
      (le.trans (Submodule.finrank_mono incl)))
  exact ⟨V,y,Finset.subset_union_left,hy.table hr eq⟩
end ExcLabel
#print axioms ExcLabel.cofinalTables
