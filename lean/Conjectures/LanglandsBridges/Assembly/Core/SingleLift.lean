import Conjectures.LanglandsBridges.Assembly.Core.DirectJordan
open LiuJordan
noncomputable section
namespace LiuJordan

/-- Local comparison for a single lift. No global Weil section is needed.
Both output maps can be evaluated in arbitrary simultaneous finite quotients. -/
theorem single_lift {G D W H : Type} [Group G] [Group D] [Group W] [Group H]
    (α : D →* MulAut G) (d : W →* D)
    (a : SemidirectProduct G W (α.comp d) →* SemidirectProduct G D α)
    (ha : ∀ x, (a x).left = x.left)
    (r : SemidirectProduct G W (α.comp d) →* H)
    (X : Realization (SemidirectProduct G D α)) (Y : Realization H)
    (reg : ∃ P : Fin Y.n → Fin Y.n → Poly X.n, ∀ x : SemidirectProduct G D α, ∀ i j,
      (Y.ι (r ⟨x.left,1⟩)).val i j = eval (X.ι x) (P i j))
    (x : SemidirectProduct G W (α.comp d))
    (ht : Semi (Y.ι (r ⟨1,x.right⟩))) :
    Y.part (r x) = r ⟨(X.part (a x)).left,x.right⟩ := by
  let φ := fun g : SemidirectProduct G D α => r ⟨g.left,1⟩
  let τ := r.comp (SemidirectProduct.inr :
    W →* SemidirectProduct G W (α.comp d))
  have hm (g : G) (v : W) : r ⟨g,v⟩ = r ⟨g,1⟩ * τ v := by
    have e : (⟨g,v⟩ : SemidirectProduct G W (α.comp d)) =
        ⟨g,1⟩ * ⟨1,v⟩ := by ext <;> simp
    rw [e,map_mul]
    rfl
  have hpow (l : ℕ) : (r x)^l = φ ((a x)^l) * (τ x.right)^l := by
    rw [← map_pow,← map_pow,← map_pow]
    have he : (x^l).right = x.right^l := map_pow SemidirectProduct.rightHom x l
    unfold φ
    rw [ha,← he]
    exact hm (x^l).left (x^l).right
  exact (X.paired_part Y φ reg _ (τ x.right) (r x) ht hpow).trans (hm _ x.right).symm
end LiuJordan
#print axioms LiuJordan.single_lift
