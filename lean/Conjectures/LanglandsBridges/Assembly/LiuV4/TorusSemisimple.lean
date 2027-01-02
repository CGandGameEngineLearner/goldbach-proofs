import Conjectures.LanglandsBridges.Assembly.LiuV4.TorusContinuous
import Conjectures.LanglandsBridges.Assembly.LiuV4.LeviCompat
namespace LiuGlobalTransfer

set_option maxHeartbeats 9000000
variable {k Γ : Type} [Field k] [IsAlgClosed k] [Group Γ] {n r : ℕ}
    {G : Subgroup (TcV.Mat n k)ˣ} {u : Fin n → TcV.X r}

theorem torusComplete (gm : TcV.Model G u) (W : Set Γ)
    (τ : Γ →* Equiv.Perm (Fin n)) (ρ : Γ → G) : Dual.Complete W τ ρ := by
  classical
  unfold Dual.Complete
  intro stable Y _
  let v : Fin n → Fin n → k := fun i : Fin n => Pi.single i (1:k)
  have step (s : Finset (Fin n)) : ∃ Z, stable Z ∧ Disjoint Y Z ∧ ∀ i ∈ s, v i ∈ Y ⊔ Z := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊥,?_,disjoint_bot_right,by simp⟩
      intro g hg he x hx
      rw [Submodule.mem_bot] at hx
      simp [hx]
    | @insert i s hi ih =>
      obtain ⟨Z,hZ,dis,sub⟩ := ih
      by_cases h : v i ∈ Y ⊔ Z
      · exact ⟨Z,hZ,dis,by simpa using And.intro h sub⟩
      let A := Submodule.span k {v i}
      have ha : stable A := by
        intro g hg he x hx
        obtain ⟨t,ht⟩ := (TcV.classification gm (ρ g).val).mp (ρ g).property
        obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
        apply Submodule.mem_span_singleton.mpr
        refine ⟨(TcV.ev t (u i)).val * c,?_⟩
        rw [ht]
        funext j
        by_cases e : j = i <;> simp [TcV.T,Matrix.mulVec_diagonal,v,Pi.single_apply,e]
      refine ⟨Z ⊔ A,?_,dis.disjoint_sup_right_of_disjoint_sup_left
        (Submodule.disjoint_span_singleton_of_notMem h),?_⟩
      · intro g hg he x hx
        obtain ⟨a,ha',b,hb,rfl⟩ := Submodule.mem_sup.mp hx
        rw [Matrix.mulVec_add]
        exact Submodule.mem_sup.mpr ⟨_,hZ g hg he a ha',_,ha g hg he b hb,rfl⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
        exact (show Y ⊔ Z ≤ Y ⊔ (Z ⊔ A) from sup_le_sup_left le_sup_left _) (sub j hj)
  obtain ⟨Z,hZ,d,sub⟩ := step Finset.univ
  refine ⟨Z,hZ,d,codisjoint_iff.mpr ?_⟩
  apply top_unique
  intro x _
  have hx : x = ∑ i, x i • v i := by
    funext j
    simp [Finset.sum_apply,v,Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (sub i hi)
#print axioms torusComplete
end LiuGlobalTransfer
