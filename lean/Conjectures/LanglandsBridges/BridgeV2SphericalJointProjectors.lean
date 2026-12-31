import Mathlib

lemma dec284 {k W I : Type} [Field k] [IsAlgClosed k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (A : I → Module.End k W) (hs : ∀ i, (A i).IsSemisimple)
    (hc : ∀ i j, Commute (A i) (A j)) :
    ∃ (n : ℕ) (c : Fin n → I → k) (D : Fin n → Submodule k W),
      Function.Injective c ∧ (∀ j, D j ≠ ⊥) ∧
      (∀ j x, x ∈ D j ↔ ∀ i, A i x = c j i • x) ∧ DirectSum.IsInternal D := by
  classical
  let B := fun a : I → k => ⨅ i, (A i).maxGenEigenspace (a i)
  have hi : iSupIndep B :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A
      (fun i j => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i))
  have ht : iSup B = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo A
      (fun i j => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i))
      (fun i => Module.End.iSup_maxGenEigenspace_eq_top (A i))
  let S := {a : I → k // B a ≠ ⊥}
  let _ : Fintype S := hi.fintypeNeBotOfFiniteDimensional
  let e := (Fintype.equivFin S).symm
  let c := fun j => (e j).val
  have he : Function.Injective c := Subtype.val_injective.comp e.injective
  refine ⟨Fintype.card S,c,B ∘ c,he,(fun j => (e j).property),?_,?_⟩
  · intro j x
    change x ∈ (⨅ i, (A i).maxGenEigenspace (c j i)) ↔ _
    rw [Submodule.mem_iInf]
    apply forall_congr'
    intro i
    rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr (hs i)).maxGenEigenspace_eq_eigenspace]
    exact Module.End.mem_eigenspace_iff
  · apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    refine ⟨hi.comp he,top_unique ?_⟩
    rw [← ht]
    apply iSup_le
    intro a
    by_cases ha : B a = ⊥
    · rw [ha];exact bot_le
    · obtain ⟨j,hj⟩ := e.surjective (⟨a,ha⟩ : S)
      have hx : c j = a := congrArg Subtype.val hj
      exact (congrArg B hx).ge.trans (le_iSup (B ∘ c) j)

open DirectSum in
lemma proj284 {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    {n : ℕ} (D : Fin n → Submodule k W) (hD : DirectSum.IsInternal D) :
    ∃ P : Fin n → Module.End k W, (∀ x, ∑ j, P j x = x) ∧
      (∀ j x, P j x ∈ D j) ∧
      (∀ j l x, x ∈ D l → P j x = if j = l then x else 0) := by
  classical
  let _ : DirectSum.Decomposition D := hD.chooseDecomposition
  let P (j : Fin n) : Module.End k W := (D j).subtype.comp
    ((DirectSum.component k (Fin n) (fun i => ↥(D i)) j).comp (decomposeLinearEquiv D).toLinearMap)
  have hp (j : Fin n) (x : W) : P j x = (decompose D x j : W) := rfl
  refine ⟨P,?_,fun j x => (decompose D x j).property,?_⟩
  · intro x
    simp_rw [hp]
    refine Eq.trans ?_ (sum_support_decompose D x)
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have h : decompose D x i = 0 := by simpa using hi
    rw [h]
    rfl
  · intro j l x hx
    rw [hp]
    by_cases h : j = l
    · subst j
      rw [ite_eq_left rfl,decompose_of_mem_same D hx]
    · rw [ite_eq_right h,decompose_of_mem_ne D hx (Ne.symm h)]

set_option maxHeartbeats 3500000 in

theorem Conjectures.LanglandsBridges.BridgeV2SphericalJointProjectors : (by
  classical
  exact
    ∀ (k W V I : Type) [Field k] [IsAlgClosed k]
      [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      [AddCommGroup V] [Module k V]
      (e : W →ₗ[k] V) (A : I → Module.End k W) (T : I → Module.End k V),
    Function.Injective e → (∀ i x, T i (e x) = e (A i x)) →
    (∀ i, (A i).IsSemisimple) → (∀ i j, Commute (A i) (A j)) →
    ∃ (n : ℕ) (c : Fin n → I → k) (π : Fin n → Module.End k V),
      Function.Injective c ∧
      (∀ j, ∃ x : W, x ≠ 0 ∧ ∀ i, A i x = c j i • x) ∧
      (∀ x : W, ∑ j, π j (e x) = e x) ∧
      (∀ j y, π j y ∈ LinearMap.range e) ∧
      (∀ j l y, π j (π l y) = if j = l then π l y else 0) ∧
      (∀ j i x, π j (T i (e x)) = T i (π j (e x))) ∧
      (∀ j i y, T i (π j y) = c j i • π j y) ∧
      (∀ j x, π j (e x) = e x ↔ ∀ i, A i x = c j i • x)) := by
  classical
  intro k W V I _ _ _ _ _ _ _ e A T hi he hs hc
  obtain ⟨n,c,D,ci,dn,dm,dd⟩ := dec284 A hs hc
  obtain ⟨P,sp,mp,pp⟩ := proj284 D dd
  obtain ⟨l,hl⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have le (x) : l (e x) = x := LinearMap.congr_fun hl x
  let π := fun j => e.comp ((P j).comp l)
  have pe (j x) : π j (e x) = e (P j x) := by simp [π,le]
  have ap (j i x) : A i (P j x) = c j i • P j x := (dm _ _).mp (mp j x) i
  refine ⟨n,c,π,ci,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    obtain ⟨x,hx,h⟩ := (Submodule.ne_bot_iff _).mp (dn j)
    exact ⟨x,h,(dm _ _).mp hx⟩
  · intro x
    simp_rw [pe]
    rw [← map_sum,sp]
  · exact fun j y => ⟨P j (l y),rfl⟩
  · intro j t y
    change π j (e (P t (l y))) = if j = t then e (P t (l y)) else 0
    rw [pe,pp j t _ (mp t _)]
    split <;> simp
  · intro j i x
    rw [he,pe,pe,he]
    have H : P j (A i x) = c j i • P j x := by
      conv => lhs; rw [← sp x]
      rw [map_sum,map_sum]
      rw [Finset.sum_eq_single j]
      · rw [ap,map_smul,pp j j _ (mp j x),if_pos rfl]
      · intro t _ ht
        rw [ap,map_smul,pp j t _ (mp t x),if_neg (Ne.symm ht),smul_zero]
      · simp
    rw [H,ap]
  · intro j i y
    change T i (e (P j (l y))) = c j i • e (P j (l y))
    rw [he,ap,map_smul]
  · intro j x
    rw [pe,hi.eq_iff,← dm]
    exact ⟨fun h => h ▸ mp j x,fun h => by simpa using pp j j x h⟩
