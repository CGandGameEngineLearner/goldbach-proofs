import Mathlib
namespace PT
variable {k Γ : Type} [Field k] [Group Γ] {n : ℕ} [NeZero n]
theorem independent {Z : Type} (ρ : Γ →* (Matrix (Fin n) (Fin n) k)ˣ)
    (Φ : Z → (Γ →* kˣ)) (hinj : Function.Injective Φ)
    (T : Z → (Matrix (Fin n) (Fin n) k)ˣ)
    (hT : ∀ z g, (T z).val * (ρ g).val = (Φ z g : k) • ((ρ g).val * (T z).val)) :
    LinearIndependent k (fun z => (T z).val) := by
  classical
  let χ (z : Z) : Γ →* k := (Units.coeHom k).comp (Φ z)
  have hi : Function.Injective χ := by
    intro z w e
    exact hinj (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun e g))
  have li := (linearIndependent_monoidHom Γ k).comp χ hi
  apply linearIndependent_iff'.2
  intro s c hc z hz
  have e (g : Γ) : ∑ a ∈ s, c a • ((Φ a g : k) • (T a).val) = 0 := by
    have h := congrArg (fun x => ((ρ g)⁻¹).val * (x * (ρ g).val)) hc
    simpa only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,hT,mul_smul_comm,
      ← mul_assoc,Units.inv_mul,one_mul,zero_mul,mul_zero] using h
  have f (i j : Fin n) : ∑ a ∈ s, (c a * (T a).val i j) • (χ a : Γ → k) = 0 := by
    funext g
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,χ,MonoidHom.comp_apply,
      Units.coeHom_apply]
    have h := congrArg (fun x => x i j) (e g)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro a _
    ring
  by_contra hne
  apply (T z).isUnit.ne_zero
  ext i j
  exact (mul_eq_zero.mp ((linearIndependent_iff'.mp li) s (fun a => c a * (T a).val i j)
    (f i j) z hz)).resolve_left hne

theorem commonKernel [TopologicalSpace Γ] [TopologicalSpace k] [T2Space k]
    (m : ℕ) (hm : 0 < m) (S : Set (Γ →* kˣ)) (D : Subgroup Γ) (hs : S.Finite)
    (h : ∀ χ ∈ S, Continuous (fun g => (χ g : k)) ∧
        (∀ g, χ g ^ m = 1) ∧ D ≤ χ.ker) :
    ∃ N : Subgroup Γ, N.Normal ∧ IsOpen (N : Set Γ) ∧ N.FiniteIndex ∧
        D ≤ N ∧ ∀ χ ∈ S, N ≤ χ.ker := by
  classical
  letI := hs.to_subtype
  let N := ⨅ χ : S, χ.val.ker
  let T := (Polynomial.nthRootsFinset m (1 : k) : Set k)
  have ft : T.Finite := Finset.finite_toSet _
  have ht (χ : S) (g : Γ) : (χ.val g : k) ∈ T := by
    apply (Polynomial.mem_nthRootsFinset hm _).mpr
    rw [← Units.val_pow_eq_pow_val,(h _ χ.property).2.1,Units.val_one]
  have ho (χ : S) : IsOpen (χ.val.ker : Set Γ) := by
    have e : (χ.val.ker : Set Γ) = (fun g => (χ.val g : k)) ⁻¹' (T \ {1})ᶜ := by
      ext g
      change χ.val g = 1 ↔ ¬ ((χ.val g : k) ∈ T ∧ (χ.val g : k) ∉ ({1} : Set k))
      exact ⟨fun he hbad => hbad.2 (by simp [he]), fun he => Units.ext
        (Classical.byContradiction fun hn => he ⟨ht χ g,hn⟩)⟩
    rw [e]
    exact ft.sdiff.isClosed.isOpen_compl.preimage (h _ χ.property).1
  have hi (χ : S) : χ.val.ker.FiniteIndex := by
    haveI : Finite T := ft.to_subtype
    let f : χ.val.range → T := fun y => ⟨(y.val : k), by
      obtain ⟨x,hx⟩ := y.property
      rw [← hx]
      exact ht _ _⟩
    haveI : Finite χ.val.range := Finite.of_injective f
      (fun _ _ e => Subtype.ext (Units.ext (congrArg Subtype.val e)))
    exact Subgroup.finiteIndex_ker _
  refine ⟨N,?_,?_,Subgroup.finiteIndex_iInf (f := fun χ : S => χ.val.ker) hi,
    le_iInf fun χ => (h _ χ.property).2.2,fun χ hχ => iInf_le (fun t : S => t.val.ker) ⟨χ,hχ⟩⟩
  · constructor
    intro g hg a
    simp only [N,Subgroup.mem_iInf,MonoidHom.mem_ker] at hg ⊢
    intro χ
    simp [hg χ]
  · rw [show (N : Set Γ) = ⋂ χ : S, (χ.val.ker : Set Γ) by ext; simp [N,Subgroup.mem_iInf]]
    exact isOpen_iInter_of_finite ho
end PT
