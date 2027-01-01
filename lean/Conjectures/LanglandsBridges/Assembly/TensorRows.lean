import Conjectures.LanglandsBridges.Assembly.CosetRow

namespace LiuEisenstein
noncomputable section
variable {G K : Type} [Group G] [Field K] {Γ Q : Subgroup G} {r d : ℕ}

/-- Tensor the rational representations used by the multiple-row height estimate.
A tensor coordinate is a product, not a concatenation of independently scaled rows. -/
def tensorRows (ρ : Fin r → Γ →* Matrix (Fin d) (Fin d) K)
    {m : ℕ} (e : Fin m ≃ (Fin r → Fin d)) : Γ →* Matrix (Fin m) (Fin m) K where
  toFun g := Matrix.of fun a b => ∏ j, ρ j g (e a j) (e b j)
  map_one' := by
    ext a b
    simp only [Matrix.of_apply, map_one]
    by_cases h : a = b
    · subst b; simp
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp (e.injective.ne h)
      rw [Matrix.one_apply_ne h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  map_mul' g h := by
    ext a b
    simp only [Matrix.of_apply, map_mul, Matrix.mul_apply]
    rw [Fintype.prod_sum (κ := fun _ : Fin r => Fin d)
      (fun j k => ρ j g (e a j) k * ρ j h k (e b j))]
    rw [← e.sum_comp]
    simp only [Finset.prod_mul_distrib]

theorem tensorRows_stabilizer (ρ : Fin r → Γ →* Matrix (Fin d) (Fin d) K)
    (o : Fin d) (stab : ∀ a : Γ, a.val ∈ Q ↔ ∀ j b, b ≠ o → ρ j a o b = 0)
    {m : ℕ} (e : Fin m ≃ (Fin r → Fin d)) (a : Γ) :
    let t := e.symm (fun _ => o)
    a.val ∈ Q ↔ ∀ b, b ≠ t → tensorRows ρ e a t b = 0 := by
  classical
  intro t
  have et : e t = fun _ => o := e.apply_symm_apply _
  have cell (b) : tensorRows ρ e a t b = ∏ j, ρ j a o (e b j) := by
    change (∏ j, ρ j a (e t j) (e b j)) = _
    rw [et]
  rw [stab]
  constructor
  · intro H b hb
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (e.injective.ne hb)
    rw [et] at hj
    rw [cell]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (H _ _ hj)
  · intro H j b hb
    by_contra hn
    have nz (l : Fin r) : ∃ k, ρ l a o k ≠ 0 := by
      by_contra! h
      have h1 : (ρ l a * ρ l (a⁻¹)) o o = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Finset.sum_eq_zero (fun k _ => by rw [h k, zero_mul])] at h1
      exact zero_ne_one h1
    choose k hk using nz
    let x := Function.update k j b
    have xj : x j = b := Function.update_self ..
    have hne : e.symm x ≠ t := by
      intro h
      have eq := congrArg e h
      rw [e.apply_symm_apply, et] at eq
      exact hb (xj.symm.trans (congrFun eq j))
    have hz := H _ hne
    rw [cell, e.apply_symm_apply] at hz
    apply (Finset.prod_ne_zero_iff.mpr ?_) hz
    intro l _
    by_cases h : l = j
    · subst l; rw [xj]; exact hn
    · simpa only [x, Function.update_of_ne h] using hk l

theorem tensorRows_weight (o : Fin d) (a : Fin r → Fin d → ℕ)
    (maximal : ∀ j b, b ≠ o → a j b < a j o)
    {m : ℕ} (e : Fin m ≃ (Fin r → Fin d)) :
    let t := e.symm (fun _ => o)
    let weight := fun b => ∑ j, a j (e b j)
    ∀ b, b ≠ t → weight b < weight t := by
  intro t weight b hb
  have et : e t = fun _ => o := e.apply_symm_apply _
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (e.injective.ne hb)
  rw [et] at hl
  unfold weight
  rw [et]
  apply Finset.sum_lt_sum _ ⟨l,Finset.mem_univ _,maximal l _ hl⟩
  intro j _
  by_cases h : e b j = o
  · rw [h]
  · exact (maximal _ _ h).le

theorem simultaneousFlagRow (ρ : Fin r → Γ →* Matrix (Fin d) (Fin d) K)
    (o : Fin d) (stab : ∀ a : Γ, a.val ∈ Q ↔ ∀ j b, b ≠ o → ρ j a o b = 0)
    (a : Fin r → Fin d → ℕ) (maximal : ∀ j b, b ≠ o → a j b < a j o) :
    ∃ (m : ℕ) (t : Fin m) (w : Cosets Γ Q → Fin m → K) (weight : Fin m → ℕ)
      (e : Fin m ≃ (Fin r → Fin d)) (pivot : Cosets Γ Q → Fin m),
      Function.Injective w ∧ (∀ i, w i (pivot i) = 1) ∧
      (∀ b, w (QuotientGroup.mk (1 : Γ)) b = if b = t then 1 else 0) ∧
      (∀ b, b ≠ t → weight b < weight t) ∧
      (∀ b, weight b = ∑ j, a j (e b j)) ∧
      (∀ i b, w i b = (∏ j, ρ j (i.out⁻¹) o (e b j)) /
        (∏ j, ρ j (i.out⁻¹) o (e (pivot i) j))) ∧
      (∀ i, (∏ j, ρ j (i.out⁻¹) o (e (pivot i) j)) ≠ 0) := by
  let e := (Fintype.equivFin (Fin r → Fin d)).symm
  let t := e.symm (fun _ => o)
  have et : e t = fun _ => o := e.apply_symm_apply _
  obtain ⟨w,p,inj,piv,formula,nz,seed⟩ := cosetFlagRow t (tensorRows ρ e)
    (Q := Q) (fun g => tensorRows_stabilizer ρ o stab e g)
  have h (g : Γ) (b) : tensorRows ρ e g t b = ∏ j, ρ j g o (e b j) := by
    change (∏ j, ρ j g (e t j) (e b j)) = _
    rw [et]
  refine ⟨_,t,w,fun b => ∑ j, a j (e b j),e,p,inj,piv,seed,
    tensorRows_weight o a maximal e,fun _ => rfl,?_,?_⟩
  · intro i b
    simpa only [h] using formula i b
  · intro i
    simpa only [h] using nz i

#print axioms simultaneousFlagRow
#print axioms tensorRows_stabilizer
#print axioms tensorRows_weight
end
end LiuEisenstein
