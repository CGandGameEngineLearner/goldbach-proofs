import Conjectures.LanglandsBridges.V3HeightExteriorParabolicWeight
import Conjectures.LanglandsBridges.Assembly.SplitGLPK
import Conjectures.LanglandsBridges.Assembly.TwoSidedSlope

namespace LiuEisenstein
open Conjectures.LanglandsBridges
variable {G K : Type} [Group G] [Field K] {Γ Q : Subgroup G}

/-- The stabilizer input now refers to a zero rectangular block in the actual
rational matrices. The induced rational coordinates are ratios of minors.
Their strict weight order is for inverse translation, not forward translation. -/
theorem minorCosetCoordinates {n : ℕ} (q : Fin n)
    (R : Γ →* (Matrix (Fin (n+1)) (Fin (n+1)) K)ˣ)
    (par : ∀ γ : Γ, γ.val ∈ Q ↔ ∀ i j : Fin (n+1), q.castSucc < i → j ≤ q.castSucc → (R γ).val i j = 0)
    (z : Fin (n+1) → ℤ) (dom : ∀ j : Fin n, z j.succ ≤ z j.castSucc)
    (strict : z q.succ < z q.castSucc) :
    let S := Finset.univ.filter (fun i : Fin (n+1) => q.castSucc < i)
    let J := {T : Finset (Fin (n+1)) // T.card = S.card}
    let idx := fun T : J => T.val.orderEmbOfFin T.property
    let o : J := ⟨S,rfl⟩
    let minor := fun (i : Cosets Γ Q) (T : J) => ((R (i.out⁻¹)).val.submatrix (idx o) (idx T)).det
    ∃ (m : ℕ) (e : Fin m ≃ J) (j₀ : Fin m) (w : Cosets Γ Q → Fin m → K)
      (pivot : Cosets Γ Q → Fin m) (a : Fin m → ℕ),
      e j₀ = o ∧ Function.Injective w ∧ (∀ i, w i (pivot i) = 1) ∧
      (∀ j, w (QuotientGroup.mk (1 : Γ)) j = if j = j₀ then 1 else 0) ∧
      (∀ i, minor i (e (pivot i)) ≠ 0) ∧
      (∀ i j, w i j = minor i (e j) / minor i (e (pivot i))) ∧
      (∀ j, j ≠ j₀ → a j < a j₀) ∧
      ∀ j, (a j₀ : ℤ) - a j = (∑ l ∈ (e j).val, z l) - ∑ l ∈ S, z l := by
  classical
  intro S J idx o minor
  obtain ⟨ρ,hρ,stab,_,_,_,hi⟩ := V3HeightExteriorParabolicWeight n q K
  let e := (Fintype.equivFin J).symm
  let t := e.symm o
  let mat := ((Matrix.reindexRingEquiv K e.symm).toMonoidHom.comp ρ).comp
    ((Units.coeHom _).comp R)
  have entry (g : Γ) (b) : mat g t b = ρ (R g).val o (e b) := by
    change ρ (R g).val (e t) (e b) = _
    rw [show e t = o from e.apply_symm_apply _]
  have stability (g : Γ) : g.val ∈ Q ↔ ∀ b, b ≠ t → mat g t b = 0 := by
    have h : g.val ∈ Q ↔ ∀ i ∈ S, ∀ j ∉ S, (R g).val i j = 0 := by
      rw [par]
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,not_lt]
      exact ⟨fun a i hi j hj => a i j hi hj,fun a i j hi hj => a i hi j hj⟩
    rw [h,(stab (R g)).1]
    constructor
    · intro h b hb
      rw [entry]
      exact h _ (by intro he; exact hb (e.eq_symm_apply.mpr he))
    · intro h T hT
      have hb : e.symm T ≠ t := e.symm.injective.ne hT
      have hh := h _ hb
      rw [entry,e.apply_symm_apply] at hh
      exact hh
  obtain ⟨w,p,inj,piv,form,nz,seed⟩ := cosetFlagRow t mat stability
  let wt := fun b => ∑ l ∈ (e b).val, z l
  let d := Finset.univ.sup' (show (Finset.univ : Finset (Fin (Fintype.card J))).Nonempty from ⟨t,Finset.mem_univ _⟩) wt
  let a := fun j => (d - wt j).toNat
  have cast (j) : (a j : ℤ) = d - wt j := Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_sup' wt (Finset.mem_univ j)))
  have top : wt t = ∑ l ∈ S, z l := by unfold wt; rw [show e t = o from e.apply_symm_apply _]
  have value (i : Cosets Γ Q) (j) : mat (i.out⁻¹) t j = minor i (e j) := by rw [entry,hρ]
  refine ⟨_,e,t,w,p,a,e.apply_symm_apply _,inj,piv,seed,?_,?_,?_,?_⟩
  · intro i; rw [← value]; exact nz i
  · intro i j; rw [← value,← value]; exact form i j
  · intro j hj
    have lt : (∑ l ∈ S, z l) < wt j := hi z dom strict (e j) (by
      intro h; exact hj (e.eq_symm_apply.mpr h))
    have h₁ := cast j
    have h₂ := cast t
    omega
  · intro j
    rw [cast,cast,top]
    unfold wt
    ring

#print axioms minorCosetCoordinates
end LiuEisenstein
