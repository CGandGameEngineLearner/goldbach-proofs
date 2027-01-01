import ReductionGoal118
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
noncomputable section
open MvPolynomial
variable {K : Type} [Field K] {n : ℕ} (g : MatGroup n K)
  {U H : Subgroup (MatGroup n K)}

def pull (H : Subgroup (MatGroup n K)) := H.comap (MulAut.conj g).toMonoidHom
theorem mem (x : MatGroup n K) : x ∈ pull g H ↔ g * x * g⁻¹ ∈ H := Iff.rfl
theorem cancel : pull g⁻¹ (pull g H) = H := by
  ext x
  rw [mem,mem,show g * (g⁻¹ * x * (g⁻¹)⁻¹) * g⁻¹ = x by group]
theorem mono (h : U ≤ H) : pull g U ≤ pull g H := fun _ hx => h hx
theorem closed (h : ZClosed H) : ZClosed (pull g H) := by
  intro x hx
  rw [mem]
  apply h
  intro p hp
  rw [← InnerForms.change_ev]
  exact hx _ fun y hy => by rw [InnerForms.change_ev]; exact hp _ hy
theorem irr (h : ZIrreducible H) : ZIrreducible (pull g H) := by
  let f := InnerForms.changeVars g⁻¹ g
  have e (x : MatGroup n K) (p : Reg n K) :
      eval (entriesInv (g*x*g⁻¹)) (f p) = eval (entriesInv x) p := by
    unfold f
    rw [InnerForms.change_ev,show g⁻¹ * (g*x*g⁻¹) * g = x by group]
  intro p q hp hq
  obtain ⟨x,hx,hpx⟩ := hp
  obtain ⟨y,hy,hqy⟩ := hq
  obtain ⟨z,hz,hp',hq'⟩ := h (f p) (f q) ⟨_,(mem g x).mp hx,by rwa [e]⟩
    ⟨_,(mem g y).mp hy,by rwa [e]⟩
  refine ⟨g⁻¹*z*g,?_,?_,?_⟩
  · rwa [mem,show g*(g⁻¹*z*g)*g⁻¹ = z by group]
  · exact (InnerForms.change_ev g⁻¹ g z p) ▸ hp'
  · exact (InnerForms.change_ev g⁻¹ g z q) ▸ hq'
theorem solv (h : Group.IsSolvable H) : Group.IsSolvable (pull g H) := by
  let f : pull g H →* H :=
    ((MulAut.conj g).toMonoidHom.comp (pull g H).subtype).codRestrict H (fun x => x.property)
  exact Group.isSolvable_of_isSolvable_injective (f := f)
    fun _ _ e => Subtype.ext ((MulAut.conj g).injective (congrArg Subtype.val e))

theorem normal (h : NormalIn U H) : NormalIn (pull g U) (pull g H) := by
  refine ⟨mono g h.1,fun a ha x hx => ?_⟩
  change MulAut.conj g (a*x*a⁻¹) ∈ U
  rw [map_mul,map_mul,map_inv]
  exact h.2 _ ha _ hx

theorem nil_conj {R : Type} [Ring R] (u : Rˣ) (x : R) (hx : IsNilpotent x) :
    IsNilpotent (u.val * x * (u⁻¹).val) := by
  obtain ⟨d,hd⟩ := hx
  have e (m : ℕ) : (u.val * x * (u⁻¹).val)^m = u.val * x^m * (u⁻¹).val := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,ih,pow_succ]; simp [mul_assoc]
  exact ⟨d,by rw [e,hd,mul_zero,zero_mul]⟩

theorem unip (h : AllUnipotent U) : AllUnipotent (pull g U) := by
  intro x hx
  have e := nil_conj g⁻¹ _ (h (g*x*g⁻¹) hx)
  rw [mul_sub,sub_mul,mul_one] at e
  change IsNilpotent ((g⁻¹ * (g*x*g⁻¹) * (g⁻¹)⁻¹).val - (g⁻¹ * (g⁻¹)⁻¹).val) at e
  rwa [show g⁻¹ * (g*x*g⁻¹) * (g⁻¹)⁻¹ = x by group,mul_inv_cancel] at e
#print axioms unip
