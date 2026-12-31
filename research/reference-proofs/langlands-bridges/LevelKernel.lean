import Mathlib
namespace V1Assembly.TraceRoute
variable {E Q I : Type} [Group E] [TopologicalSpace E] [CommGroup Q] [Fintype I]
    {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

def LevelKernel (Ka : Subgroup E) (β : E →* Q) (p : E →* (∀ i, G i))
    (χ : E →* ℂˣ) (f : ∀ i, G i → ℂ) : Prop :=
  ∃ (A D B : Type) (_ : CommGroup A) (_ : Group D) (_ : Group B)
    (ab : E →* A) (deg : A →* D) (other : A →* B) (Y Λ : Subgroup A),
    (∀ a ∈ Ka, deg (ab a) = 1 ∧ other (ab a) = 1) ∧
    Y ≤ deg.ker ∧ (∀ l ∈ Λ, deg l = 1 → l = 1) ∧
    (∀ y ∈ Y, other y = 1 → y = 1) ∧
    (∀ a ∈ Ka, β a = 1 → ∃ y ∈ Y, ∃ l ∈ Λ, ab a = y*l) ∧
    (∀ a ∈ Ka, ab a = 1 → χ a = 1 ∧ ∀ i x, f i (x * p a i) = f i x)

omit [TopologicalSpace E] [∀ i, TopologicalSpace (G i)] in
theorem LevelKernel.fixed {Ka : Subgroup E} {β : E →* Q} {p : E →* (∀ i, G i)}
    {χ : E →* ℂˣ} {f : ∀ i, G i → ℂ} (D : LevelKernel Ka β p χ f) :
    let F := fun x => (χ x : ℂ) * ∏ i, f i (p x i)
    ∀ a ∈ Ka, β a = 1 → ∀ x, F (x*a) = F x := by
  obtain ⟨A,D,B,_,_,_,ab,deg,other,Y,Λ,atK,rat,lat,diag,ker,fix⟩ := D
  intro F a ha h x
  obtain ⟨y,hy,l,hl,e⟩ := ker a ha h
  obtain ⟨d,o⟩ := atK a ha
  rw [e,map_mul,show deg y = 1 from rat hy,one_mul] at d
  rw [lat l hl d,mul_one] at e
  rw [e] at o
  obtain ⟨hc,hf⟩ := fix a ha (e.trans (diag y hy o))
  simp only [F,map_mul,hc,mul_one,Pi.mul_apply,hf]

theorem factorOpen (p : E →* (∀ i, G i)) (χ : E →* ℂˣ) (f : ∀ i, G i → ℂ)
    (cp : Continuous p) (lc : IsLocallyConstant χ)
    (st : ∀ i, ∃ J : Subgroup (G i), IsOpen (J : Set (G i)) ∧
      ∀ a ∈ J, ∀ x, f i (x*a) = f i x) :
    let F := fun x => (χ x : ℂ) * ∏ i, f i (p x i)
    ∃ J : Subgroup E, IsOpen (J : Set E) ∧ ∀ a ∈ J, ∀ x, F (x*a) = F x := by
  classical
  intro F
  choose J op fix using st
  let U : Subgroup E := χ.ker ⊓ ⨅ i, (J i).comap ((Pi.evalMonoidHom G i).comp p)
  have mem : ∀ a, a ∈ U ↔ χ a = 1 ∧ ∀ i, p a i ∈ J i := by
    intro a
    simp [U,Subgroup.mem_iInf]
  refine ⟨U,?_,?_⟩
  · have eq : (U : Set E) = (χ ⁻¹' {1}) ∩ ⋂ i, (fun a => p a i) ⁻¹' (J i : Set (G i)) := by
      ext a
      simp [mem]
    rw [eq]
    exact (lc.isOpen_fiber 1).inter (isOpen_iInter_of_finite (fun i =>
      (op i).preimage ((continuous_apply i).comp cp)))
  intro a ha x
  obtain ⟨hc,hj⟩ := (mem a).mp ha
  simp only [F,map_mul,hc,mul_one,Pi.mul_apply]
  exact congrArg _ (Finset.prod_congr rfl (fun i _ => fix i _ (hj i) _))
#print axioms LevelKernel.fixed
#print axioms factorOpen
end V1Assembly.TraceRoute
