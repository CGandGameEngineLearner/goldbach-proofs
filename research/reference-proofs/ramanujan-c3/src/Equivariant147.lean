import Mean147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open Averaging
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {J : Subgroup (End ℂ V)ˣ} (P : End ℂ V)
  (b : Dual ℂ (regularTuples J 1))

theorem average_comm (hi : ∀ g : J, ∀ f, b (doubleShift g 1 f) = b f)
    (g : J) : Integration.conjMap g.val (conjugateAverage P b) = conjugateAverage P b := by
  apply (Module.evalEquiv ℂ (End ℂ V)).injective
  apply LinearMap.ext
  intro l
  change (l.comp (Integration.conjMap g.val)) (conjugateAverage P b) =
    l (conjugateAverage P b)
  rw [average_eval,average_eval,← hi g (sample P J l)]
  apply congrArg b
  apply Subtype.ext
  funext x
  change l (Integration.conjMap g.val (Integration.conjMap (x 0).val P)) =
    l (Integration.conjMap (g*x 0*1).val P)
  rw [Integration.conj_mul,mul_one,Subgroup.coe_mul]

def readVec (l : Dual ℂ V) (v : V) : Dual ℂ (End ℂ V) where
  toFun X := l (X v)
  map_add' := by intro X Y;simp
  map_smul' := by intro c X;simp

theorem algebraic_split (hd : SplitFiniteTranslations J J 1) (U : Submodule ℂ V)
    (hs : ∀ g : J, ∀ x ∈ U, g.val.val x ∈ U) :
    ∃ A : End ℂ V, (∀ x, A x ∈ U) ∧ (∀ x ∈ U, A x = x) ∧
      ∀ g : J, A * g.val.val = g.val.val * A := by
  obtain ⟨R,hR,hf⟩ := lin_projection U
  obtain ⟨a,ha,hi⟩ := invariant_average hd
  refine ⟨conjugateAverage R a,?_,?_,?_⟩
  · intro x
    by_contra hn
    obtain ⟨l,hl,hz⟩ := separate_one hn
    have e := sample_const R a ha (readVec l x) 0 (fun g => hz _ (hs g _ (hR _)))
    exact one_ne_zero (hl.symm.trans e)
  · intro x hx
    apply (Module.evalEquiv ℂ V).injective
    apply LinearMap.ext
    intro l
    refine sample_const R a ha (readVec l x) (l x) ?_
    intro g
    change l (g.val.val (R ((g.val⁻¹).val x))) = _
    have hm : (g.val⁻¹).val x ∈ U := hs g⁻¹ _ hx
    rw [hf _ hm]
    change l ((g.val.val * (g.val⁻¹).val) x) = _
    rw [Units.mul_inv];rfl
  intro g
  have h := average_comm R a (fun u => hi u u.property) g
  rw [conj_apply] at h
  conv => lhs;rw [← h, _root_.mul_assoc,Units.inv_mul,mul_one]

#print axioms algebraic_split
