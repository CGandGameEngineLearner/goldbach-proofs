import Conjectures.LanglandsBridges.Assembly.FunctionSpace
import Conjectures.LanglandsBridges.Assembly.Core.Transfer
import Conjectures.LanglandsBridges.Assembly.DualLevel

open LiuSynthesis LiuAssembly

namespace LiuCentral
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G) (χ : H →* ℂˣ)

def Forms : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ h : H, ∀ g, f (h.val * g) = (χ h).val * f g) ∧
    ∃ L : Subgroup G, IsOpen (L : Set G) ∧ ∀ k ∈ L, ∀ g, f (g * k) = f g}
  zero_mem' := ⟨by simp, ⊤, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨hf,L,hL,hfL⟩ ⟨hg,M,hM,hgM⟩
    refine ⟨fun h a => ?_, L ⊓ M, hL.inter hM, fun k hk a => ?_⟩
    · simp only [Pi.add_apply,hf,hg,mul_add]
    · simp only [Pi.add_apply,hfL k hk.1,hgM k hk.2]
  smul_mem' := by
    rintro a f ⟨hf,L,hL,hfL⟩
    refine ⟨fun h g => ?_,L,hL,fun k hk g => ?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,hf,mul_left_comm]
    · simp only [Pi.smul_apply,hfL k hk]

def act : Representation ℂ G (Forms H χ) where
  toFun a :=
    { toFun := fun f => ⟨fun g => f.val (g*a), by
        obtain ⟨hf,L,hL,hfL⟩ := f.property
        refine ⟨fun h g => ?_,L.comap (MulAut.conj a⁻¹).toMonoidHom, ?_, ?_⟩
        · simpa only [mul_assoc] using hf h (g*a)
        · change IsOpen ((fun k : G => a⁻¹*k*(a⁻¹)⁻¹) ⁻¹' (L : Set G))
          exact hL.preimage (by fun_prop)
        · intro k hk g
          change a⁻¹*k*(a⁻¹)⁻¹ ∈ L at hk
          simpa only [inv_inv, mul_assoc, mul_inv_cancel_left] using
            hfL _ hk (g*a)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f g
    change f.val (g*1) = f.val g
    rw [mul_one]
  map_mul' := by
    intro a b
    ext f g
    change f.val (g*(a*b)) = f.val (g*a*b)
    rw [mul_assoc]

lemma eval_act (a : G) (f : Forms H χ) (g : G) :
    (act H χ a f).val g = f.val (g*a) := rfl

variable [WeaklyLocallyCompactSpace G] [CompactSpace (G ⧸ H)]

theorem repsFinite (L : Subgroup G) (ho : IsOpen (L : Set G)) :
    ∃ S : Finset G, ∀ g : G, ∃ h : H, ∃ s : S, ∃ k : L, g = h.val * s.val * k.val := by
  classical
  obtain ⟨C,hC,hcov⟩ := compactLiftLeft H Set.univ isCompact_univ
  obtain ⟨S,hs⟩ := hC.elim_finite_subcover
    (fun r : G => (fun z => r⁻¹*z) ⁻¹' (L : Set G))
    (fun r => ho.preimage (continuous_const.mul continuous_id))
    (fun c _ => Set.mem_iUnion.mpr ⟨c, by simp [L.one_mem]⟩)
  refine ⟨S,fun g => ?_⟩
  obtain ⟨h,hh,c,hc,rfl⟩ := hcov g trivial
  obtain ⟨s,hS,hsc⟩ := Set.mem_iUnion₂.mp (hs hc)
  exact ⟨⟨h,hh⟩,⟨s,hS⟩,⟨s⁻¹*c,hsc⟩, by simp [mul_assoc]⟩

theorem admissible : Occurs (act H χ) (act H χ) := by
  classical
  refine ⟨⟨⊤, fun _ _ _ => trivial, Submodule.subtype ⊤,
    fun x => ⟨⟨x,trivial⟩,rfl⟩, fun _ _ _ he => he⟩,?_,?_⟩
  · intro f
    obtain ⟨L,hL,hf⟩ := f.property.2
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro a
    refine ⟨(fun b : G => a⁻¹*b) ⁻¹' (L : Set G),
      hL.preimage (continuous_const.mul continuous_id), by simp [L.one_mem], ?_⟩
    intro b hb
    exact Subtype.ext (funext fun g => by
      simpa only [eval_act,mul_assoc,mul_inv_cancel_left] using hf (a⁻¹*b) hb (g*a))
  intro L ho _
  let D : Submodule ℂ (Forms H χ) :=
    { carrier := {f | ∀ k ∈ L, act H χ k f = f}
      zero_mem' := fun k _ => map_zero _
      add_mem' := fun {f g} hf hg k hk => by rw [map_add,hf k hk,hg k hk]
      smul_mem' := fun a f hf k hk => by rw [map_smul,hf k hk] }
  refine ⟨D,?_,fun _ => Iff.rfl⟩
  obtain ⟨S,hS⟩ := repsFinite H L ho
  let E : D →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun f s => f.val.val s.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (f : D) (h : H) (s : S) (k : L) :
      f.val.val (h.val * s.val * k.val) = (χ h).val * E f s := by
    have hk : act H χ k.val f.val = f.val := f.property k.val k.property
    rw [← eval_act,hk]
    exact f.val.property.1 h s.val
  refine FiniteDimensional.of_injective E ?_
  intro f g eq
  refine Subtype.ext (Subtype.ext (funext fun a => ?_))
  obtain ⟨h,s,k,rfl⟩ := hS a
  rw [he,he,eq]

end
end LiuCentral
#print axioms LiuCentral.admissible
