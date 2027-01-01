import Conjectures.LanglandsBridges.Assembly.CartanDirections
import Conjectures.LanglandsBridges.Assembly.TranslatedRow

open Filter
namespace LiuSynthesis
noncomputable section
variable {I X : Type} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [DecidableEq I]
  {K L : ∀ i, Subgroup (G i)}

/-- Changing the choices at a finite set preserves the restricted product,
including its topology and every single-place embedding. -/
def relevel (h : ∀ᶠ i in cofinite, L i = K i) : Adeles G L ≃ₜ* Adeles G K where
  toFun x := ⟨x.val, (x.property.and h).mono fun i hi => by
    change x.val i ∈ K i
    rw [← hi.2]
    exact hi.1⟩
  invFun x := ⟨x.val, (x.property.and h).mono fun i hi => by
    change x.val i ∈ L i
    rw [hi.2]
    exact hi.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    have hmap : ∀ᶠ i in cofinite, Set.MapsTo id (L i : Set (G i)) (K i : Set (G i)) :=
      h.mono fun i hi => by rw [hi]; exact Set.mapsTo_id _
    exact RestrictedProduct.mapAlong_continuous G G id tendsto_id (fun _ => id) hmap
      (fun _ => continuous_id)
  continuous_invFun := by
    have hmap : ∀ᶠ i in cofinite, Set.MapsTo id (K i : Set (G i)) (L i : Set (G i)) :=
      h.mono fun i hi => by rw [hi]; exact Set.mapsTo_id _
    exact RestrictedProduct.mapAlong_continuous G G id tendsto_id (fun _ => id) hmap
      (fun _ => continuous_id)

@[simp] theorem relevel_single (h : ∀ᶠ i in cofinite, L i = K i) (i : I) (g : G i) :
    relevel h (RestrictedProduct.mulSingle L i g) = RestrictedProduct.mulSingle K i g := by
  rfl

variable [AddCommGroup X] [Module ℂ X]

/-- Choose a source hyperspecial independently at every input-good place, keeping
all places. The original level is assumed allowable almost everywhere, not everywhere. -/
theorem selectSourceLevels (π : Representation ℂ (Adeles G K) X)
    (allow : ∀ i, Set (Subgroup (G i))) (ok : ∀ᶠ i in cofinite, K i ∈ allow i)
    (x : X) (hx : x ≠ 0) (smooth : IsLocallyConstant (fun g => π g x))
    [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] :
    let fixed := fun i (H : Subgroup (G i)) => ∃ y : X, y ≠ 0 ∧
      ∀ k ∈ H, π (RestrictedProduct.mulSingle K i k) y = y
    let U := {i | ∃ H ∈ allow i, fixed i H}
    ∃ (L : ∀ i, Subgroup (G i)) (h : ∀ᶠ i in cofinite, L i = K i),
      (∀ i ∉ U, L i = K i) ∧ (∀ i ∈ U, L i ∈ allow i) ∧
      sourcePlaces G L (π.comp (relevel h).toMulEquiv.toMonoidHom) ∩ {i | L i ∈ allow i} = U := by
  classical
  intro fixed U
  have hc : ∀ᶠ i in cofinite, fixed i (K i) := sourceCofinite G K (π := π) x hx smooth
  have chooseLevel (i : I) : ∃ H : Subgroup (G i),
      (i ∉ U → H = K i) ∧ (i ∈ U → H ∈ allow i ∧ fixed i H) ∧
      (K i ∈ allow i → fixed i (K i) → H = K i) := by
    by_cases h : K i ∈ allow i ∧ fixed i (K i)
    · exact ⟨K i,fun _ => rfl,fun _ => h,fun _ _ => rfl⟩
    by_cases hi : i ∈ U
    · obtain ⟨H,hH,hF⟩ := hi
      exact ⟨H,fun hn => (hn ⟨H,hH,hF⟩).elim,fun _ => ⟨hH,hF⟩,fun ha hf => (h ⟨ha,hf⟩).elim⟩
    · exact ⟨K i,fun _ => rfl,fun hh => (hi hh).elim,fun _ _ => rfl⟩
  choose L ho hu hs using chooseLevel
  have h : ∀ᶠ i in cofinite, L i = K i := (ok.and hc).mono fun i hi => hs i hi.1 hi.2
  refine ⟨L,h,ho,fun i hi => (hu i hi).1,?_⟩
  ext i
  change (fixed i (L i) ∧ L i ∈ allow i) ↔ i ∈ U
  exact ⟨fun hi => ⟨L i,hi.2,hi.1⟩,fun hi => (hu i hi).symm⟩

#print axioms selectSourceLevels
end
end LiuSynthesis
