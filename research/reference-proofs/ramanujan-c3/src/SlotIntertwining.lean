import SlotGeneration
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W : Type} [Group W] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]


variable [TopologicalSpace W] (D : WeilFrame W)
    (A : (Fin n → W) →* End ℂ V) (B : (Fin n → W) →* End ℂ U) (t : V →ₗ[ℂ] U)

theorem slots_intertwine
    (hi : ∀ j, ∀ a : D.degree.ker, ∀ v, t (A (atSlot j a.val) v) = B (atSlot j a.val) (t v))
    (hf : ∀ j v, t (A (atSlot j D.frob) v) = B (atSlot j D.frob) (t v)) :
    ∀ g v, t (A g v) = B g (t v) := by
  let S := intertwiningGroup A B t
  have all : S = ⊤ := by
    apply slots_generate
    intro j w
    have h : Subgroup.closure (insert D.frob (D.degree.ker : Set W)) ≤ S.comap (atSlot j) := by
      apply (Subgroup.closure_le _).mpr
      rintro b (rfl|hb)
      · exact hf j
      · exact hi j ⟨b,hb⟩
    rw [inertiaGenerates D.degree D.frob D.degree_frob] at h
    exact h (Subgroup.mem_top w)
  intro g
  exact (show g ∈ S by rw [all];trivial)

variable {Δ : Type} [Group Δ] (φ : W →* Δ)
def onTuple : (Fin n → W) →* (Fin n → Δ) where
  toFun g := φ ∘ g
  map_one' := funext fun _ => map_one φ
  map_mul' g h := funext fun j => map_mul φ (g j) (h j)

omit [TopologicalSpace W] in
theorem tuple_slot (j : Fin n) (w : W) : onTuple φ (atSlot j w) = atSlot j (φ w) := by
  funext i
  change φ (Pi.mulSingle (M := fun _ : Fin n => W) j w i) =
    Pi.mulSingle (M := fun _ : Fin n => Δ) j (φ w) i
  by_cases h : i = j
  · subst i;rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h,map_one]
