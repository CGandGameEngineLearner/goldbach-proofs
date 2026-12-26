import Conjectures.TriangleLogSaving.Pa04.Defs

namespace PA4
open PairErasure Finset OV2

-- Restriction to the listed readings is injective on the given space.
set_option maxRecDepth 8192 in
theorem upper {S : Submodule ℝ W} {s : Finset ℕ}
    (h : ∀ d ∈ S, (∀ i ∈ s, ev i d = 0) → d = 0) :
    Module.finrank ℝ S ≤ s.card := by
  let f : S →ₗ[ℝ] (↥s → ℝ) := LinearMap.pi fun i : ↥s => (ev i.val).comp S.subtype
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (S.sub_mem x.property y.property)
    intro i hi
    rw [map_sub,sub_eq_zero]
    have hi' := congrFun he ⟨i,hi⟩
    simpa only [f,LinearMap.pi_apply,LinearMap.comp_apply,Submodule.subtype_apply] using hi'
  simpa only [Module.finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hinj

-- The chosen coordinate of each support is absent from all later supports.
def good (F : List (Finset ℕ)) : List (ℕ × Finset ℕ) → Prop
  | [] => True
  | (i,s)::l => i ∈ I ∧ i ∈ s ∧ s ∈ F ∧ (∀ p ∈ l, i ∉ p.2) ∧ good F l

instance decGood (F : List (Finset ℕ)) : (l : List (ℕ × Finset ℕ)) → Decidable (good F l)
  | [] => isTrue trivial
  | (i,s)::l => by
    letI : Decidable (good F l) := decGood F l
    change Decidable (i ∈ I ∧ i ∈ s ∧ s ∈ F ∧ (∀ p ∈ l, i ∉ p.2) ∧ good F l)
    infer_instance

-- Taking the kernel of the first reading drops the dimension, while
-- preserving all later witnesses and the auxiliary space T.
private theorem peel {S T : Submodule ℝ W} {F : List (Finset ℕ)}
    {l : List (ℕ × Finset ℕ)} (h : good F l)
    (hf : ∀ p ∈ l, p.2 ∈ F → has S p.2)
    (ht : T ≤ S) (hz : ∀ p ∈ l, ∀ d ∈ T, ev p.1 d = 0) :
    l.length + Module.finrank ℝ T ≤ Module.finrank ℝ S := by
  induction l generalizing S with
  | nil =>
    simpa only [List.length_nil,zero_add] using Submodule.finrank_mono ht
  | cons p l ih =>
    obtain ⟨i,s⟩ := p
    obtain ⟨hi,his,hs,hrest,hl⟩ := h
    let U := S ⊓ LinearMap.ker (ev i)
    have us : U < S := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro le
      obtain ⟨d,hd,hd'⟩ := hf (i,s) List.mem_cons_self hs
      exact (hd' i hi).mpr his (LinearMap.mem_ker.mp (le hd).2)
    have tu : T ≤ U := by
      intro d hd
      exact ⟨ht hd, LinearMap.mem_ker.mpr (hz (i,s) List.mem_cons_self d hd)⟩
    have fu : ∀ p ∈ l, p.2 ∈ F → has U p.2 := by
      intro q hq hqF
      obtain ⟨d,hd,hd'⟩ := hf q (List.mem_cons_of_mem _ hq) hqF
      have hi0 : ev i d = 0 := by
        by_contra ne
        exact hrest q hq ((hd' i hi).mp ne)
      exact ⟨d,⟨hd,LinearMap.mem_ker.mpr hi0⟩,hd'⟩
    have step := ih hl fu tu (fun q hq => hz q (List.mem_cons_of_mem _ hq))
    have drop := Submodule.finrank_lt_finrank_of_lt us
    rw [List.length_cons]
    omega

theorem lower_plus {S T : Submodule ℝ W} {F : List (Finset ℕ)}
    (hf : ∀ s ∈ F, has S s) {l : List (ℕ × Finset ℕ)} (h : good F l)
    (ht : T ≤ S) (hz : ∀ p ∈ l, ∀ d ∈ T, ev p.1 d = 0) :
    l.length + Module.finrank ℝ T ≤ Module.finrank ℝ S :=
  peel h (fun p _ => hf p.2) ht hz

theorem lower {S : Submodule ℝ W} {F : List (Finset ℕ)}
    (hf : ∀ s ∈ F, has S s) {l : List (ℕ × Finset ℕ)} (h : good F l) :
    l.length ≤ Module.finrank ℝ S := by
  have est := lower_plus hf h (T := ⊥) bot_le (by
    intro p _ d hd
    change d = 0 at hd
    rw [hd,map_zero])
  exact (Nat.le_add_right _ _).trans est

end PA4
