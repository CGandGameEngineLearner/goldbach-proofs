
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.LeviLength
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.TypeC


/-! A concrete based datum and a maximal proper standard Levi in C₂. -/
noncomputable section
namespace LFInfra.RootTits
open C2

def sp4Simple : Finset C2 :=
  Finset.cons .sub {.longTwo} (by simp)

theorem coe_sp4Simple : (↑sp4Simple : Set C2) = {.sub, .longTwo} := by
  ext i
  simp [sp4Simple]

theorem sp4_simple_independent : LinearIndepOn ℤ χ sp4Simple := by
  rw [coe_sp4Simple, LinearIndepOn.pair_iff _ (by intro h; cases h)]
  intro c d h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [χ] at h0 h1
  omega

theorem sp4_cosimple_independent : LinearIndepOn ℤ χDual sp4Simple := by
  rw [coe_sp4Simple, LinearIndepOn.pair_iff _ (by intro h; cases h)]
  intro c d h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [χDual, χ] at h0 h1
  omega

theorem sp4_root_cone (i : C2) :
    χ i ∈ AddSubmonoid.closure (χ '' sp4Simple) ∨ -χ i ∈ AddSubmonoid.closure (χ '' sp4Simple) := by
  let P := AddSubmonoid.closure (χ '' sp4Simple)
  have ha : χ .sub ∈ P := AddSubmonoid.subset_closure ⟨_, by simp [sp4Simple], rfl⟩
  have hb : χ .longTwo ∈ P := AddSubmonoid.subset_closure ⟨_, by simp [sp4Simple], rfl⟩
  have hc : χ .add ∈ P := by
    rw [show χ .add = χ .sub + χ .longTwo by decide]
    exact P.add_mem ha hb
  have hd : χ .longOne ∈ P := by
    rw [show χ .longOne = χ .sub + χ .add by decide]
    exact P.add_mem ha hc
  rw [← χ_opp]
  cases i <;> first | exact Or.inl ha | exact Or.inl hb | exact Or.inl hc | exact Or.inl hd |
    exact Or.inr ha | exact Or.inr hb | exact Or.inr hc | exact Or.inr hd

theorem sp4_coroot_cone (i : C2) :
    χDual i ∈ AddSubmonoid.closure (χDual '' sp4Simple) ∨
    -χDual i ∈ AddSubmonoid.closure (χDual '' sp4Simple) := by
  let P := AddSubmonoid.closure (χDual '' sp4Simple)
  have ha : χDual .sub ∈ P := AddSubmonoid.subset_closure ⟨_, by simp [sp4Simple], rfl⟩
  have hb : χDual .longTwo ∈ P := AddSubmonoid.subset_closure ⟨_, by simp [sp4Simple], rfl⟩
  have hc : χDual .longOne ∈ P := by
    rw [show χDual .longOne = χDual .sub + χDual .longTwo by decide]
    exact P.add_mem ha hb
  have hd : χDual .add ∈ P := by
    rw [show χDual .add = χDual .longOne + χDual .longTwo by decide]
    exact P.add_mem hc hb
  rw [← χDual_opp]
  cases i <;> first | exact Or.inl ha | exact Or.inl hb | exact Or.inl hc | exact Or.inl hd |
    exact Or.inr ha | exact Or.inr hb | exact Or.inr hc | exact Or.inr hd

def sp4Base : sp4.datum.Base :=
  ⟨sp4Simple, sp4_simple_independent, sp4_cosimple_independent, sp4_root_cone, sp4_coroot_cone⟩

def so5Base : so5.datum.Base :=
  ⟨sp4Simple, sp4_cosimple_independent, sp4_simple_independent, sp4_coroot_cone, sp4_root_cone⟩

theorem sp4_levi_roots : sp4.rootsOf {.sub} = {.sub, .negSub} := by
  apply Set.Subset.antisymm
  · refine sp4.rootsOf_least _ (by simp) ?_
    intro i hi j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj ⊢
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
  · have hi := sp4.subset_rootsOf {.sub} (Set.mem_singleton _)
    exact Set.insert_subset hi (Set.singleton_subset_iff.mpr (sp4.rootsOf_stable _ _ hi _ hi))

def sp4_levi_factor :
    (sp4.representatives sp4Base {.sub} × sp4.parabolic {.sub}) ≃ sp4.datum.weylGroup :=
  sp4.factorEquiv sp4Base (by simp [sp4Base, sp4Simple])

end LFInfra.RootTits
