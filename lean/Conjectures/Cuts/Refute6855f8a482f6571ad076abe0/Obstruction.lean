import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Topology

/-
SPDX-License-Identifier: Apache-2.0
-/

/-!
## Obstruction to a closed discrete kernel

Every closed discrete set satisfies one of the systems of local
bounds indexed by the discrete base. But the neighborhood of a
point satisfying that system misses the corresponding base point.
-/

noncomputable section
namespace CylinderSpace

open Set

variable {Y : Type*} [TopologicalSpace Y] {A : Data} {e : Y ≃ X}

theorem gate_for {D : Set X} (h : ∀ i, (Bad A (fun _ => D) i).Countable) :
    ∃ g : Gate, ∀ x ∈ D, ¬Fails g (A x).r (A x).a := by
  let P (i : ℕ) (w : Word) (b : ℕ) :=
    0 < b ∧ ∀ x ∈ D, key w.1 (A x).r = w → (A x).a i < b
  have find (i : ℕ) (w : Word) :
      ∃ b : ℕ, (0 < b → P i w b) ∧ (b = 0 → ¬∃ a, P i w a) := by
    by_cases hp : ∃ a, P i w a
    · obtain ⟨a,ha⟩ := hp
      exact ⟨a,fun _ => ha,fun z => (ha.1.ne z.symm).elim⟩
    · exact ⟨0,fun he => False.elim (lt_irrefl 0 he),fun _ => hp⟩
  choose b hb zb using find
  have exc : exceptional b ⊆ ⋃ i, Bad A (fun _ => D) i := by
    rintro r ⟨i,hr⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    intro n
    by_contra! k
    apply zb i _ (hr n)
    refine ⟨n+1,Nat.zero_lt_succ _,?_⟩
    intro x hx eq
    exact Nat.lt_succ_of_le (k x hx (near_of_key eq.symm))
  refine ⟨⟨b,(countable_iUnion h).mono exc⟩,?_⟩
  rintro x hx ⟨i,n,p,l⟩
  exact l.not_gt ((hb i (key n (A x).r) p).2 x hx rfl)

namespace Model

variable (d : Model A e)

include d

theorem discrete_bad {D : Set Y} (c : IsClosed D) (s : IsDiscrete D) (i : ℕ) :
    (Bad A (fun _ => e '' D) i).Countable := by
  by_contra h
  obtain ⟨y,l⟩ := capture d.toDone _ _ h
  have meet (V : Set Y) (o : IsOpen V) (a : e.symm y ∈ V) :
      ∃ z ∈ V ∩ D, z ≠ e.symm y := by
    obtain ⟨n,p⟩ := (d.opened _).mp o _ a
    obtain ⟨m,_,_,⟨z,hz,rfl⟩,b,nz⟩ := l n
    refine ⟨z,⟨p ?_,hz⟩,?_⟩
    · simpa only [basic,mem_preimage,e.apply_symm_apply]
    · rintro rfl
      exact nz (e.apply_symm_apply y)
  by_cases a : e.symm y ∈ D
  · obtain ⟨V,o,p⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp s _ a
    have b : e.symm y ∈ V := ((show e.symm y ∈ V ∩ D by rw [p]; rfl)).1
    obtain ⟨z,hz,ne⟩ := meet V o b
    exact ne (mem_singleton_iff.mp (p ▸ hz))
  · obtain ⟨z,hz,_⟩ := meet _ c.isOpen_compl a
    exact hz.1 hz.2

theorem obstruction {D : Set Y} (c : IsClosed D) (s : IsDiscrete D)
    (cov : (⋃ x ∈ D, basic A e x 0) = univ) : False := by
  obtain ⟨g,hg⟩ := gate_for (d.discrete_bad c s)
  obtain ⟨x,hx,a⟩ := mem_iUnion₂.mp (show e.symm (Sum.inl g) ∈ ⋃ x ∈ D, basic A e x 0 by
    rw [cov]; exact mem_univ _)
  apply hg (e x) (mem_image_of_mem _ hx)
  apply (d.laws _).miss g
  simpa only [basic,mem_preimage,e.apply_symm_apply] using a

end Model

end CylinderSpace
