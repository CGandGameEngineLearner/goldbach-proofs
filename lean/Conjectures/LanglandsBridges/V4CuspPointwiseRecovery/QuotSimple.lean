import Mathlib

namespace CPR

set_option maxHeartbeats 400000 in
theorem simpleQuot {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ A V) (v : V) (hn : v ≠ 0)
    (hg : Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (π : Representation ℂ A W) (q : V →ₗ[ℂ] W),
      Function.Surjective q ∧ (∀ g x, q (ρ g x) = π g (q x)) ∧ q v ≠ 0 ∧
      ∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range fun g => π g x) = ⊤ := by
  let S := {N : Submodule ℂ V | v ∉ N ∧ ∀ g, N ≤ N.comap (ρ g)}
  have zero : (⊥ : Submodule ℂ V) ∈ S := ⟨by simpa using hn, fun _ => bot_le⟩
  have chain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ Y ∈ c, ∃ W ∈ S, ∀ Z ∈ c, Z ≤ W := by
    intro c hc hch Y hY
    have mem (w : V) := Submodule.mem_sSup_of_directed (z := w) ⟨Y,hY⟩ hch.directedOn
    refine ⟨sSup c, ⟨?_,?_⟩, fun _ h => le_sSup h⟩
    · intro h
      obtain ⟨N,hN,h⟩ := (mem v).mp h
      exact (hc hN).1 h
    · intro g w hw
      obtain ⟨N,hN,h⟩ := (mem w).mp hw
      exact (mem (ρ g w)).mpr ⟨N,hN,(hc hN).2 g h⟩
  obtain ⟨N,_,⟨hnv,hs⟩,hm⟩ := zorn_le_nonempty₀ S chain ⊥ zero
  let π := ρ.quotient N hs
  let q := N.mkQ
  have he (g : A) (x : V) : q (ρ g x) = π g (q x) := rfl
  refine ⟨V ⧸ N,inferInstance,inferInstance,π,q,N.mkQ_surjective,he,
    fun h => hnv ((Submodule.Quotient.mk_eq_zero N).mp h),?_⟩
  intro x hx
  let Z := Submodule.span ℂ (Set.range fun g => π g x)
  let U := Z.comap q
  have hU : ∀ g, U ≤ U.comap (ρ g) := by
    intro g y hy
    change q (ρ g y) ∈ Z
    rw [he]
    change q y ∈ Z at hy
    generalize q y = z at hy ⊢
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,rfl⟩ := hz
      exact Submodule.subset_span ⟨g*a, by change π (g*a) x = π g (π a x); rw [map_mul]; rfl⟩
    | zero => rw [map_zero]; exact Z.zero_mem
    | add _ _ _ _ h k => rw [map_add]; exact Z.add_mem h k
    | smul c _ _ h => rw [map_smul]; exact Z.smul_mem c h
  have hv : v ∈ U := by
    by_contra h
    have hNU : N ≤ U := by
      intro y hy
      change q y ∈ Z
      rw [show q y = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hy]
      exact Z.zero_mem
    have le := hm (show U ∈ S from ⟨h,hU⟩) hNU
    obtain ⟨y,hy⟩ := N.mkQ_surjective x
    apply hx
    rw [← hy]
    apply (Submodule.Quotient.mk_eq_zero N).mpr
    apply le
    change N.mkQ y ∈ Z
    rw [hy]
    exact Submodule.subset_span ⟨1,by change π 1 x = x; rw [map_one]; rfl⟩
  have hall : ⊤ ≤ U := by
    rw [← hg]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g,rfl⟩
    exact hU g hv
  apply top_unique
  intro z _
  obtain ⟨y,rfl⟩ := N.mkQ_surjective z
  exact hall (show y ∈ (⊤ : Submodule ℂ V) from trivial)

end CPR