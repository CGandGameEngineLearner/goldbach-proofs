import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TorsionOrbit
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.LowerGroups

namespace LanglandsBCKit.LocalInterfaces

/-! The primitive division polynomial bounds the orbit of the first
point. If this point separates inertia, it is a uniformizer. -/

noncomputable section
namespace LanglandsBCLocal.Local.TorsionOrbit

open ValuativeRel Polynomial Tower IsLocalRing

variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field E] [Algebra K E]
  {π : K} {x : ℕ → E} {d : ℕ} (o : TorsionOrbit π x d)
include o

theorem iterate {k : ℕ} (hk : k ≤ d) :
    ∃ p : E[X], p.natDegree = residueSize K ^ k ∧
      ∀ s : E ≃ₐ[K] E, p.eval (s (x 0)) = s (x k) := by
  induction k with
  | zero => exact ⟨X,by simp,fun _ => eval_X⟩
  | succ k ih =>
    obtain ⟨p,hp,hs⟩ := ih (Nat.le_of_lt hk)
    refine ⟨C (algebraMap K E π) * p + p ^ residueSize K,?_,?_⟩
    · rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_pow, hp, pow_succ']
      apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
      rw [natDegree_pow,hp, ← pow_succ']
      exact pow_lt_pow_right₀ (residueSizeGt K) k.lt_succ_self
    · intro s
      rw [eval_add,eval_mul,eval_C,eval_pow,hs,o.step k (Nat.le_of_lt hk),
        map_add,map_mul,map_pow,s.commutes]

theorem orbitBound (I : Subgroup (E ≃ₐ[K] E)) :
    Nat.card (MulAction.orbit I (x 0)) ≤ residueSize K ^ (d+1) - residueSize K ^ d := by
  classical
  obtain ⟨p,hp,hs⟩ := o.iterate le_rfl
  let f := C (algebraMap K E π) + p ^ (residueSize K - 1)
  have hq := residueSizeGt K
  have hn := Nat.sub_pos_of_lt (pow_lt_pow_right₀ hq d.lt_succ_self)
  have hd : (p ^ (residueSize K - 1)).natDegree =
      residueSize K ^ (d+1) - residueSize K ^ d := by
    rw [natDegree_pow,hp,Nat.sub_mul,one_mul, ← pow_succ']
  have hf : f.natDegree = residueSize K ^ (d+1) - residueSize K ^ d :=
    (natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C,hd]; exact hn)).trans hd
  have roots : MulAction.orbit I (x 0) ⊆ (f.roots.toFinset : Set E) := by
    intro y hy
    obtain ⟨s,rfl⟩ := MulAction.mem_orbit_iff.mp hy
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (ne_zero_of_natDegree_gt (hn.trans_eq hf.symm))]
    change eval (s.val (x 0)) (C _ + _ ^ _) = 0
    rw [eval_add,eval_C,eval_pow,hs, ← map_pow, ← s.val.commutes π, ← map_add, o.terminal,
      neg_add_cancel,map_zero]
  have h := Nat.card_le_card_of_injective _ (Set.inclusion_injective roots)
  rw [Finset.coe_sort_coe, Nat.card_eq_fintype_card (α := ↥f.roots.toFinset),Fintype.card_coe] at h
  exact ((h.trans (Multiset.toFinset_card_le f.roots)).trans (card_roots' f)).trans_eq hf

omit o [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem injective (I : Subgroup (E ≃ₐ[K] E))
    (sep : ∀ s ∈ I, s (x 0) = x 0 → s = 1) :
    Function.Injective (fun s : I => s.val (x 0)) := by
  intro s t he
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  apply sep _ (I.mul_mem (I.inv_mem s.property) t.property)
  change s.val⁻¹ (t.val (x 0)) = x 0
  change s.val (x 0) = t.val (x 0) at he
  rw [← he]
  exact s.val.symm_apply_apply _

theorem rootCount (I : Subgroup (E ≃ₐ[K] E)) [Finite I]
    (sep : ∀ s ∈ I, s (x 0) = x 0 → s = 1) :
    Nat.card I ≤ residueSize K ^ (d+1) - residueSize K ^ d := by
  have hfin : (MulAction.orbit I (x 0)).Finite := Set.finite_range (fun s : I => s • x 0)
  let _ := hfin.to_subtype
  apply le_trans _ (o.orbitBound I)
  apply Nat.card_le_card_of_injective
    (fun s : I => (⟨s.val (x 0),MulAction.mem_orbit_iff.mpr ⟨s,rfl⟩⟩ : MulAction.orbit I (x 0)))
  exact fun _ _ he => injective I sep (congrArg Subtype.val he)

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)] [FiniteDimensional K E] [IsGalois K E]

theorem parameter (sep : ∀ s ∈ lower K E 0, s (x 0) = x 0 → s = 1) :
    valuation E (x 0) = uniformizer E := by
  have hcard := o.rootCount _ sep
  rw [inertiaOrder] at hcard

  have hv := o.baseValue
  have hn := Nat.sub_pos_of_lt (pow_lt_pow_right₀ (residueSizeGt K) d.lt_succ_self)
  apply (le_uniformizer_iff.mpr (o.small (Nat.zero_le d))).eq_of_not_lt
  intro he
  rw [indexValuation o.base] at hv
  exact (pow_lt_pow_left₀ he zero_le hn.ne').not_ge
    ((pow_le_pow_of_le_one zero_le uniformizer_lt_one.le hcard).trans_eq hv)

end LanglandsBCLocal.Local.TorsionOrbit
end

end LanglandsBCKit.LocalInterfaces
