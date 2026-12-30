import BoundConsequence137
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

theorem degree_nil (k : Kind m) : k.N ^ (m+2) = 0 := by
  obtain ⟨n,_,h,_⟩ := k.exp
  have e := End.ker_pow_le_ker_pow_finrank k.N n
  rw [LinearMap.ker_eq_top.mpr h,top_le_iff,LinearMap.ker_eq_top] at e
  simp only [finrank_pi,Fintype.card_fin] at e
  exact pow_eq_zero_of_le (by omega : m ≤ m+2) e

theorem fixed_exp (k : Kind m) (t : ℂ) :
    (k.f (upper t)).val = truncated (m+2) k.N t := by
  obtain ⟨n,_,hz,h⟩ := k.exp
  exact (h t).trans (trunc_length _ hz (degree_nil k) t)

def ev (m : ℕ) : SL →* (Kind m → (End ℂ (Fin m → ℂ))) where
  toFun s k := (k.f s).val
  map_one' := by funext k; simp
  map_mul' x y := by funext k; simp

def lowPowers (m : ℕ) : Submodule ℂ (Kind m → (End ℂ (Fin m → ℂ))) :=
  Submodule.span ℂ (Set.range (fun i : Fin (m+2) => fun k : Kind m => k.N ^ i.val))

theorem upper_mem (m : ℕ) (t : ℂ) : ev m (upper t) ∈ lowPowers m := by
  have e : ev m (upper t) = ∑ i ∈ Finset.range (m+2),
      (t^i / (i.factorial : ℂ)) • (fun k : Kind m => k.N ^ i) := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact fixed_exp k t
  rw [e]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,Finset.mem_range.mp hi⟩,rfl⟩)

#print axioms upper_mem
