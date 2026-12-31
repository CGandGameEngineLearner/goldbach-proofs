import Conjectures.LanglandsBridges.Assembly.OrbitBasics
import Conjectures.LanglandsBridges.Assembly.LocalEigen
import Conjectures.LanglandsBridges.Assembly.LocalProjection
import Conjectures.LanglandsBridges.Assembly.RepsChange
namespace V1Assembly
set_option maxHeartbeats 2200000
theorem allFixedScalar {X : Type} (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] (K : ∀ i, Subgroup (G i))
    [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq X]
    (i : X) (W : Type) [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (RestrictedProduct G (fun j => (K j : Set (G j))) Filter.cofinite) W)
    (z : W) (n : G i → ℕ) (p : ∀ h, Fin (n h) → G i) (c : G i → ℂ)
    (hK : IsOpen (K i : Set (G i)) ∧ IsCompact (K i : Set (G i)))
    (hs : ∀ x, IsLocallyConstant (fun a => π a x))
    (hcyc : Submodule.span ℂ (Set.range (fun a => π a z)) = ⊤)
    (hp : ∀ h, (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h (K i) (K i)) (∃ j, (p h j)⁻¹*x ∈ K i)) ∧
      (∀ j k, (p h j)⁻¹*p h k ∈ K i → j = k)) :
    let loc := RestrictedProduct.mulSingleMonoidHom K i
    (∀ k ∈ K i, π (loc k) z = z) →
    (∀ h, ∑ j, π (loc (p h j)) z = c h • z) →
    ∀ y, (∀ k ∈ K i, π (loc k) y = y) →
    ∀ h m (q : Fin m → G i), ((∀ x, Iff (x ∈ DoubleCoset.doubleCoset h (K i) (K i))
      (∃ j, (q j)⁻¹*x ∈ K i)) ∧ (∀ j k, (q j)⁻¹*q k ∈ K i → j = k)) →
      ∑ j, π (loc (q j)) y = c h • y := by
  intro loc hz he y hy h m q hq
  let τ : Representation ℂ (G i) W := π.comp loc
  have hl : ∀ w, IsLocallyConstant (fun g => τ g w) :=
    fun w => (hs w).comp_continuous (singleContinuous G K i)
  have hy' := localProjection (G i) W (K i) hK.2 τ hl (Set.range (fun a => π a z)) y
    (by rw [hcyc]; exact Submodule.mem_top) hy
  change ∑ j, τ (q j) y = c h • y
  rw [repsChange (K i) h τ y hy q (p h) hq (hp h)]
  clear hy
  induction hy' using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add,Finset.sum_add_distrib,ha,hb,smul_add]
  | smul r x _ hx => simp only [map_smul,← Finset.smul_sum,hx,smul_comm r (c h)]
  | mem x hx =>
    obtain ⟨hk,_,⟨a,rfl⟩,hx⟩ := hx
    obtain ⟨b,ha,hb⟩ := singleSplit G K i a
    have comm (u : G i) (w : W) : τ u (π b w) = π b (τ u w) := by
      change π (loc u) (π b w) = π b (π (loc u) w)
      rw [← mul_apply_eq_comp, ← map_mul, hb, map_mul, mul_apply_eq_comp]
    have fixed : ∀ k ∈ K i, τ k (π b z) = π b z := by
      intro k hmem
      rw [comm, show τ k z = z from hz k hmem]
    have eig : ∀ t, ∑ j, τ (p t j) (π b z) = c t • π b z := by
      intro t
      simp only [comm, ← map_sum, show ∑ j, τ (p t j) z = c t • z from he t,map_smul]
    have incl : x ∈ Submodule.span ℂ (Set.range (fun g => τ g (π b z))) := by
      refine Submodule.span_le.mpr ?_ hx
      rintro _ ⟨k,rfl⟩
      apply Submodule.subset_span
      refine ⟨k.val * a i, ?_⟩
      have hh : π a z = τ (a i) (π b z) := by
        exact congrArg (fun u => π u z) ha |>.trans (by rw [map_mul]; rfl)
      dsimp only
      rw [hh,map_mul,mul_apply_eq_comp]
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp
      (localEigen (G i) W (K i) τ (π b z) n p c hK hl hp eig fixed x incl hk)
    simp only [map_smul,← Finset.smul_sum,eig,smul_comm r (c h)]
#print axioms allFixedScalar
end V1Assembly
