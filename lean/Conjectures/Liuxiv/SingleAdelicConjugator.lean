import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
namespace Liuxiv.SingleAdelicConjugator

variable {I M k V : Type} [Fintype I] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {D : I → Type} [∀ i, Group (D i)] [∀ i, TopologicalSpace (D i)]
    [∀ i, IsTopologicalGroup (D i)]
    (ρ : Representation k M V) (P : V →ₗ[k] (M → k))
    (d : (∀ i, D i) →* M) (α : ∀ i, M →* MulAut (D i))
    (K : ∀ i, Subgroup (D i)) (J : Subgroup M) (W : ∀ i, Submodule k (D i → k))

def products (W : ∀ i, Submodule k (D i → k)) : Submodule k ((∀ i, D i) → k) :=
  Submodule.span k {f | ∃ u : ∀ i, D i → k, (∀ i, u i ∈ W i) ∧
    ∀ x, f x = ∏ i, u i (x i)}

def admissible (m : M) (i : I) (u : D i → k) : Prop :=
  u ∈ W i ∧ u ≠ 0 ∧ ∀ t ∈ K i, ∀ x, u (x * α i m t) = u x

/- Jihao Liu, 2612.0205v1, Theorem 4.3, pp. 28 and 34–35.
The proof uses the coordinate slices in the plan of T000292. The orbit
permutation argument in DanusSmoothCompactAverage is used here over k. -/

omit [CharZero k] [∀ i, TopologicalSpace (D i)] [∀ i, IsTopologicalGroup (D i)] in
private theorem slice_mem [DecidableEq I] (i : I) {g : (∀ j, D j) → k}
    (hg : g ∈ products W) : (fun x => g (Pi.mulSingle i x)) ∈ W i := by
  unfold products at hg
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, hu, he⟩ := hf
    let c := ∏ j ∈ Finset.univ.erase i, u j 1
    have h : (fun x => f (Pi.mulSingle i x)) = c • u i := by
      funext x
      rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.mulSingle_eq_same,
        Pi.smul_apply, smul_eq_mul, mul_comm]
      refine congrArg (fun a => a * u i x) (Finset.prod_congr rfl ?_)
      intro j hj
      rw [Pi.mulSingle_eq_of_ne (Finset.mem_erase.mp hj).1]
    rw [h]
    exact (W i).smul_mem c (hu i)
  | zero => exact (W i).zero_mem
  | add f g _ _ hf hg => exact (W i).add_mem hf hg
  | smul a f _ hf => exact (W i).smul_mem a hf

/- An orbit can be averaged without choosing a measure. Each coordinate
of P that is constant along this orbit survives the average unchanged. -/
omit [Group M] [TopologicalSpace M] [IsTopologicalGroup M] in
private theorem fixed_lift {H : Type} [Group H] (σ : Representation k H V) (v : V)
    (h : (Set.range fun t => σ t v).Finite) :
    ∃ f : V, (∀ t, σ t f = f) ∧
      ∀ g c, (∀ t, P (σ t v) g = c) → P f g = c := by
  classical
  let s := h.toFinset
  have move (t : H) (x : V) (hx : x ∈ s) : σ t x ∈ s := by
    obtain ⟨b, rfl⟩ := h.mem_toFinset.mp hx
    exact h.mem_toFinset.mpr ⟨t * b, by simp only [map_mul, mul_apply_eq_comp]⟩
  have hn : (s.card : k) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    exact (Finset.card_pos.mpr ⟨σ 1 v, h.mem_toFinset.mpr ⟨1, rfl⟩⟩).ne'
  refine ⟨(s.card : k)⁻¹ • ∑ y ∈ s, y, ?_, ?_⟩
  · intro t
    rw [map_smul, map_sum]
    congr 1
    exact Finset.sum_nbij' (σ t) (σ t⁻¹) (move t) (move t⁻¹)
      (fun y _ => σ.inv_self_apply t y) (fun y _ => σ.self_inv_apply t y)
      (fun _ _ => rfl)
  · intro g c hc
    have he : ∑ y ∈ s, P y g = ∑ _y ∈ s, c := by
      refine Finset.sum_congr rfl ?_
      intro y hy
      obtain ⟨t, rfl⟩ := h.mem_toFinset.mp hy
      exact hc t
    rw [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, he, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn]

theorem criterion {I M k V : Type} [Fintype I] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    {D : I → Type} [∀ i, Group (D i)] [∀ i, TopologicalSpace (D i)]
    [∀ i, IsTopologicalGroup (D i)]
    (ρ : Representation k M V) (P : V →ₗ[k] (M → k))
    (d : (∀ i, D i) →* M) (α : ∀ i, M →* MulAut (D i))
    (K : ∀ i, Subgroup (D i)) (J : Subgroup M) (W : ∀ i, Submodule k (D i → k))
    (smooth : ∀ f, IsLocallyConstant (fun g => ρ g f))
    (cov : ∀ m f g, P (ρ m f) g = P f (g*m))
    (cd : Continuous d) (compact : ∀ i, IsCompact (K i : Set (D i)))
    (conj : ∀ m x, d (fun i => α i m (x i)) = m * d x * m⁻¹)
    (incl : ∀ x, (∀ i, x i ∈ K i) → d x ∈ J)
    (level : ∀ f, (∀ x, (∀ i, x i ∈ K i) → ρ (d x) f = f) → ∀ g ∈ J, ρ g f = f)
    (image : Set.range (fun f => fun x => P f (d x)) = (products W : Set ((∀ i, D i) → k))) :
    ((∃ f, (∀ g ∈ J, ρ g f = f) ∧ P f ≠ 0) ↔
      ∃ m : M, ∀ i, ∃ u, admissible α K W m i u) ∧
    ∀ m : M, ∀ u : ∀ i, D i → k, (∀ i, admissible α K W m i (u i)) →
      ∃ f, (∀ g ∈ J, ρ g f = f) ∧ P f ≠ 0 ∧
        ∀ x : ∀ i, D i, P f (d x * m) = ∏ i, u i (x i) := by
  classical
  have shift (m : M) (x t : ∀ i, D i) :
      d (x * (fun i => α i m (t i))) * m = d x * m * d t := by
    rw [map_mul, conj]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have realize (m : M) (u : ∀ i, D i → k) (hu : ∀ i, admissible α K W m i (u i)) :
      ∃ f, (∀ g ∈ J, ρ g f = f) ∧ P f ≠ 0 ∧
        ∀ x : ∀ i, D i, P f (d x * m) = ∏ i, u i (x i) := by
    let G := fun x : ∀ i, D i => ∏ i, u i (x i)
    have hG : G ∈ Set.range (fun f => fun x => P f (d x)) := by
      rw [image]
      exact Submodule.subset_span ⟨u, fun i => (hu i).1, fun _ => rfl⟩
    obtain ⟨z, hz⟩ := hG
    have hz' (x : ∀ i, D i) : P z (d x) = ∏ i, u i (x i) := congrFun hz x
    let cK : ∀ i, CompactSpace (K i) := fun i => isCompact_iff_compactSpace.mp (compact i)
    let inc : (∀ i, K i) →* (∀ i, D i) :=
      { toFun := fun t i => (t i).val
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hinc : Continuous inc := continuous_pi fun i => (continuous_apply i).subtype_val
    let σ : Representation k (∀ i, K i) V := ρ.comp (d.comp inc)
    let v := ρ m⁻¹ z
    have ho : (Set.range fun t => σ t v).Finite :=
      ((smooth v).comp_continuous (cd.comp hinc)).range_finite
    obtain ⟨f, hf, hP⟩ := fixed_lift P σ v ho
    have spec (x : ∀ i, D i) : P f (d x * m) = ∏ i, u i (x i) := by
      apply hP
      intro t
      change P (ρ (d (inc t)) (ρ m⁻¹ z)) (d x * m) = _
      rw [cov, cov, ← shift, mul_inv_cancel_right, hz']
      exact Finset.prod_congr rfl fun i _ => (hu i).2.2 _ (t i).property (x i)
    refine ⟨f, level f ?_, ?_, spec⟩
    · intro x hx
      exact hf (fun i => ⟨x i, hx i⟩)
    · have hne (i : I) : ∃ y, u i y ≠ 0 := Function.ne_iff.mp (hu i).2.1
      choose y hy using hne
      apply Function.ne_iff.mpr
      refine ⟨d y * m, ?_⟩
      rw [spec]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hy i
  refine ⟨⟨?_, ?_⟩, realize⟩
  · rintro ⟨f, hf, hne⟩
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    refine ⟨m, ?_⟩
    let F := fun x => P f (d x * m)
    have hF : F ∈ products W := by
      change F ∈ (products W : Set ((∀ i, D i) → k))
      rw [← image]
      exact ⟨ρ m f, funext fun x => cov m f (d x)⟩
    intro i
    refine ⟨fun x => F (Pi.mulSingle i x), slice_mem W i hF, ?_, ?_⟩
    · apply Function.ne_iff.mpr
      refine ⟨1, ?_⟩
      change P f (d (Pi.mulSingle i 1) * m) ≠ 0
      rw [Pi.mulSingle_one, map_one, one_mul]
      exact hm
    · intro t ht x
      have hk : d (Pi.mulSingle i t) ∈ J := by
        apply incl
        intro j
        by_cases e : j = i
        · subst j
          simpa only [Pi.mulSingle_eq_same] using ht
        · rw [Pi.mulSingle_eq_of_ne e]
          exact (K j).one_mem
      have he : Pi.mulSingle i (α i m t) =
          (fun j => α j m ((Pi.mulSingle i t : ∀ j, D j) j)) := by
        funext j
        by_cases e : j = i
        · subst j
          simp only [Pi.mulSingle_eq_same]
        · simp only [Pi.mulSingle_eq_of_ne e, map_one]
      change P f (d (Pi.mulSingle i (x * α i m t)) * m) = P f (d (Pi.mulSingle i x) * m)
      rw [Pi.mulSingle_mul, he, shift, ← cov, hf _ hk]
  · rintro ⟨m, h⟩
    choose u hu using h
    obtain ⟨f, hf, hn, _⟩ := realize m u hu
    exact ⟨f, hf, hn⟩

end Liuxiv.SingleAdelicConjugator
