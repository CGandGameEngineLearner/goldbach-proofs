import Conjectures.LanglandsBridges.Assembly.Core.Excursion
import Conjectures.LanglandsBridges.DanusDenseExcursionEigenline

namespace LiuRepair
open Conjectures.LanglandsBridges


/-- The functions whose constant terms vanish. Finite sums may list the same point repeatedly. -/
def cusp (k X J : Type) [Field k] (n : J → ℕ) (y : ∀ j, Fin (n j) → X) :
    Submodule k (X → k) where
  carrier := {f | ∀ j, ∑ i, f (y j i) = 0}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro f g hf hg j
    simp only [Pi.add_apply, Finset.sum_add_distrib, hf j, hg j, add_zero]
  smul_mem' := by
    intro a f hf j
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf j, mul_zero]

variable {k X J : Type} [Field k] {n : J → ℕ} {y : ∀ j, Fin (n j) → X}

/-- Invariance under the transported complex conjugation follows from the summation equations. -/
theorem cusp_conj (e : k ≃+* ℂ) (f : X → k) (hf : f ∈ cusp k X J n y) :
    (fun x => e.symm (star (e (f x)))) ∈ cusp k X J n y := by
  intro j
  rw [← map_sum, ← star_sum, ← map_sum, show ∑ i, f (y j i) = 0 from hf j]
  simp

/-- Step 6: the functional identity and transpose evaluated on a point mass
give the Hecke eigenfunction equations before any compactness of f is known. -/
theorem hecke_of_point_transpose {C D : Type} [AddCommGroup C] [Module k C]
    (f : X → k) (m : X → ℕ) (L : Module.Dual k C) (d : X → C)
    (T : D → Module.End k C) (T' : D → Module.End k (X → k)) (lam : D → k)
    (hm : ∀ x, (m x : k) ≠ 0)
    (hd : ∀ x, L (d x) = f x / (m x : k))
    (ht : ∀ j x, L (T j (d x)) = T' j f x / (m x : k))
    (he : ∀ j h, L (T j h) = lam j * L h) :
    ∀ j, T' j f = lam j • f := by
  intro j
  funext x
  have h := ht j x
  rw [he, hd, ← mul_div_assoc] at h
  exact (div_left_inj₀ (hm x)).mp h.symm

/-- Conditional synthesis of Proposition 25.2. No compactness or cuspidality of f,
nonvanishing on the cuspidal space, or excursion functional equation is assumed. -/
theorem cusp_of_excursion_transport
    [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
    {W Γ I D : Type} [Group W] [TopologicalSpace Γ]
    (e : k ≃+* ℂ) (ι : W → Γ) (r : I → ℕ)
    (C : Submodule k (X → k)) (L : Module.Dual k C)
    (f : X → k) (m : X → ℕ) (d : X → C)
    (T : D → Module.End k C) (T' : D → Module.End k (X → k)) (lam : D → k)
    (hm : ∀ x, 0 < m x) (hf : f ≠ 0)
    (hd : ∀ x, L (d x) = f x / (m x : k))
    (ht : ∀ j x, L (T j (d x)) = T' j f x / (m x : k))
    (he : ∀ j h, L (T j h) = lam j * L h)
    (criterion : ∀ b : X → k, (∀ j, T' j b = lam j • b) → b ∈ cusp k X J n y)
    [FiniteDimensional k (cusp k X J n y)]
    (inc : cusp k X J n y ≤ C)
    (compact : ∀ h ∈ C, (Function.support h).Finite)
    (diag : ∀ x, (d x).val x = 1)
    (off : ∀ x z, z ≠ x → (d x).val z = 0)
    (p : ∀ i, ExcursionPacket k (Fin (r i) → W) C L)
    (A : ∀ i, (Fin (r i) → Γ) → Module.End k (cusp k X J n y))
    (c : ∀ i, (Fin (r i) → Γ) → k)
    (hdense : DenseRange ι)
    (hcomm : ∀ i j g h, Function.Commute (A i g) (A j h))
    (hA : ∀ i v x, Continuous (fun g => (A i g v).val x))
    (hc : ∀ i, Continuous (c i))
    (restrictOp : ∀ i w v, Submodule.inclusion inc (A i (ι ∘ w) v) =
      (p i).op w (Submodule.inclusion inc v))
    (restrictValue : ∀ i w, c i (ι ∘ w) = (p i).value w) :
    f ∈ cusp k X J n y ∧
    (∃ v, L (Submodule.inclusion inc v) ≠ 0) ∧
    (∀ i g v, L (Submodule.inclusion inc (A i g v)) = c i g * L (Submodule.inclusion inc v)) ∧
    ∃ v : cusp k X J n y, v ≠ 0 ∧ ∀ i g, A i g v = c i g • v := by
  classical
  have cast (x : X) : (m x : k) ≠ 0 := by
    intro h
    have t := congrArg e h
    rw [map_natCast, map_zero] at t
    exact (Nat.cast_ne_zero.mpr (hm x).ne' : (m x : ℂ) ≠ 0) t
  have hcf := criterion f (hecke_of_point_transpose f m L d T T' lam cast hd ht he)
  let U := cusp k X J n y
  let F : U := ⟨f, hcf⟩
  have hF : F ≠ 0 := fun h => hf (congrArg Subtype.val h)
  let s := (compact f (inc hcf)).toFinset
  have hs : ∀ x, f x ≠ 0 → x ∈ s := by
    intro x hx
    simpa [s, Function.mem_support] using hx
  let l := fun v : U => ∑ x ∈ s, v.val x * f x / (m x : k)
  have hl (v : U) : L (Submodule.inclusion inc v) = l v := by
    let h := Submodule.inclusion inc v
    let t := s ∪ (compact h.val h.property).toFinset
    have split : h = ∑ x ∈ t, h.val x • d x := by
      apply Subtype.ext
      funext z
      rw [Submodule.coe_sum, Finset.sum_apply]
      by_cases hz : z ∈ t
      · rw [Finset.sum_eq_single_of_mem z hz]
        · simp [diag]
        · intro x _ hne
          simp [off x z (Ne.symm hne)]
      · have hzero : h.val z = 0 := by
          by_contra hn
          exact hz (Finset.mem_union_right s (by simpa [Function.mem_support] using hn))
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro x hx
        have hne : z ≠ x := fun e => hz (e.symm ▸ hx)
        simp [off x z hne]
    change L h = l v
    calc
      L h = L (∑ x ∈ t, h.val x • d x) := congrArg L split
      _ = ∑ x ∈ t, h.val x * f x / (m x : k) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [map_smul,hd,smul_eq_mul,mul_div_assoc]
      _ = l v := by
        symm
        change (∑ x ∈ s, h.val x * f x / (m x : k)) = _
        apply Finset.sum_subset (Finset.subset_union_left)
        intro x _ hx
        have hfx : f x = 0 := Classical.byContradiction fun hn => hx (hs x hn)
        simp [hfx]
  have weil : ∀ i (w : Fin (r i) → W) v, l (A i (ι ∘ w) v) = c i (ι ∘ w) * l v := by
    intro i w v
    rw [← hl, ← hl, restrictOp, restrictValue, ExcursionPacket.pair]
  obtain ⟨⟨v,hv⟩,heq,hex⟩ :=
    DanusDenseExcursionEigenline k X W Γ I e ι r U F s m A c hdense hF hs
      (fun x _ => hm x) (cusp_conj e f hcf) hcomm hA hc weil
  refine ⟨hcf, ⟨v, ?_⟩, ?_, hex⟩
  · rw [hl]; exact hv
  · intro i g v
    rw [hl, hl]
    exact heq i g v

#print axioms cusp_of_excursion_transport
end LiuRepair
