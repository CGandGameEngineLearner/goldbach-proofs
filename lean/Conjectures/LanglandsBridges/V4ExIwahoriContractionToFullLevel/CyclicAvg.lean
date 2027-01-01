import Mathlib

namespace IW

theorem average {G : Type} [Group G] (K B : Subgroup G) (χ : B →* ℂˣ)
    (hBK : ∀ g : G, ∃ b : B, ∃ k : K, g = b.val * k.val)
    (f e : G → ℂ) (t : G)
    (hf : ∀ b : B, ∀ x, f (b.val*x) = (χ b : ℂ) * f x)
    (he : ∀ b : B, ∀ x, e (b.val*x) = (χ b : ℂ) * e x)
    (J : Subgroup K) [Finite (K ⧸ J)]
    (hj : ∀ x y : K, x⁻¹*y ∈ J → e (x.val*t) = e (y.val*t))
    (h0 : e t ≠ 0)
    (hs : ∀ x : K, e (x.val*t) ≠ 0 → e (x.val*t) = e t ∧
      ∀ y : K, f (x.val * y.val) = f y.val) :
    f ∈ Submodule.span ℂ (Set.range fun g : G => fun x => e (x*g)) := by
  classical
  letI := Fintype.ofFinite (K ⧸ J)
  let p : K → K ⧸ J := QuotientGroup.mk
  let A (z : K ⧸ J) := e (z.out.val*t)
  have ep (x : K) : A (p x) = e (x.val*t) :=
    hj _ _ (QuotientGroup.eq.mp (QuotientGroup.out_eq' _))
  let c := ∑ z, A z
  have hc : c ≠ 0 := by
    let S := Finset.univ.filter (fun z => A z ≠ 0)
    have hS : S.Nonempty := by
      refine ⟨p 1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [ep,Subgroup.coe_one,one_mul]
      exact h0
    have eS : c = (S.card : ℂ) * e t := by
      calc
        c = ∑ z ∈ S, A z := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro z hz h
          exact Classical.byContradiction fun h' => h (Finset.mem_filter.mpr ⟨hz,h'⟩)
        _ = ∑ _ ∈ S, e t := Finset.sum_congr rfl fun z hz =>
          (hs z.out (Finset.mem_filter.mp hz).2).1
        _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
    rw [eS]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hS.card_pos.ne') h0
  let T (z : K ⧸ J) (x : G) := e (x*(z.out.val*t))
  have hsum (k : K) : ∑ z : K ⧸ J, f (z.out.val⁻¹) * T z k.val = c * f k.val := by
    calc
      _ = ∑ z : K ⧸ J, A (k • z) * f k.val := by
        apply Finset.sum_congr rfl
        intro z _
        have heq : p (k*z.out) = k • z := by
          change k • (QuotientGroup.mk z.out : K ⧸ J) = _
          rw [QuotientGroup.out_eq']
        rw [← heq,ep]
        unfold T
        rw [← mul_assoc,Subgroup.coe_mul]
        by_cases h : e (k.val*z.out.val*t) = 0
        · rw [h,zero_mul,mul_zero]
        have h' := (hs (k*z.out) h).2 (z.out⁻¹)
        rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_right] at h'
        rw [h',mul_comm]
      _ = _ := by
        rw [← Finset.sum_mul]
        exact congrArg (fun d => d * f k.val) (Equiv.sum_comp (MulAction.toPerm k) A)
  have heq : (∑ z : K ⧸ J, f (z.out.val⁻¹) • T z) = c • f := by
    funext x
    obtain ⟨b,k,rfl⟩ := hBK x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,T,hf]
    simp_rw [mul_assoc b.val,he,mul_left_comm (f _)]
    rw [← Finset.mul_sum]
    change (χ b : ℂ) * (∑ z : K ⧸ J, f (z.out.val⁻¹) * T z k.val) = _
    rw [hsum,mul_left_comm]
  have hm : c • f ∈ Submodule.span ℂ (Set.range fun g : G => fun x => e (x*g)) := by
    rw [← heq]
    apply Submodule.sum_mem
    intro z _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨z.out.val*t,rfl⟩
  simpa only [inv_smul_smul₀ hc] using (Submodule.smul_mem _ c⁻¹ hm)
end IW
