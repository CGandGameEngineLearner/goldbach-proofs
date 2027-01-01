import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Reflect

namespace SFrame
open Matrix Module
variable {F : Type} [Field F] {m : ℕ}

private lemma findBoth (W : Submodule F (J m → F)) (x y : J m → F) (hx : x ∉ W) (hy : y ∉ W) :
    ∃ z, (∀ t ∈ W, B z t = 0) ∧ B z x ≠ 0 ∧ B z y ≠ 0 := by
  have single (a : J m → F) (ha : a ∉ W) : ∃ z, (∀ t ∈ W, B z t = 0) ∧ B z a ≠ 0 := by
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem ha
    obtain ⟨z,hz⟩ := (LinearMap.BilinForm.toDual (q (F:=F) (m:=m)).polarBilin nd).surjective f
    change q.polarBilin z = f at hz
    refine ⟨z,?_,?_⟩
    · intro t ht
      unfold B
      rw [hz]
      exact hk ht
    · unfold B
      rw [hz]
      exact hf
  obtain ⟨z,hz,hzx⟩ := single x hx
  obtain ⟨u,hu,huy⟩ := single y hy
  by_cases hzy : B z y = 0
  · by_cases hux : B u x = 0
    · have e (a : J m → F) : B (z+u) a = B z a + B u a := by
        unfold B; rw [map_add,LinearMap.add_apply]
      exact ⟨z+u,fun t ht => by rw [e,hz t ht,hu t ht,zero_add],
        by rw [e,hux,add_zero];exact hzx,
        by rw [e,hzy,zero_add];exact huy⟩
    · exact ⟨u,hu,hux,huy⟩
  · exact ⟨z,hz,hzx,hzy⟩

private lemma findGood [Infinite F] (W : Submodule F (J m → F)) (x y : J m → F)
    (hx : x ∉ W) (hy : y ∉ W) (ho : ∀ t ∈ W, B x t = 0) (hb : B x x = B x y) :
    ∃ z, q z ≠ 0 ∧ (∀ t ∈ W, B z t = 0) ∧ B z x ≠ 0 ∧ B z y ≠ 0 := by
  classical
  by_cases h : B x x = 0
  · obtain ⟨z,hz,hzx,hzy⟩ := findBoth W x y hx hy
    by_cases he : q z = 0
    · obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset ({0,B z x / q x} : Finset F)
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
      have hn : a * q x ≠ B z x := by
        intro hu
        by_cases hq : q x = 0
        · exact hzx (by rw [← hu,hq,mul_zero])
        exact ha.2 ((eq_div_iff hq).mpr hu)
      have e (b : J m → F) : B (z-a • x) b = B z b - a * B x b := by
        unfold B
        rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      refine ⟨z-a • x,?_,fun t ht => by rw [e,hz _ ht,ho _ ht,mul_zero,sub_zero],
        by rw [e,h,mul_zero,sub_zero]; exact hzx,
        by rw [e,← hb,h,mul_zero,sub_zero]; exact hzy⟩
      rw [qs,he,zero_add,mul_assoc,← mul_sub]
      exact mul_ne_zero ha.1 (sub_ne_zero.mpr hn)
    exact ⟨z,he,hz,hzx,hzy⟩
  · have hx0 : q x ≠ 0 := by
      intro e
      apply h
      change QuadraticMap.polar q x x = 0
      rw [QuadraticMap.polar_self,e,smul_zero]
    exact ⟨x,hx0,ho,h,hb ▸ h⟩

theorem move [Infinite F] (W : Submodule F (J m → F)) (x y : J m → F)
    (hx : x ∉ W) (hy : y ∉ W) (hq : q x = q y)
    (ho : ∀ t ∈ W, B x t = 0) (ho' : ∀ t ∈ W, B y t = 0) :
    ∃ g : H F m, Iso g ∧ (∀ t ∈ W, g.val *ᵥ t = t) ∧ g.val *ᵥ x = y := by
  by_cases hd : q (x-y) = 0
  · have hb : B x x = B x y := by
      rw [diff x y hq] at hd
      unfold B at *
      rwa [map_sub,sub_eq_zero] at hd
    obtain ⟨w,hw,hw0,hwx,hwy⟩ := findGood W x y hx hy ho hb
    obtain ⟨g,hg,he⟩ := reflect w hw
    let a := B w x / q w
    have hq' : q (g.val *ᵥ x) = q y := by rw [← hq,q_eq,hg,q_eq]
    have ho'' (t : J m → F) (ht : t ∈ W) : B (g.val *ᵥ x) t = B y t := by
      rw [he,ho' _ ht]
      unfold B at ho hw0 ⊢
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
        ho _ ht,hw0 _ ht,mul_zero,sub_zero]
    have hn : q (g.val *ᵥ x-y) ≠ 0 := by
      rw [he,sub_right_comm,qs,hd,zero_add]
      have b : B (x-y) w = B w x - B w y := by
        rw [bcomm]; unfold B; rw [map_sub]
      have eq : a * q w = B w x := div_mul_cancel₀ _ hw
      rw [b]
      change a*a*q w - a*(B w x - B w y) ≠ 0
      rw [mul_assoc,eq,← mul_sub,sub_sub_cancel]
      exact mul_ne_zero (div_ne_zero hwx hw) hwy
    obtain ⟨p,hp,hfix,hm⟩ := direct W _ y hq' ho'' hn
    refine ⟨p*g,mulIso hp hg,?_,by rw [Units.val_mul,← mulVec_mulVec,hm]⟩
    intro t ht
    rw [Units.val_mul,← mulVec_mulVec,he,hw0 _ ht,zero_div,zero_smul,sub_zero,hfix _ ht]
  exact direct W x y hq (fun t ht => (ho _ ht).trans (ho' _ ht).symm) hd

end SFrame
