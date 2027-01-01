import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Support

namespace BR
variable {m : ℕ} {R : Type} [CommRing R]

theorem factor {S B : Masks m} (hs : Reg S) {u : M m R} (hu : u*u = 0)
    (hsmall : ∀ x : G m R, gen B x → gen S x)
    (hbig : ∀ x : G m R, gen S x → gen B x ∨ ∃ s : R, x.val = 1+s • u)
    (hgen : ∀ (s : R) (x : G m R), x.val = 1+s • u → gen S x)
    (hzero : ∀ (s : R) (x : G m R), x.val = 1+s • u → ψ x = 0)
    (hsep : ∀ (s : R) (x : G m R), x.val = 1+s • u → x ∈ H B → s = 0)
    (hn : ∀ (s : R) (x : G m R), x.val = 1+s • u → ∀ y, gen B y → x*y*x⁻¹ ∈ H B) :
    rootFactor B S u (groupX u hu) := by
  let x := groupX u hu
  have xe (s : R) : (x s).val = 1+s • u := rfl
  have xa (s t : R) : x (s+t) = x s * x t := Units.ext (addSq u hu s t).symm
  have x0 : x 0 = 1 := Units.ext (by rw [xe,zero_smul,add_zero];rfl)
  have xm (s : R) : x (-s) = (x s)⁻¹ := Units.ext rfl
  have xh (s : R) : x s ∈ H S := Subgroup.subset_closure (hgen s _ rfl)
  have hbs : H (R:=R) B ≤ H S := Subgroup.closure_mono (fun {g} => hsmall g)
  have norm (s : R) (g : G m R) (hg : g ∈ H B) : x s*g*(x s)⁻¹ ∈ H B := by
    refine genInd (fun g => x s*g*(x s)⁻¹ ∈ H B) (hn s _ rfl) (by simp) ?_ hg
    intro a b ha hb
    simpa only [mul_assoc,inv_mul_cancel_left] using (H B).mul_mem ha hb

  have ex (g : G m R) (hg : g ∈ H S) : ∃ s, g*(x s)⁻¹ ∈ H B := by
    refine genInd (fun g => ∃ s, g*(x s)⁻¹ ∈ H B) ?_ ⟨0,by simp [x0]⟩ ?_ hg
    · intro y hy
      rcases hbig _ hy with h|⟨s,hs'⟩
      · exact ⟨0,by rw [x0,inv_one,mul_one]; exact Subgroup.subset_closure h⟩
      · exact ⟨s,by rw [show y = x s from Units.ext hs'];simp⟩
    · rintro g h ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a+b,?_⟩
      rw [xa,mul_inv_rev]
      simpa only [mul_assoc,inv_mul_cancel_left] using (H B).mul_mem ha (norm a _ hb)
  refine ⟨fun s => ⟨rfl,hzero s _ rfl⟩,xa,?_,?_⟩
  · intro s g hg
    change x s * g * (x s)⁻¹ ∈ H B ∧ ψ (x s * g * (x s)⁻¹) = ψ g
    refine ⟨norm s g hg,?_⟩
    have hz (t : R) : ψ (x t) = 0 := hzero t _ rfl
    rw [addH hs _ ((H S).mul_mem (xh s) (hbs hg)) _ ((H S).inv_mem (xh s)),
      addH hs _ (xh s) _ (hbs hg),← xm,hz,hz,zero_add,add_zero]
  · intro g
    change g ∈ H S ↔ ∃! s, g * (x s)⁻¹ ∈ H B
    constructor
    · intro hg
      obtain ⟨s,h⟩ := ex g hg
      refine ⟨s,h,?_⟩
      intro t ht
      have hm : x (t + -s) ∈ H B := by
        rw [xa,xm]
        simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using
          (H B).mul_mem ((H B).inv_mem ht) h
      apply sub_eq_zero.mp; rw [sub_eq_add_neg]; exact hsep _ _ (xe _) hm
    · rintro ⟨s,h,_⟩
      simpa using (H S).mul_mem (hbs h) (xh s)
end BR