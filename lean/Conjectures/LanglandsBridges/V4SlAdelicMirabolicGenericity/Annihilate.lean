import Conjectures.LanglandsBridges.V4SlAdelicMirabolicGenericity.Fourier

namespace MG

private theorem separate {X B : Type} [AddCommGroup X] (χ : B → X → ℂˣ)
    (hm : ∀ b x y, χ b (x+y) = χ b x * χ b y)
    (f : X → ℂ) (hf : f ∈ Submodule.span ℂ (Set.range fun b => fun x => (χ b x : ℂ)))
    (ν : (X → ℂ) →ₗ[ℂ] ℂ) (hν : ν (fun _ => 1) = 1)
    (hν' : ∀ a f, ν (fun x => f (x+a)) = ν f)
    (hz : ∀ b, ν (fun x => ((χ b x)⁻¹ : ℂˣ).val * f x) = 0) :
    f = 0 := by
  classical
  let eval := fun t : X → ℂˣ => fun x => (t x : ℂ)
  let L := fun t : X → ℂˣ => ν.comp (LinearMap.mul ℂ (X → ℂ) (eval (fun x => (t x)⁻¹)))
  have ortho (b c : B) : L (χ b) (eval (χ c)) = if χ b = χ c then 1 else 0 := by
    let d := fun x : X => (χ b x)⁻¹ * χ c x
    change ν (eval d) = _
    split
    · rename_i he
      simpa only [eval,d,he,inv_mul_cancel,Units.val_one] using hν
    · rename_i he
      obtain ⟨a,ha⟩ := not_forall.mp (mt funext he)
      have hd : (d a : ℂ) ≠ 1 := by
        intro h
        exact ha (inv_mul_eq_one.mp (Units.ext h : (χ b a)⁻¹ * χ c a = 1))
      have hh : (fun x => eval d (x+a)) = (d a : ℂ) • eval d := by
        ext x
        simp only [eval,d,hm,mul_inv_rev,Units.val_mul,Pi.smul_apply,smul_eq_mul]
        ring
      have he' := hν' a (eval d)
      rw [hh,map_smul,smul_eq_mul] at he'
      exact (mul_eq_zero.mp (show ((d a : ℂ)-1)*ν (eval d) = 0 by
        rw [sub_mul,one_mul,he',sub_self])).resolve_left (sub_ne_zero.mpr hd)
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  let S := c.support.image χ
  let P : Module.End ℂ (X → ℂ) := ∑ t ∈ S, (L t).smulRight (eval t)
  have keep (b : B) (hb : b ∈ c.support) : P (eval (χ b)) = eval (χ b) := by
    simp only [P,LinearMap.sum_apply,LinearMap.smulRight_apply]
    rw [Finset.sum_eq_single (χ b)]
    · rw [ortho,if_pos rfl,one_smul]
    · intro t ht hne
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
      rw [ortho,if_neg hne,zero_smul]
    · exact fun h => False.elim (h (Finset.mem_image_of_mem χ hb))
  have p : P f = f := by
    rw [← hc,Finsupp.sum,map_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [map_smul]
    exact congrArg (fun x => c b • x) (keep b hb)
  rw [← p]
  simp only [P,LinearMap.sum_apply,LinearMap.smulRight_apply]
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ht
  rw [show L (χ b) f = 0 from hz b,zero_smul]

theorem kill {p : ℕ} [Fact p.Prime] {F A : Type} [Field F] [CharP F p]
    [CommRing A] [Nontrivial A] [Algebra F A] [TopologicalSpace A] [T2Space A]
    [IsTopologicalRing A] (ψ : A → ℂˣ)
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (ht : IsLocallyConstant ψ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
    (r : ℕ) (f : (Fin r → A) → ℂ)
    (hf : IsLocallyConstant f)
    (hr : ∀ x (b : Fin r → F), f (x + fun i => algebraMap F A (b i)) = f x)
    (ν : ((Fin r → A) → ℂ) →ₗ[ℂ] ℂ) (hν : ν (fun _ => 1) = 1)
    (hν' : ∀ a f, ν (fun x => f (x+a)) = ν f)
    (hz : ∀ b : Fin r → F, ν (fun x =>
      ((ψ (∑ i, algebraMap F A (b i) * x i))⁻¹ : ℂˣ).val * f x) = 0) : f = 0 := by
  let χ := fun b : Fin r → F => fun x : Fin r → A => ψ (∑ i, algebraMap F A (b i) * x i)
  refine separate χ ?_ f (fourier (p:=p) ψ hc ht ha hj r f hf hr) ν hν hν' hz
  intro b x y
  simp only [χ,Pi.add_apply,mul_add,Finset.sum_add_distrib,ha]

end MG
