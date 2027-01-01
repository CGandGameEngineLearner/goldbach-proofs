import Mathlib

namespace HSS
open MeasureTheory

theorem avgFixed {A : Type} [Group A] (D J : Subgroup A)
    (f : A → ℂ) (g : A) (r : Finset A)
    (hf : ∀ a ∈ D, ∀ x, f (x*a) = f x)
    (hr : (∀ a ∈ r, a ∈ J) ∧ ∀ h ∈ J, ∃! a : ↥r, (a.val*g)⁻¹*(h*g) ∈ D)
    (x : A) (k : J) :
    (∑ a ∈ r, f (x*k.val*a*g)) = ∑ a ∈ r, f (x*a*g) := by
  classical
  choose b hb using fun a : ↥r => (hr.2 _ (J.mul_mem k.property (hr.1 _ a.property))).exists
  have hinj : Function.Injective b := by
    intro a c he
    have ha := hb a
    rw [he] at ha
    have hd := D.mul_mem (D.inv_mem ha) (hb c)
    have hd' : (a.val*g)⁻¹ * (c.val*g) ∈ D := by
      convert hd using 1
      group
    exact (hr.2 c.val (hr.1 _ c.property)).unique hd' (by rw [inv_mul_cancel]; exact D.one_mem)
  rw [← Finset.sum_attach r (fun a => f (x*k.val*a*g)),
      ← Finset.sum_attach r (fun a => f (x*a*g))]
  apply Fintype.sum_bijective b ⟨hinj, Finite.surjective_of_injective hinj⟩
  intro a
  have h := hf _ (hb a) (x * (b a).val * g)
  convert h using 2
  group

set_option maxHeartbeats 400000 in
theorem avgSpan {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (D J : Subgroup A) (f : A → ℂ) (r : A → Finset A)
    (ho : IsOpen (D : Set A)) (hc : IsCompact (J : Set A))
    (hf : ∀ a ∈ D, ∀ x, f (x*a) = f x)
    (hr : ∀ g, (∀ a ∈ r g, a ∈ J) ∧ ∀ h ∈ J, ∃! a : ↥(r g), (a.val*g)⁻¹*(h*g) ∈ D) :
    ∀ h ∈ Submodule.span ℂ (Set.range fun g : A => fun x => f (x*g)),
      (∀ a ∈ J, ∀ x, h (x*a) = h x) →
      h ∈ Submodule.span ℂ (Set.range fun g : A => fun x => ∑ a ∈ r g, f (x*a*g)) := by
  classical
  haveI : CompactSpace J := isCompact_iff_compactSpace.mp hc
  letI : MeasurableSpace J := borel J
  haveI : BorelSpace J := ⟨rfl⟩
  let μ : Measure J := Measure.haarMeasure ⊤
  have mu : μ.real Set.univ = 1 := by
    have h : μ Set.univ = 1 := Measure.haarMeasure_self (K₀ := ⊤)
    simp [measureReal_def, h]
  have hcont : Continuous f := by
    have hloc : IsLocallyConstant f := by
      apply (IsLocallyConstant.iff_exists_open f).mpr
      intro x
      refine ⟨(fun y => x⁻¹*y) ⁻¹' (D : Set A), ho.preimage (continuous_const.mul continuous_id),
        show x⁻¹*x ∈ D by rw [inv_mul_cancel]; exact D.one_mem, ?_⟩
      intro y hy
      simpa only [mul_inv_cancel_left] using hf (x⁻¹*y) hy x
    exact hloc.continuous
  let U := Submodule.span ℂ (Set.range fun g : A => fun x => ∑ a ∈ r g, f (x*a*g))
  have hint (x g : A) : Integrable (fun k : J => f (x*(k⁻¹ : J).val*g)) μ := by
    have c : Continuous (fun k : J => f (x*(k⁻¹ : J).val*g)) := by fun_prop
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have base (g : A) : (fun x => ∫ k : J, f (x*(k⁻¹ : J).val*g) ∂μ) ∈ U := by
    have hsum (x : A) : (∑ a ∈ r g, f (x*a*g)) =
        ((r g).card : ℂ) * (∫ k : J, f (x*(k⁻¹ : J).val*g) ∂μ) := by
      let ψ := fun a (k : J) => f (x*(k⁻¹ : J).val*a*g)
      have h1 (a : A) : Integrable (ψ a) μ := by
        have c : Continuous (ψ a) := by unfold ψ; fun_prop
        exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2 (a : A) (ha : a ∈ r g) : (∫ k, ψ a k ∂μ) =
          ∫ k : J, f (x*(k⁻¹ : J).val*g) ∂μ := by
        let b : J := ⟨a, (hr g).1 _ ha⟩
        rw [← integral_mul_left_eq_self (μ := μ)
          (fun k : J => f (x*(k⁻¹ : J).val*g)) b⁻¹]
        simp only [ψ, mul_inv_rev, inv_inv, Subgroup.coe_mul, b, mul_assoc]
      have h3 (k : J) : (∑ a ∈ r g, ψ a k) = ∑ a ∈ r g, f (x*a*g) :=
        avgFixed D J f g (r g) hf (hr g) x k⁻¹
      calc
        _ = ∫ k : J, ∑ a ∈ r g, ψ a k ∂μ := by
          simp only [h3, integral_const, mu, one_smul]
        _ = ∑ a ∈ r g, ∫ k : J, ψ a k ∂μ := integral_finsetSum (r g) (fun a _ => h1 a)
        _ = _ := by rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
    have hn : ((r g).card : ℂ) ≠ 0 := by
      obtain ⟨a, _⟩ := ((hr g).2 1 J.one_mem).exists
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨a.val,a.property⟩).ne'
    have mem : (fun x => ∑ a ∈ r g, f (x*a*g)) ∈ U := Submodule.subset_span ⟨g, rfl⟩
    convert U.smul_mem (((r g).card : ℂ)⁻¹) mem using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, hsum, inv_mul_cancel_left₀ hn]
  intro h hh hfix
  have aux : (∀ x, Integrable (fun k : J => h (x*(k⁻¹ : J).val)) μ) ∧
      (fun x => ∫ k : J, h (x*(k⁻¹ : J).val) ∂μ) ∈ U := by
    clear hfix
    induction hh using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g,rfl⟩ := hy
      exact ⟨fun x => hint x g, base g⟩
    | zero => simp; exact U.zero_mem
    | add a b _ _ ha hb =>
      refine ⟨fun x => (ha.1 x).add (hb.1 x), ?_⟩
      convert U.add_mem ha.2 hb.2 using 1
      funext x
      exact integral_add (ha.1 x) (hb.1 x)
    | smul c a _ ha =>
      refine ⟨fun x => (ha.1 x).smul c, ?_⟩
      convert U.smul_mem c ha.2 using 1
      funext x
      exact integral_smul c _
  have eql (k : J) (x : A) : h (x*(k⁻¹ : J).val) = h x := hfix _ (k⁻¹ : J).property x
  simpa only [eql, integral_const, mu, one_smul] using aux.2

end HSS
