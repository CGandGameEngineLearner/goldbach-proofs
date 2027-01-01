import Mathlib

namespace MG

private theorem finiteTests {X Y B : Type} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup B] (j : Y → X) (f : X → ℂ) (χ : B → X → ℂ)
    (hf : IsLocallyConstant (f ∘ j)) (hl : ∀ b, IsLocallyConstant (χ b ∘ j))
    (hp : ∀ x, ∃ y, f x = f (j y) ∧ ∀ b, χ b x = χ b (j y))
    (hs : ∀ x y, (∀ b, χ b x = χ b y) → f x = f y) :
    ∃ S : Finset B, ∀ x y, (∀ b ∈ S, χ b x = χ b y) → f x = f y := by
  classical
  let U := fun b : B => {z : Y × Y | f (j z.1) = f (j z.2) ∨ χ b (j z.1) ≠ χ b (j z.2)}
  have ho (b : B) : IsOpen (U b) := by
    exact ((hf.comp_continuous continuous_fst).prodMk (hf.comp_continuous continuous_snd)
      {z : ℂ × ℂ | z.1 = z.2}).union
      (((hl b).comp_continuous continuous_fst).prodMk ((hl b).comp_continuous continuous_snd)
        {z : ℂ × ℂ | z.1 ≠ z.2})
  have hu : Set.univ ⊆ ⋃ b, U b := by
    intro z _
    apply Set.mem_iUnion.mpr
    by_cases h : f (j z.1) = f (j z.2)
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨b,hb⟩ := not_forall.mp (mt (hs _ _) h)
      exact ⟨b, Or.inr hb⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hu
  refine ⟨S, ?_⟩
  intro x y he
  obtain ⟨u,hu,hux⟩ := hp x
  obtain ⟨v,hv,hvy⟩ := hp y
  obtain ⟨b,hb,h⟩ := Set.mem_iUnion₂.mp (hS <| Set.mem_univ (u,v))
  rw [hu,hv]
  exact Or.resolve_right h (not_not.mpr <| (hux b).symm.trans ((he b hb).trans (hvy b)))

private theorem compactFourier {p : ℕ} [Fact p.Prime]
    {X Y B : Type} [TopologicalSpace Y] [CompactSpace Y]
    [AddCommGroup B] [Module (ZMod p) B] (j : Y → X) (f : X → ℂ) (χ : B → X → ℂ)
    (hf : IsLocallyConstant (f ∘ j)) (hl : ∀ b, IsLocallyConstant (χ b ∘ j))
    (hp : ∀ x, ∃ y, f x = f (j y) ∧ ∀ b, χ b x = χ b (j y))
    (hs : ∀ x y, (∀ b, χ b x = χ b y) → f x = f y)
    (hm : ∀ b c x, χ (b+c) x = χ b x * χ c x)
    (hn : ∀ b x, χ b x ≠ 0) :
    f ∈ Submodule.span ℂ (Set.range χ) := by
  classical
  obtain ⟨S,hS⟩ := finiteTests j f χ hf hl hp hs
  let W := Submodule.span (ZMod p) (S : Set B)
  haveI : Module.Finite (ZMod p) W := Module.Finite.span_of_finite _ S.finite_toSet
  haveI : Finite W := Module.finite_of_finite (ZMod p)
  letI := Fintype.ofFinite W
  let P := fun (x : X) (b : W) => χ b.val x
  have hlc : IsLocallyConstant (P ∘ j) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro y
    exact (Filter.eventually_all.mpr (fun b : W => (hl b.val).eventually_eq y)).mono
      fun _ h => funext h
  have hfin : (Set.range P).Finite := by
    apply hlc.range_finite.subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,_,hy⟩ := hp x
    exact ⟨y,funext fun b => (hy b.val).symm⟩
  have hsame (x y : X) (h : P x = P y) : f x = f y :=
    hS x y fun b hb => congrFun h (⟨b,Submodule.subset_span hb⟩ : W)
  let K := fun y : X => ∑ b : W, (χ b.val y)⁻¹ • χ b.val
  have hk (y : X) : K y ∈ Submodule.span ℂ (Set.range χ) :=
    Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.val,rfl⟩))
  have hval (x y : X) : K y x = if P x = P y then (Fintype.card W : ℂ) else 0 := by
    simp only [K, Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
    split
    · rename_i h
      have hxy (b : W) : χ b.val x = χ b.val y := congrFun h b
      simp [hxy,hn]
    · rename_i h
      obtain ⟨a,ha⟩ := not_forall.mp (mt funext h)
      let k := fun b : W => (χ b.val y)⁻¹ * χ b.val x
      have hshift : k a * (∑ b : W, k b) = ∑ b : W, k b := by
        rw [Finset.mul_sum]
        refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft a) k)
        apply Finset.sum_congr rfl
        intro b _
        change k a * k b = k (a + b)
        simp only [k, Submodule.coe_add,hm,mul_inv_rev]
        ring
      have hne : k a ≠ 1 := by
        intro e
        apply ha
        change χ a.val x = χ a.val y
        exact ((inv_mul_eq_one₀ (hn a.val y)).mp e).symm
      exact (mul_eq_zero.mp (show (k a - 1) * (∑ b : W, k b) = 0 by
        rw [sub_mul,hshift,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hne)
  letI := hfin.fintype
  choose rep hr using fun z : Set.range P => z.property
  have eqn : f = ∑ z : Set.range P, ((Fintype.card W : ℂ)⁻¹ * f (rep z)) • K (rep z) := by
    ext x
    rw [Finset.sum_apply, Finset.sum_eq_single (⟨P x,x,rfl⟩ : Set.range P)]
    · let z : Set.range P := ⟨P x,x,rfl⟩
      have e : P x = P (rep z) := (hr z).symm
      rw [Pi.smul_apply,smul_eq_mul,hval,if_pos e,hsame _ _ e]
      have hcz : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      field_simp
      rfl
    · intro z _ hz
      have he : P x ≠ P (rep z) := fun h => hz (Subtype.ext ((hr z).symm.trans h.symm))
      rw [Pi.smul_apply,hval,if_neg he,smul_zero]
    · simp
  rw [eqn]
  exact Submodule.sum_mem _ (fun z _ => Submodule.smul_mem _ _ (hk _))

theorem fourier {p : ℕ} [Fact p.Prime] {F A : Type} [Field F] [CharP F p]
    [CommRing A] [Nontrivial A] [Algebra F A] [TopologicalSpace A] [T2Space A]
    [IsTopologicalRing A] (ψ : A → ℂˣ)
    (hc : ∃ C : Set A, IsCompact C ∧ ∀ x : A, ∃ a : F, x - algebraMap F A a ∈ C)
    (ht : IsLocallyConstant ψ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hj : ∀ x : A, (∀ a : F, ψ (algebraMap F A a * x) = 1) ↔ x ∈ Set.range (algebraMap F A))
    (r : ℕ) (f : (Fin r → A) → ℂ)
    (hf : IsLocallyConstant f)
    (hr : ∀ x (b : Fin r → F), f (x + fun i => algebraMap F A (b i)) = f x) :
    f ∈ Submodule.span ℂ (Set.range (fun b : Fin r → F =>
      fun x : Fin r → A => (ψ (∑ i, algebraMap F A (b i) * x i) : ℂ))) := by
  classical
  letI : Algebra (ZMod p) F := ZMod.algebra _ _
  let j := algebraMap F A
  let χ := fun b : Fin r → F => fun x : Fin r → A => (ψ (∑ i, j (b i) * x i) : ℂ)
  obtain ⟨C,hC,hcov⟩ := hc
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let ι := fun (y : Fin r → C) (i : Fin r) => (y i).val
  have hι : Continuous ι := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  refine compactFourier (p := p) ι f χ (hf.comp_continuous hι) ?_ ?_ ?_ ?_ ?_
  · intro b
    have hcont : Continuous (fun x : Fin r → A => ∑ i, j (b i) * x i) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    exact (ht.comp (fun t : ℂˣ => (t : ℂ))).comp_continuous (hcont.comp hι)
  · intro x
    choose a hmem using fun i => hcov (x i)
    let y := fun i => (⟨x i - j (a i),hmem i⟩ : C)
    have e : x = ι y + (fun i => j (a i)) := by ext i; exact (sub_add_cancel _ _).symm
    refine ⟨y,?_,?_⟩
    · rw [e]
      exact hr (ι y) a
    intro b
    have eq : ψ (∑ i, j (b i) * j (a i)) = 1 := by
      have h := (hj (j (∑ i, b i * a i))).mpr ⟨_,rfl⟩ 1
      simpa only [map_one,one_mul,map_sum,map_mul] using h
    rw [e]
    simp only [χ, Pi.add_apply,mul_add,Finset.sum_add_distrib,ha,eq,mul_one]
  · intro x y he
    have hxy (i : Fin r) : ∃ a : F, j a = x i - y i := by
      apply (hj _).mp
      intro a
      have H : ψ (j a * x i) = ψ (j a * y i) := by
        apply Units.ext
        simpa [χ, Pi.single_apply,apply_ite j,ite_mul] using he (Pi.single i a)
      have e := ha (j a * (x i - y i)) (j a * y i)
      rw [mul_sub,sub_add_cancel,H] at e
      rw [mul_sub]
      exact (mul_right_cancel (e.symm.trans (one_mul _).symm))
    choose a h using hxy
    have e : x = y + (fun i => j (a i)) := by ext i; simp [h]
    rw [e]
    exact hr _ _
  · intro b c x
    simp only [χ, Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,ha, Units.val_mul]
  · exact fun b x => Units.ne_zero _

end MG
