import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Linearity

namespace GlobalEis
open GlobalSeries AdelicHN

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 8000 in
theorem finite_criterion : (∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
  [Algebra (Polynomial k) F] [Algebra (RatFunc k) F] [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
  (Ainf : Subring F) [IsDedekindDomain Ainf] [IsFractionRing Ainf F],
  let _ : DecidableEq (RatFunc k) := Classical.decEq _
  (∀ x : F, x ∈ Ainf ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x) →
∀ (m : ℕ), 1 ≤ m →
let q : ℕ := Fintype.card k
let Afin := FunctionField.ringOfIntegers k F
let FinP := IsDedekindDomain.HeightOneSpectrum Afin
let InfP := IsDedekindDomain.HeightOneSpectrum Ainf
let A := IsDedekindDomain.FiniteAdeleRing Afin F × (∀ w : InfP, w.adicCompletion F)
let O_A : Subring A :=
  { carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
    mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
    one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩, add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
    zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
    neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
let G := Matrix.GeneralLinearGroup (Fin (m + m)) A
let K0 : Subgroup G := (Matrix.GeneralLinearGroup.map O_A.subtype).range
let diagEmb : F →+* A := RingHom.prod (IsDedekindDomain.FiniteAdeleRing.algebraMap Afin F) (RingHom.pi (fun w : InfP => (algebraMap F (w.adicCompletion F))))
let G_F : Subgroup G := (Matrix.GeneralLinearGroup.map diagEmb).range
let P : Subgroup G := Subgroup.closure { g : G | ∀ i j : Fin (m + m), m ≤ i.1 → j.1 < m → g.val i j = 0 }
let N : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧ (∀ i j : Fin (m + m), i ≠ j → ¬ (i.1 < m ∧ m ≤ j.1) → u.val i j = 0) }
let M : Subgroup G := Subgroup.closure { g : G | (∀ i j : Fin (m + m), (i.1 < m ∧ m ≤ j.1) ∨ (m ≤ i.1 ∧ j.1 < m) → g.val i j = 0) }
let P_F : Subgroup G := P ⊓ G_F
let M_F : Subgroup G := M ⊓ G_F
let N_F : Subgroup N := G_F.comap N.subtype
let resDegFin : FinP → ℕ := fun v => Nat.log q (Nat.card (Afin ⧸ v.asIdeal))
let resDegInf : InfP → ℕ := fun w => Nat.log q (Nat.card (Ainf ⧸ w.asIdeal))
let evalFin : ∀ v : FinP, A →+* v.adicCompletion F := fun v =>
  { toFun := fun a => a.1 v
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let evalInf : ∀ w : InfP, A →+* w.adicCompletion F := fun w =>
  { toFun := fun a => a.2 w
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
let adelicNorm : Aˣ → ℝ := fun a =>
  let eFin : FinP → ℤ := fun v =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalFin v).toMonoidHom a).ne_zero))
  let eInf : InfP → ℤ := fun w =>
    Multiplicative.toAdd (WithZero.unzero (Valued.v.ne_zero_iff.mpr (Units.map (evalInf w).toMonoidHom a).ne_zero))
  (q : ℝ) ^ ((∑' v : FinP, (resDegFin v : ℤ) * eFin v) + (∑' w : InfP, (resDegInf w : ℤ) * eInf w))
let blkNorm : M → ℝ := fun x =>
  let d1 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨i.1, Nat.lt_add_right m i.2⟩ ⟨j.1, Nat.lt_add_right m j.2⟩)
  let d2 : A := Matrix.det (Matrix.of fun i j : Fin m => x.1.val ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩)
  @dite ℝ (IsUnit d1 ∧ IsUnit d2) (Classical.propDecidable _) (fun h => adelicNorm h.1.unit / adelicNorm h.2.unit) (fun _ => (1 : ℝ))
let blkDiag : Aˣ → Aˣ → G := fun z₁ z₂ =>
  Units.mk
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then (z₁ : A) else (z₂ : A)))
    (Matrix.diagonal (fun i : Fin (m + m) => if i.1 < m then z₁.inv else z₂.inv))
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.val_inv]
      · simp only [h, ite_false, z₂.val_inv])
    (by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      by_cases h : i.1 < m
      · simp only [h, ite_true, z₁.inv_val]
      · simp only [h, ite_false, z₂.inv_val])
∀ (K : Subgroup G), K ≤ K0 → (K.subgroupOf K0).FiniteIndex →
∀ (ω₁ ω₂ : Aˣ →* ℂˣ), (∀ a : Aˣ, ‖(ω₁ a : ℂ)‖ = 1) → (∀ a : Aˣ, ‖(ω₂ a : ℂ)‖ = 1) →
let isCuspSec : (Aˣ →* ℂˣ) → (Aˣ →* ℂˣ) → (G → ℂ) → Prop := fun ψ₁ ψ₂ f =>
  (∀ γ ∈ M_F, ∀ g : G, f (γ * g) = f g) ∧
  (∀ u ∈ N, ∀ g : G, f (u * g) = f g) ∧
  (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
  (∀ z₁ z₂ : Aˣ, ∀ g : G, f (blkDiag z₁ z₂ * g) = (ψ₁ z₁ : ℂ) * (ψ₂ z₂ : ℂ) * f g) ∧
  (∀ (r : ℕ) (side : Bool), 1 ≤ r → r < m →
    let shift : ℕ := if side then m else 0
    let Nr : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin (m + m), u.val i i = 1) ∧
      (∀ i j : Fin (m + m), i ≠ j → ¬ (shift ≤ i.1 ∧ i.1 < shift + r ∧ shift + r ≤ j.1 ∧ j.1 < shift + m) → u.val i j = 0) }
    let NrF : Subgroup Nr := G_F.comap Nr.subtype
    ∀ g : G,
      let Hg : Subgroup Nr := NrF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap Nr.subtype)
      ∀ S : Finset (Nr ⧸ Hg), (∀ x : Nr ⧸ Hg, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
let twist : (G → ℂ) → ℂ → G → ℂ := fun f s g =>
  @dite ℂ (∃ (x : M) (u : N) (k₁ : K0), g = x.1 * u.1 * k₁.1) (Classical.propDecidable _)
    (fun h => ((blkNorm (Classical.choose h) : ℂ) ^ (s + ((m : ℂ) / 2))) * f g)
    (fun _ => 0)
let T : ℂ → ℂ := fun s => (q : ℂ) ^ (-s)
let w : G → ℂ := twist (fun _ => 1) 0
let lift : (G_F ⧸ (P_F.subgroupOf G_F)) → G → G :=
  fun γ g => ((Quotient.out γ).1)⁻¹ * g
let J : G → Type := fun g =>
  N ⧸ (N_F ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N.subtype))
let move : ∀ g, J g → G := fun g j => (Quotient.out j).1 * g
let U := sectionSpace diagEmb K blkDiag ω₁ ω₂
let V := sectionSpace diagEmb K blkDiag ω₂ ω₁
(∀ h : G → ℤ, (∀ f s g, twist f s g = twist f 0 g * T s ^ h g) →
  ∀ S₁ S₂ : Finset (G → ℂ), Submodule.span ℂ (↑S₁ : Set (G → ℂ)) = U →
    Submodule.span ℂ (↑S₂ : Set (G → ℂ)) = V →
    ∃ Q : Polynomial ℂ, (∀ s : ℂ, s.re = 0 → Q.eval (T s) ≠ 0) ∧
      let E := continued T Q h lift twist
      let B := recover T h move w E
      (∀ f ∈ S₁, regular Q h lift twist f ∧ Reflected T Q E B V f) ∧
      (∀ f ∈ S₂, regular Q h lift twist f ∧ Reflected T Q E B U f)) →
∃ (Q : Polynomial ℂ) (E : (G → ℂ) → ℂ → G → ℂ) (Mop : (G → ℂ) → ℂ → G → ℂ),
  Q ≠ 0 ∧
  (∀ f : G → ℂ, (isCuspSec ω₁ ω₂ f ∨ isCuspSec ω₂ ω₁ f) →
    (∀ s : ℂ, ((m : ℝ) / 2) < s.re → ∀ g : G,
      Summable (fun γ : G_F ⧸ (P_F.subgroupOf G_F) => twist f s (((Quotient.out γ).1)⁻¹ * g)) ∧
      E f s g = ∑' γ : G_F ⧸ (P_F.subgroupOf G_F), twist f s (((Quotient.out γ).1)⁻¹ * g) ∧
      let Hg : Subgroup N := N_F ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N.subtype)
      ∀ S : Finset (N ⧸ Hg), (∀ x : N ⧸ Hg, x ∈ S) →
        ((S.card : ℂ)⁻¹) * Finset.sum S (fun x => E f s ((Quotient.out x).1 * g)) =
          twist f s g + twist (Mop f s) (-s) g) ∧
    (∀ g : G, ∃ (k_E k_M : ℤ) (P_E P_M : Polynomial ℂ),
      (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 →
        E f s g = ((q : ℂ) ^ (-s)) ^ k_E * (Polynomial.eval ((q : ℂ) ^ (-s)) P_E / Polynomial.eval ((q : ℂ) ^ (-s)) Q) ∧
        Mop f s g = ((q : ℂ) ^ (-s)) ^ k_M * (Polynomial.eval ((q : ℂ) ^ (-s)) P_M / Polynomial.eval ((q : ℂ) ^ (-s)) Q)) ∧
      (∀ s₀ : ℂ, s₀.re = 0 →
        Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) P_E ∧
        Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) Q ≤ Polynomial.rootMultiplicity ((q : ℂ) ^ (-s₀)) P_M)) ∧
    (∀ s : ℂ, Polynomial.eval ((q : ℂ) ^ (-s)) Q ≠ 0 → Polynomial.eval ((q : ℂ) ^ s) Q ≠ 0 →
      (isCuspSec ω₁ ω₂ f → isCuspSec ω₂ ω₁ (Mop f s)) ∧
      (isCuspSec ω₂ ω₁ f → isCuspSec ω₁ ω₂ (Mop f s)) ∧
      (∀ g : G, E (Mop f s) (-s) g = E f s g) ∧
      (∀ g : G, Mop (Mop f s) (-s) g = f g)))) := by
  classical
  intro k _ _ F _ _ _ _ _ _ Ainf _ _ dec hs m hm q Afin FinP InfP A O G K0
    diagEmb G_F P N M P_F M_F N_F resDegFin resDegInf evalFin evalInf adelicNorm
    blkNorm blkDiag K hk hidx ω₁ ω₂ hω₁ hω₂ isCuspSec twist T w lift J move U V inputs
  have iwa (g : G) : ∃ (x : M) (u : N) (k₁ : K0), g = x.1 * u.1 * k₁.1 := by
    obtain ⟨d,hd⟩ := global_upper (↥Afin) (↥Ainf) F O (fun _ hf hi => ⟨hf,hi⟩) g
    let k₀ : G := Matrix.GeneralLinearGroup.map O.subtype d
    let b : Fin (m+m) → ℕ := fun i => if i.val < m then 0 else 1
    have hp : (g * k₀⁻¹).val.BlockTriangular b := by
      intro i j h
      apply hd
      change j.val < i.val
      dsimp only [b] at h
      split_ifs at h <;> omega
    obtain ⟨x,u,e,hx,hu,hu'⟩ := parabolic_factors (g * k₀⁻¹) hp
    have xm : x ∈ M := by
      apply Subgroup.subset_closure
      intro i j h
      apply hx
      dsimp only [b]
      split_ifs <;> omega
    have un : u ∈ N := by
      apply Subgroup.subset_closure
      refine ⟨hu,?_⟩
      intro i j h l
      apply hu' i j h
      dsimp only [b]
      split_ifs <;> omega
    exact ⟨⟨x,xm⟩,⟨u,un⟩,⟨k₀,d,rfl⟩,(mul_inv_eq_iff_eq_mul.mp e)⟩
  have hq : 0 < q := Fintype.card_pos
  have ht (s : ℂ) : T s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hq.ne'))
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : Infinite F := Infinite.of_injective _ (FunctionField.algebraMap_injective k F)
  have := infFinite Ainf hs
  have hpart : partProperty Afin Ainf F := polynomial_part k F Ainf hs
  obtain ⟨u,hu⟩ := uniformScale_exists (R := Afin) (S := Ainf) (F := F)
  have hframe := lattice_reduction resDegFin resDegInf m (principal_zero k F Ainf hs)
    (weight_pos k F Ainf hs) (fin_residues k F) (inf_residues k F Ainf hs) hpart hu
  have hz (a b : Aˣ) : pair (central m a) (central m b) = blkDiag a b :=
    Units.ext (central_eq m a b)
  have fu : FiniteDimensional ℂ U :=
    finite_sections hpart hu hframe hidx iwa U (section_props hz hω₁ hω₂)
  have fv : FiniteDimensional ℂ V :=
    finite_sections hpart hu hframe hidx iwa V (section_props hz hω₂ hω₁)
  obtain ⟨S₁,gen₁⟩ := Module.Finite.iff_fg.mp fu
  obtain ⟨S₂,gen₂⟩ := Module.Finite.iff_fg.mp fv
  have fac (f : G → ℂ) (x : G) : twist f 0 x = w x * f x := by
    dsimp only [twist,w]
    rw [dite_eq_left (iwa x),dite_eq_left (iwa x),mul_one]
  apply remaining_implies_target k F Ainf hs m hm K hk hidx ω₁ ω₂ hω₁ hω₂
  intro h htw
  obtain ⟨Q,haxis,hu₁,hv₁⟩ := inputs h htw S₁ S₂ gen₁ gen₂
  let s₁ : ℂ := (m : ℂ) / 2 + 1
  have hs₁ : (m : ℝ) / 2 < s₁.re := by simp [s₁]
  have sm (f : G → ℂ) (hf : f ∈ U ∨ f ∈ V) : summableSlices h lift twist f := by
    apply slice_of_absolute (ht s₁) (htw f s₁)
    exact GlobalSeries.absolute_convergence k F Ainf hs m hm K hk hidx ω₁ ω₂ hω₁ hω₂ f hf s₁ hs₁
  have sm₁ := fun (f : G → ℂ) (hf : f ∈ U) => sm f (Or.inl hf)
  have sm₂ := fun (f : G → ℂ) (hf : f ∈ V) => sm f (Or.inr hf)
  have r₁ := extend_regular fac gen₁ sm₁ (fun f h => (hu₁ f h).1)
  have r₂ := extend_regular fac gen₂ sm₂ (fun f h => (hv₁ f h).1)
  have a₁ := extend_reflection (T := T) (move := move) fac gen₁ sm₁ sm₂ r₁ r₂
    (fun f h => (hu₁ f h).2)
  have a₂ := extend_reflection (T := T) (move := move) fac gen₂ sm₂ sm₁ r₂ r₁
    (fun f h => (hv₁ f h).2)
  refine ⟨Q,haxis,?_⟩
  intro E B f hf
  change f ∈ U ∨ f ∈ V at hf
  refine ⟨hf.elim (r₁ f) (r₂ f),?_⟩
  intro s hn hn'
  refine ⟨fun h₁ => (a₁ f h₁ s hn hn').1,fun h₂ => (a₂ f h₂ s hn hn').1,?_⟩
  intro x
  rcases hf with hu' | hv'
  · exact congrFun (a₁ f hu' s hn hn').2 x
  · exact congrFun (a₂ f hv' s hn hn').2 x

end GlobalEis
