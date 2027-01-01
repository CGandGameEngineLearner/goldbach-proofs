import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Assemble

namespace GlobalEis
open GlobalSeries AdelicHN

lemma power_coordinate {q : ℕ} (hq : 1 < q) (v n : ℤ) (c : ℂ)
    (e : (((q : ℝ) ^ v : ℝ) : ℂ) ^ (-1+c) =
      (((q : ℝ) ^ v : ℝ) : ℂ) ^ (0+c) * ((q : ℂ) ^ (-(-1 : ℂ))) ^ n) : n = -v := by
  rw [power_split q (Nat.zero_lt_one.trans hq),zero_add,neg_neg,Complex.cpow_one] at e
  have hp : (1 : ℝ) < q := by exact_mod_cast hq
  have hn : (((q : ℝ) ^ v : ℝ) : ℂ) ^ c ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr
      (zpow_ne_zero _ (zero_lt_one.trans hp).ne')))
  apply (zpow_right_strictMono₀ hp).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow,Complex.ofReal_natCast] using (mul_left_cancel₀ hn e).symm

lemma extract_coordinate {q : ℕ} (hq : 1 < q) {P : Prop} [Decidable P] (p : P)
    (N : P → ℝ) (v n : ℤ) (c : ℂ) (hn : N p = (q : ℝ) ^ v)
    (e : (if z : P then (N z : ℂ) ^ (-1+c) * 1 else 0) =
      (if z : P then (N z : ℂ) ^ (0+c) * 1 else 0) * ((q : ℂ) ^ (-(-1 : ℂ))) ^ n) :
    n = -v := by
  rw [dite_eq_left p,dite_eq_left p,hn,mul_one,mul_one] at e
  exact power_coordinate hq v n c e

end GlobalEis

open GlobalEis GlobalSeries AdelicHN

set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 8000 in
theorem Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2 : (∀ (k : Type) [Field k] [Fintype k] (F : Type) [Field F]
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
  {/- All places -/carrier := { a : A | (∀ v : FinP, a.1 v ∈ v.adicCompletionIntegers F) ∧ (∀ w : InfP, a.2 w ∈ w.adicCompletionIntegers F) }
  /- Products   -/ mul_mem' := fun ha hb => ⟨fun v => Subring.mul_mem _ (ha.1 v) (hb.1 v), fun w => Subring.mul_mem _ (ha.2 w) (hb.2 w)⟩
  /- Unit       -/ one_mem' := ⟨fun v => Subring.one_mem _, fun w => Subring.one_mem _⟩
  /- Sums       -/ add_mem' := fun ha hb => ⟨fun v => Subring.add_mem _ (ha.1 v) (hb.1 v), fun w => Subring.add_mem _ (ha.2 w) (hb.2 w)⟩
  /- Zero       -/ zero_mem' := ⟨fun v => Subring.zero_mem _, fun w => Subring.zero_mem _⟩
  /- Negatives  -/ neg_mem' := fun ha => ⟨fun v => Subring.neg_mem _ (ha.1 v), fun w => Subring.neg_mem _ (ha.2 w)⟩ }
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
    blkNorm blkDiag K hk hidx ω₁ ω₂ hω₁ hω₂ isCuspSec twist
  let T : ℂ → ℂ := fun s => (q : ℂ) ^ (-s)
  let w : G → ℂ := twist (fun _ => 1) 0
  let lift : (G_F ⧸ (P_F.subgroupOf G_F)) → G → G :=
    fun γ g => ((Quotient.out γ).1)⁻¹ * g
  let J : G → Type := fun g =>
    N ⧸ (N_F ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N.subtype))
  let move : ∀ g, J g → G := fun g j => (Quotient.out j).1 * g
  let U := sectionSpace diagEmb K blkDiag ω₁ ω₂
  let V := sectionSpace diagEmb K blkDiag ω₂ ω₁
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
  have hb (x : M) : blkNorm x ≠ 0 := by
    have ha (a : Aˣ) : adelicNorm a ≠ 0 :=
      zpow_ne_zero _ (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)
    dsimp only [blkNorm]
    split
    · exact div_ne_zero (ha _) (ha _)
    · exact one_ne_zero
  have hw (g : G) : w g ≠ 0 := by
    dsimp only [w,twist]
    rw [dite_eq_left (iwa g),mul_one]
    exact Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr (hb _)))

  have hq1 : 1 < q := Fintype.one_lt_card (α := k)
  have hJ (x : G) : Finite (J x) := finite_average
    (ad_coding (fin_residues k F) (inf_residues k F Ainf hs)) (scale_approx hpart hu)
    ad_denominators ad_units K hidx m x
  let spaces : Bool → Submodule ℂ (G → ℂ) := fun side => if side then V else U
  have fin (e : Bool) : FiniteDimensional ℂ (spaces e) := by
    cases e
    · exact finite_sections hpart hu hframe hidx iwa U (section_props hz hω₁ hω₂)
    · exact finite_sections hpart hu hframe hidx iwa V (section_props hz hω₂ hω₁)
  apply finite_criterion k F Ainf hs m hm K hk hidx ω₁ ω₂ hω₁ hω₂
  intro h htw S₁ S₂ gen₁ gen₂
  let s₁ : ℂ := (m : ℂ) / 2 + 1
  have hs₁ : (m : ℝ) / 2 < s₁.re := by simp [s₁]
  have sm (f : G → ℂ) (hf : f ∈ U ∨ f ∈ V) : summableSlices h lift twist f := by
    apply slice_of_absolute (ht s₁) (htw f s₁)
    exact GlobalSeries.absolute_convergence k F Ainf hs m hm K hk hidx ω₁ ω₂ hω₁ hω₂ f hf s₁ hs₁
  have hl (f : G → ℂ) (hf : f ∈ U ∨ f ∈ V) : lower h lift twist f := by
    have sec : SectionData diagEmb K f :=
      hf.elim (section_props hz hω₁ hω₂ f) (section_props hz hω₂ hω₁ f)
    have val := norm_range hpart hu hframe hidx iwa sec
    have base (x : G) : twist f (-((m : ℂ)/2)) x = f x := by
      dsimp only [twist]
      rw [dite_eq_left (iwa x),neg_add_cancel,Complex.cpow_zero,one_mul]
    apply lower_of_cut
    intro x
    exact cut_twist (lift := lift) (tw := twist) (h := h) (Fintype.one_lt_card (α := k)) (htw f)
      val base (GlobalSeries.absolute_convergence k F Ainf hs m hm K hk hidx ω₁ ω₂ hω₁ hω₂ f hf s₁ hs₁) x 0
  have normdet (a : H m A) : adelicNorm (Matrix.GeneralLinearGroup.det a) =
      (q : ℝ) ^ volumeDeg resDegFin resDegInf a := by
    dsimp only [adelicNorm]
    simp only [WithZero.toAdd_unzero_eq_log]
    rfl
  have blocknorm (x : M) (a b : H m A) (he : x.val = pair a b) :
      blkNorm x = (q : ℝ) ^ (volumeDeg resDegFin resDegInf a - volumeDeg resDegFin resDegInf b) := by
    have h₁ : (Matrix.of fun i j : Fin m => x.val.val ⟨i.1, Nat.lt_add_right m i.2⟩ ⟨j.1, Nat.lt_add_right m j.2⟩) = a.val := by
      apply Matrix.ext
      intro i j
      rw [he]
      exact bll a.val 0 0 b.val i j
    have h₂ : (Matrix.of fun i j : Fin m => x.val.val ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩ ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩) = b.val := by
      apply Matrix.ext
      intro i j
      rw [he]
      exact bhh a.val 0 0 b.val i j
    have hh : IsUnit a.val.det ∧ IsUnit b.val.det :=
      ⟨(Matrix.GeneralLinearGroup.det a).isUnit,(Matrix.GeneralLinearGroup.det b).isUnit⟩
    dsimp only [blkNorm]
    rw [h₁,h₂,dite_eq_left hh]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans hq1).ne'
    rw [show hh.1.unit = Matrix.GeneralLinearGroup.det a from Units.ext rfl,
      show hh.2.unit = Matrix.GeneralLinearGroup.det b from Units.ext rfl,
      normdet,normdet,zpow_sub₀ hq']

  have hc : coordinates resDegFin resDegInf h := by
    intro g
    obtain ⟨r,k₁,e⟩ := Classical.choose_spec (iwa g)
    obtain ⟨a,b,he⟩ := levi_split (m := m) (Classical.choose (iwa g)).property
    rw [he] at e
    refine ⟨a,b,r.val,r.property,k₁.val,k₁.property,e,?_⟩
    have ht' := htw (fun _ => 1) (-1) g
    exact (extract_coordinate hq1 (iwa g) (fun z => blkNorm (Classical.choose z))
      _ (h g) ((m : ℂ)/2) (blocknorm _ a b he) ht').trans (neg_sub _ _)
  have deep : deepCover G_F K h := deep_cover (weight_pos k F Ainf hs) hc hpart hu
    (lattice_reduction resDegFin resDegInf (m+m) (principal_zero k F Ainf hs)
      (weight_pos k F Ainf hs) (fin_residues k F) (inf_residues k F Ainf hs) hpart hu) hidx
  have fac (f : G → ℂ) (x : G) : twist f 0 x = w x * f x := by
    dsimp only [twist,w]
    rw [dite_eq_left (iwa x),dite_eq_left (iwa x),mul_one]
  have low (e : Bool) (f : G → ℂ) (hf : f ∈ spaces e) : lower h lift twist f := by
    cases e
    · exact hl f (.inl hf)
    · exact hl f (.inr hf)

  let χ : Bool → Aˣ →* ℂˣ := fun e => if e then ω₂ else ω₁
  have hχ (e : Bool) (a : Aˣ) : ‖(χ e a : ℂ)‖ = 1 := by
    cases e
    · exact hω₁ a
    · exact hω₂ a
  have hZ : Packet.Cuspidal.blk (A := A) m = blkDiag :=
    funext fun a => funext fun b => hz a b
  have hU (e : Bool) : spaces e =
      sectionSpace diagEmb K (Packet.Cuspidal.blk m) (χ e) (χ (!e)) := by
    rw [hZ]
    cases e <;> rfl
  have weightEq (g : G) : w g = Packet.Cuspidal.rho q m ^ h g := by
    apply Packet.Cuspidal.weight_formula hq1 m (h g) (w g)
    have base : twist (fun _ => 1) (-((m : ℂ)/2)) g = 1 := by
      dsimp only [twist]
      rw [dite_eq_left (iwa g),neg_add_cancel,Complex.cpow_zero,one_mul]
    exact base.symm.trans (htw (fun _ => 1) _ g)
  have sm' (e : Bool) (f : G → ℂ) (hf : f ∈ spaces e) : summableSlices h lift twist f := by
    cases e
    · exact sm f (.inl hf)
    · exact sm f (.inr hf)
  have data : Packet.Cuspidal.input diagEmb K h w spaces twist :=
    ⟨fac,hw,sm',low,hJ⟩
  obtain ⟨D,d₁,d₂,B,B₁,B₂,B₃⟩ :=
    Packet.Cuspidal.build hq1 (principal_zero k F Ainf hs) (weight_pos k F Ainf hs)
      (fin_residues k F) (inf_powers k F Ainf hs) hpart hu hm hk hidx hc weightEq χ hχ hU data
  have hm' : B.Matches lift twist (Packet.Slices.shifts G_F K) := ⟨B₁,hJ,B₂⟩
  obtain ⟨Q,axis,done⟩ := B.solve hm' hw low fin deep B₃
  have p₁ (f) (hf : f ∈ S₁) : pairing Q h lift twist w move V f :=
    done false f (show f ∈ U from gen₁.le (Submodule.subset_span (show f ∈ (S₁ : Set _) from hf)))
  have p₂ (f) (hf : f ∈ S₂) : pairing Q h lift twist w move U f :=
    done true f (show f ∈ V from gen₂.le (Submodule.subset_span (show f ∈ (S₂ : Set _) from hf)))
  have hi (s : ℂ) : T (-s) = (T s)⁻¹ := by
    unfold T
    rw [neg_neg,Complex.cpow_neg,inv_inv]
  exact ⟨Q,fun s hs => axis _ (ht s) (unitary hq hs),
    pair_criterion gen₁ gen₂ ht hi hw fac hl sm p₁ p₂⟩
