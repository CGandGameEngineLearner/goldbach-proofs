import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Finite
import Mathlib.FieldTheory.Finite.GaloisField

namespace LB4
noncomputable section
open Field Filter
open scoped Topology

variable {F : Type} [Field F] {n p : ℕ}

theorem constants_open (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (d : ℕ) (hd : d ≠ 0) :
    ∀ᶠ g : Aut F in 𝓝 1, ∀ i, Forward p g i → d ∣ i := by
  let : Algebra (ZMod p) (AlgebraicClosure F) := ZMod.algebra _ _
  let f : GaloisField p d →ₐ[ZMod p] AlgebraicClosure F := IsAlgClosed.lift
  have hcard := GaloisField.card p d hd
  let : Fintype (GaloisField p d) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  have hf (x : GaloisField p d) : IsConst p (f x) := by
    refine ⟨d,Nat.pos_of_ne_zero hd,?_⟩
    rw [← map_pow,← hcard,FiniteField.pow_card]
  have h : ∀ᶠ g : Aut F in 𝓝 1, ∀ x, g (f x) = f x :=
    Filter.eventually_all.mpr (fun x => ev_agree 1 (f x))
  filter_upwards [h] with g hg
  intro i hi
  rw [← GaloisField.finrank p hd,← FiniteField.orderOf_frobeniusAlgHom]
  apply orderOf_dvd_of_pow_eq_one
  apply AlgHom.ext
  intro x
  rw [AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,ZMod.card]
  apply f.injective
  change f (x ^ (p ^ i)) = f x
  rw [map_pow,← hi _ (hf x),hg]

theorem forward_power (s : Aut F) {i : ℕ} (hs : Forward p s i) (m : ℕ) :
    Forward p (s^m) (i*m) := by
  induction m with
  | zero =>
    intro x _
    rw [pow_zero,mul_zero,pow_zero,pow_one]
    rfl
  | succ m ih =>
    intro x hx
    rw [pow_succ,Nat.mul_succ]
    change (s^m) (s x) = _
    rw [hs x hx,map_pow,ih x hx,← pow_mul,pow_add]

theorem forward_cancel (s g : Aut F) (i : ℕ) (hs : Forward p s i) (hg : Forward p g i) :
    s⁻¹*g ∈ Geometric p F := by
  intro x hx
  change s.symm (g x) = _
  apply s.injective
  rw [s.apply_symm_apply,hg x hx,hs x hx]

theorem power_fixes (J : IntermediateField F (AlgebraicClosure F)) [Normal F J]
    (s : Aut F) {i : ℕ} (hi : Nat.card Gal(J/F) ∣ i) : s^i ∈ J.fixingSubgroup := by
  obtain ⟨k,rfl⟩ := hi
  rw [← J.restrictNormalHom_ker,MonoidHom.mem_ker,map_pow,pow_mul,pow_card_eq_one',one_pow]

variable {A : Type} [CommGroup A] [Finite A]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (a : Action F n) (c : Aut F → Y n → A)
    (hL : ∀ g : Aut F, (∀ y : L, g y.val = y.val) → a g = 1)
    (hcc : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g*h) μ = c g μ * c h (twist a g μ))

omit [Finite A] in
include hcc in
theorem power_value (s : Aut F) (hs : s ∈ Weil p F) (ha : a s = 1)
    (h1 : ∀ μ, c 1 μ = 1) (i : ℕ) (μ : Y n) : c (s^i) μ = c s μ ^ i := by
  have hw (m : ℕ) : s^m ∈ Weil p F := by
    induction m with
    | zero => rw [pow_zero];exact geometric_in_weil (geom_one F p)
    | succ m ih => rw [pow_succ];exact weil_mul ih hs
  induction i with
  | zero => rw [pow_zero,h1,pow_zero]
  | succ i ih =>
    have htw : twist a s μ = μ := by
      apply AddMonoidHom.ext
      intro x
      change μ (a s x) = μ x
      rw [ha]
      rfl
    rw [pow_succ',hcc s hs _ (hw _),htw,ih,pow_succ']

set_option maxHeartbeats 1100000 in
include hL hcc in
theorem finite_kernel [Fact p.Prime] [CharP F p]
    (J : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F J] [Normal F J]
    (hk : ∀ g ∈ Geometric p F, g ∈ J.fixingSubgroup → ∀ μ, c g μ = 1) :
    ∃ R : IntermediateField F (AlgebraicClosure F), FiniteDimensional F R ∧ Normal F R ∧
      ∀ g ∈ Weil p F, g ∈ R.fixingSubgroup → a g = 1 ∧ ∀ μ, c g μ = 1 := by
  classical
  have h1 := hk 1 (geom_one F p) J.fixingSubgroup.one_mem
  have hfor : ∀ᶠ g : Aut F in 𝓝 1, ∀ i, Forward p g i → ∀ μ, c g μ = 1 := by
    by_cases h : ∃ d : ℕ, 0 < d ∧ ∃ s : Aut F, Forward p s d
    · obtain ⟨d,hd,s,hs⟩ := h
      let b := Nat.card Gal(L/F) * Nat.card Gal(J/F)
      have hb : 0 < b := Nat.mul_pos Nat.card_pos Nat.card_pos
      have fixL : s^b ∈ L.fixingSubgroup := power_fixes L s (dvd_mul_right _ _)
      have fixJ : s^b ∈ J.fixingSubgroup := power_fixes J s (dvd_mul_left _ _)
      have ha : a (s^b) = 1 := hL _ (fun y =>
        fixL y)
      have hsb := forward_power s hs b
      have hD := constants_open F p (d*b*Nat.card A) (Nat.mul_pos (Nat.mul_pos hd hb) Nat.card_pos).ne'
      filter_upwards [hD,J.fixingSubgroup_isOpen.mem_nhds J.fixingSubgroup.one_mem] with g hdiv hj
      intro i hi μ
      obtain ⟨k,rfl⟩ := hdiv i hi
      rw [Nat.mul_assoc (d*b)] at hi
      let z := (s^b)^(Nat.card A*k)
      have hz := forward_power _ hsb (Nat.card A*k)
      have hw : z ∈ Weil p F := ⟨_,Or.inl hz⟩
      have key : z⁻¹*g ∈ Geometric p F := forward_cancel _ _ _ hz hi
      have h0 : c z μ = 1 := by
        unfold z
        rw [power_value a c hcc _ ⟨_,Or.inl hsb⟩ ha h1,
          pow_mul,pow_card_eq_one',one_pow]
      have eq := hcc z hw _ (geometric_in_weil key) μ
      have hmem : z⁻¹*g ∈ J.fixingSubgroup :=
        J.fixingSubgroup.mul_mem (J.fixingSubgroup.inv_mem (J.fixingSubgroup.pow_mem fixJ _)) hj
      rw [mul_inv_cancel_left,hk _ key hmem,h0,one_mul] at eq
      exact eq
    · filter_upwards [J.fixingSubgroup_isOpen.mem_nhds J.fixingSubgroup.one_mem] with g hj
      intro i hi
      rcases i.eq_zero_or_pos with rfl|hi'
      · exact hk _ (fun x hx => by rw [hi x hx,pow_zero,pow_one]) hj
      exact (h ⟨i,hi',g,hi⟩).elim
  have ha' : ∀ᶠ g : Aut F in 𝓝 1, a g = 1 := by
    filter_upwards [L.fixingSubgroup_isOpen.mem_nhds L.fixingSubgroup.one_mem] with g hg
    exact hL _ (fun y => hg y)
  have hboth : ∀ᶠ g : Aut F in 𝓝 1, g ∈ Weil p F → a g = 1 ∧ ∀ μ, c g μ = 1 := by
    have hinv : ∀ᶠ g : Aut F in 𝓝 1, ∀ i, Forward p g⁻¹ i → ∀ μ, c g⁻¹ μ = 1 :=
      by
        have hlim : Tendsto Inv.inv (𝓝 (1 : Aut F)) (𝓝 (1 : Aut F)) := by
          simpa using (continuous_inv.tendsto (1 : Aut F))
        exact hlim.eventually hfor
    filter_upwards [ha',hfor,hinv] with g ha hf hb
    intro hg
    refine ⟨ha,?_⟩
    obtain ⟨i,hi|hi⟩ := hg
    · exact hf i hi
    intro μ
    have e := hcc g ⟨i,Or.inr hi⟩ g⁻¹ ⟨i,Or.inl hi⟩ μ
    rw [mul_inv_cancel,h1,hb i hi,mul_one] at e
    exact e.symm
  obtain ⟨R,hR,hN,hr⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F)
    {g | g ∈ Weil p F → a g = 1 ∧ ∀ μ, c g μ = 1}).mp hboth
  exact ⟨R,hR,hN,fun g hg hj => hr hj hg⟩

end
end LB4

namespace LB4

def RayLaw : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (a : Action F n) (W : Prolong F) (U : Set (Place F))
    (γ : ∀ v, D (W v)) (t : ∀ v, K (W v)) (ht : ∀ v, Uniform (W v) (t v))
    (m : ℕ) (_hm : 1 < m) (c : Aut F → Y n → Multiplicative (ZMod m)),
    (∀ g : Aut F, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, Above v (W v)) → (∀ v, Frob v (W v) (γ v)) →
    (∀ g ∈ Weil p F, ∀ μ ν, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite → (∀ v ∈ U, ∀ s ∈ (W v).inertiaSubgroup F,
      a s.val = 1 ∧ ∀ μ, c s.val μ = 1) →
    (∃ J : IntermediateField F (AlgebraicClosure F), FiniteDimensional F J ∧ Normal F J ∧
      ∀ g ∈ Weil p F, ∀ h ∈ Weil p F,
        g⁻¹*h ∈ J.fixingSubgroup →
          a g = a h ∧ c g = c h) →
    ∃ r : ℕ, ∀ x : Adeles L a W, Rational L a W x.val →
      ∀ d : Place F → Y n, AtLevel a W U t ht r x.val d →
        (∏ᶠ v, c (γ v).val (d v)) = 1


theorem weil_inv {F : Type} [Field F] {p : ℕ}
    {g : Aut F} (hg : g ∈ Weil p F) : g⁻¹ ∈ Weil p F := by
  obtain ⟨i,hi|hi⟩ := hg
  · refine ⟨i,Or.inr ?_⟩
    rw [inv_inv]
    exact hi
  · exact ⟨i,Or.inl hi⟩

theorem cyclic_of_ray (law : RayLaw) : CyclicReciprocity := by
  intro p n _ F _ _ _ L _ _ a W U γ t ht m hm c hL hW hγ hadd hcc hf hi hk
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  let : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  obtain ⟨J,hJ,hn,hk⟩ := hk
  obtain ⟨R,hR,hN,he⟩ := finite_kernel L a c hL hcc J hk
  refine law p n F L a W U γ t ht m hm c hL hW hγ hadd hcc hf hi ⟨R,hR,hN,?_⟩
  intro g hg h hh e
  have hwe := weil_mul (weil_inv hg) hh
  obtain ⟨ha,hc⟩ := he _ hwe e
  constructor
  · rw [map_mul,map_inv,inv_mul_eq_one] at ha
    exact ha
  · funext μ
    have u := hcc _ hg _ hwe μ
    rw [mul_inv_cancel_left,hc,mul_one] at u
    exact u.symm
end LB4

set_option maxHeartbeats 1500000 in
theorem LB4.reduce_to_ray (law : LB4.RayLaw) : (by
  classical
  exact
    ∀ (p l n : ℕ) [Fact p.Prime] [Fact l.Prime]
      (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
      [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
      [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ),
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let M := Fin n → ℤ
    let Y := M →+ ℤ
    let consts := fun x : E => ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x
    let geom := {g : G | ∀ x : E, consts x → g x = x}
    let weil := {g : G | ∃ r : ℕ,
      (∀ x : E, consts x → g x = x ^ (p ^ r)) ∨
      (∀ x : E, consts x → (g⁻¹) x = x ^ (p ^ r))}
    ∀ (L : IntermediateField F E) [FiniteDimensional F L] [IsGalois F L]
      (a : G →* (M ≃ₗ[ℤ] M)) (c : G → Y → kˣ) (B : Subalgebra (Padic l) k)
      (W : P → ValuationSubring E),
    let D := fun v : P => (W v).decompositionSubgroup F
    let U := {v : P | ∀ γ ∈ (W v).inertiaSubgroup F,
      a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let frob := fun (v : P) (γ : D v) =>
      ∀ x : W v, (W v).valuation ((γ⁻¹).val x.val - x.val ^ (q v)) < 1
    let K := fun v : P => (W v).valuation.Completion
    let j := fun (v : P) (y : E) => (↑(WithVal.toVal (W v).valuation y) : K v)
    let base := fun v : P => closure (Set.range fun t : F => j v (algebraMap F E t))
    let uniform := fun (v : P) (t : K v) => t ∈ base v ∧ t ≠ 0 ∧
      (∀ y ∈ base v, Valued.v (R := K v) y < 1 ↔
        ∃ b ∈ base v, Valued.v (R := K v) b ≤ 1 ∧ y = t * b)
    let X := (v : P) → M → (K v)ˣ
    let integral := fun (v : P) (x : M → (K v)ˣ) =>
      ∀ m : M, Valued.v (R := K v) (x m).val = 1
    let points := fun (v : P) (x : M → (K v)ˣ) =>
      (∀ m m' : M, x (m + m') = x m * x m') ∧
      ∀ (γ : D v) (m : M), ((x m).val, (x (a γ.val m)).val) ∈
        closure (Set.range fun y : L => (j v y.val, j v (γ.val y.val)))
    let rational := fun x : X => ∃ b : M → Lˣ,
      (∀ m m' : M, b (m + m') = b m * b m') ∧
      (∀ (g : G) (m : M), g (b m).val.val = (b (a g m)).val.val) ∧
      ∀ v m, (x v m).val = j v (b m).val.val
    let single := fun (v : P) (μ : Y) (t : K v) (x : X) =>
      (∀ w, w ≠ v → x w = 1) ∧
      ∀ m, (x v m).val = t ^ (μ m)
    p ≠ l →
    (∀ g : G, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, (W v).comap (algebraMap F E) = v.val) →
    FiniteDimensional (Padic l) B →
    (∀ g ∈ weil, ∀ μ : Y, (c g μ).val ∈ B) →
    (∀ μ : Y, ContinuousOn (fun g => (c g μ).val) geom) →
    (∀ g ∈ weil, ∀ μ ν : Y, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ weil, ∀ h ∈ weil, ∀ μ : Y,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite →
    ∃ A : Subgroup X, (∀ x : X, x ∈ A ↔
      (∀ v, points v (x v)) ∧ Set.Finite {v : P | ¬ integral v (x v)}) ∧
    ∃ H : Subgroup A, (∀ x : A, x ∈ H ↔ rational x.val) ∧
    ∃ χ : (A ⧸ H) →* ℂˣ,
      let f := fun x : A => χ (QuotientGroup.mk' H x)
      (∃ N : ∀ v, Set (K v), (∀ v, IsOpen (N v) ∧ 1 ∈ N v) ∧
        ∀ x : A, (∀ v ∈ U, integral v (x.val v)) →
          (∀ v ∉ U, ∀ m, (x.val v m).val ∈ N v) → f x = 1) ∧
      ∀ v ∈ U, (∃ γ : D v, frob v γ ∧ γ.val ∈ weil) ∧ (∃ t, uniform v t) ∧
        ∀ γ : D v, frob v γ → γ.val ∈ weil ∧
        ∀ μ : Y, (∀ (δ : D v) (m : M), μ (a δ.val m) = μ m) →
        ∀ t, uniform v t →
          (∃ x : A, single v μ t x.val) ∧
          ∀ x : A, single v μ t x.val → (f x).val = ι (c γ.val μ).val) :=
  LB4.reduce_to_cyclic (LB4.cyclic_of_ray law)
