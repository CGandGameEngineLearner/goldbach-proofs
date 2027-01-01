import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Factor
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Bockstein

namespace LB4
open Field
noncomputable section

variable {F : Type} [Field F] {p : ℕ}

def EqualOn (J : IntermediateField F (AlgebraicClosure F)) [Normal F J] (g h : Aut F) :=
  AlgEquiv.restrictNormalHom J g = AlgEquiv.restrictNormalHom J h

theorem eq_on_iff (J : IntermediateField F (AlgebraicClosure F)) [Normal F J]
    (g h : Aut F) : EqualOn J g h ↔ g⁻¹*h ∈ J.fixingSubgroup := by
  rw [← J.restrictNormalHom_ker,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  rfl

/-- A normalized multiplicative 2-cocycle with finite field of definition
and finite quotient of definition. -/
structure FactorSet (p : ℕ) (L J : IntermediateField F (AlgebraicClosure F)) [Normal F J]
    (C : Aut F → Aut F → AlgebraicClosure F) : Prop where
  nz : ∀ g h, C g h ≠ 0
  mem : ∀ g h, C g h ∈ L
  normal : ∀ h ∈ Weil p F, C 1 h = 1 ∧ C h 1 = 1
  cocycle : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ k ∈ Weil p F,
    g (C h k) * C g (h*k) = C (g*h) k * C g h
  factor : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ g' ∈ Weil p F, ∀ h' ∈ Weil p F,
    EqualOn J g g' → EqualOn J h h' → C g h = C g' h'

/-- The global sum of local invariants, in integral form. This assertion
involves only finite factor sets with values in a splitting field. -/
def GlobalSum : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (J : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F J] [Normal F J]
    (W : Prolong F) (U : Set (Place F))
    (γ : ∀ v, D (W v)) (t : ∀ v, K (W v)),
    (∀ v, Above v (W v)) → (∀ v, Frob v (W v) (γ v)) →
    (∀ v, Uniform (W v) (t v)) → Uᶜ.Finite →
    ∃ r : ℕ, ∀ C : Aut F → Aut F → AlgebraicClosure F, FactorSet p L J C →
      (∀ v ∈ U, ∀ s ∈ (W v).inertiaSubgroup F, ∀ h ∈ Weil p F,
        C s.val h = 1 ∧ C h s.val = 1) →
      (∀ v ∉ U, ∀ g h, (W v).valuation (C g h - 1) < Valued.v (t v) ^ r) →
      ∀ z : Place F → Aut F → Aut F → ℤ, ∀ S : Finset (Place F),
        (∀ v ∉ S, ∀ g h, z v g h = 0) →
        (∀ v ∉ U, ∀ g h, z v g h = 0) →
        (∀ v ∈ U, ∀ g h, (W v).valuation (C g h) = Valued.v (t v) ^ (z v g h)) →
        let e := Nat.card Gal(J/F)
        (e : ℤ) ∣ ∑ v ∈ S, ∑ i ∈ Finset.range e, z v ((γ v).val^i) (γ v).val

variable {n m : ℕ} [NeZero m]
    (L J : IntermediateField F (AlgebraicClosure F)) [Normal F J]
    (a : Action F n) (c : Aut F → Y n → Cyc m)
    (hadd : ∀ g ∈ Weil p F, ∀ μ ν, c g (μ + ν) = c g μ * c g ν)
    (hcc : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g*h) μ = c g μ * c h (twist a g μ))
    (hj : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F,
      g⁻¹*h ∈ J.fixingSubgroup → a g = a h ∧ c g = c h)
    (b : M n → Lˣ)
    (hb : ∀ x y, b (x+y) = b x * b y)
    (eb : ∀ (g : Aut F) x, g (b x).val.val = (b (a g x)).val.val)

include hb in
theorem b_zero : b 0 = 1 := by
  have h := hb 0 0
  rw [zero_add] at h
  exact mul_left_cancel (show b 0 * b 0 = b 0 * 1 by rw [← h,mul_one])

include hadd hcc hj hb eb in
theorem boundary_factor :
    FactorSet p L J (fun g h => (b (boundary a c g h)).val.val) := by
  refine ⟨fun g h he => (b _).ne_zero (Subtype.ext he),
    fun g h => (b _).val.property,?_,?_,?_⟩
  · intro h hh
    have hw : 1 ∈ Weil p F := geometric_in_weil (geom_one F p)
    have hc (μ : Y n) : c 1 μ = 1 := by
      have e := hcc _ hw _ hw μ
      rw [one_mul] at e
      have ht : twist a 1 μ = μ := by
        apply AddMonoidHom.ext
        intro x
        change μ (a 1 x) = μ x
        rw [map_one]
        rfl
      rw [ht] at e
      exact mul_left_cancel (show c 1 μ * c 1 μ = c 1 μ * 1 by rw [← e,mul_one])
    obtain ⟨e,f⟩ := boundary_trivial a c hcc 1 h hw hh (map_one _) hc
    rw [e,f,b_zero L b hb]
    exact ⟨rfl,rfl⟩
  · intro g hg h hh k hk
    rw [eb,mul_comm (b (boundary a c (g*h) k)).val.val (b (boundary a c g h)).val.val]
    have e := congrArg b (boundary_is_cocycle a c hadd hcc g h k hg hh hk)
    rw [hb,hb] at e
    exact congrArg (fun x : Lˣ => x.val.val) e.symm
  · intro g hg h hh g' hg' h' hh' eg eh
    have egh : EqualOn J (g*h) (g'*h') := by
      unfold EqualOn at *
      rw [map_mul,map_mul,eg,eh]
    obtain ⟨ea,ec⟩ := hj g hg g' hg' ((eq_on_iff _ _ _).mp eg)
    have ed := (hj h hh h' hh' ((eq_on_iff _ _ _).mp eh)).2
    have ee := (hj _ (weil_mul hg hh) _ (weil_mul hg' hh') ((eq_on_iff _ _ _).mp egh)).2
    have e : boundary a c g h = boundary a c g' h' := by
      funext i
      unfold boundary delta
      rw [ea,ec,ed,ee]
    exact congrArg (fun y => (b y).val.val) e

omit [NeZero m] in
theorem sum_to_product {ι : Type} (S : Finset ι)
    (e : ℕ) (he : 0 < e) (u z : ι → ℤ) (y : ι → Cyc m)
    (hv : ∀ i, (m : ℤ) * z i = e * u i)
    (hy : ∀ i, (u i : ZMod m) = (y i).toAdd)
    (hd : (e : ℤ) ∣ ∑ i ∈ S, z i) : ∏ i ∈ S, y i = 1 := by
  obtain ⟨k,hk⟩ := hd
  have hm : (m : ℤ) ∣ ∑ i ∈ S, u i := by
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ (show (e : ℤ) ≠ 0 by exact_mod_cast he.ne')
    rw [Finset.mul_sum,Finset.sum_congr rfl (fun i _ => (hv i).symm),← Finset.mul_sum,hk]
    ring
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum] at hm
  simp_rw [hy] at hm
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod,toAdd_one]
  exact hm

set_option maxHeartbeats 1800000 in
theorem ray_of_sum (law : GlobalSum) : RayLaw := by
  classical
  intro p n _ F _ _ _ L _ _ a W U γ t ht m hm c _hL hW hγ hadd hcc hf hi hj
  let : NeZero m := ⟨(zero_lt_one.trans hm).ne'⟩
  obtain ⟨J,hJ,hn,hj⟩ := hj
  obtain ⟨r,hr⟩ := law p F L J W U γ t hW hγ ht hf
  refine ⟨r,fun x hx d hd => ?_⟩
  obtain ⟨b,hb,eb,jb⟩ := hx
  let S := hd.1.toFinset
  have hout (v : Place F) (hv : v ∉ S) : d v = 0 :=
    by_contra fun h => hv (hd.1.mem_toFinset.mpr h)
  let C := fun g h => (b (boundary a c g h)).val.val
  let z := fun v g h => d v (boundary a c g h)
  let e := Nat.card Gal(J/F)
  have div : (e : ℤ) ∣ ∑ v ∈ S, ∑ i ∈ Finset.range e, z v ((γ v).val^i) (γ v).val := by
    refine hr C (boundary_factor L J a c hadd hcc hj b hb eb) ?_ ?_ z S ?_ ?_ ?_
    · intro v hv s hs h hh
      have hw := geometric_in_weil (inertia_geometric p _ s hs)
      obtain ⟨ha,hc⟩ := hi v hv s hs
      obtain ⟨e,f⟩ := boundary_trivial a c hcc s.val h hw hh ha hc
      unfold C
      rw [e,f,b_zero L b hb]
      exact ⟨rfl,rfl⟩
    · intro v hv g h
      unfold C
      rw [← val_inc,map_sub,map_one,← jb v]
      exact (hd.2.2.2 v hv).2 _
    · intro v hv g h
      unfold z
      rw [hout v hv]
      rfl
    · intro v hv g h
      unfold z
      rw [(hd.2.2.2 v hv).1]
      rfl
    · intro v hv g h
      unfold C
      rw [← val_inc,← jb v]
      exact hd.2.2.1 v hv _
  have hw (v : Place F) := (frob_at (p := p) v _ (hW v)).2 _ (hγ v)
  have hsupport : Function.mulSupport (fun v => c (γ v).val (d v)) ⊆ (S : Set (Place F)) := by
    intro v hv
    by_contra h
    apply hv
    change c (γ v).val (d v) = 1
    have h0 := hadd _ (hw v) 0 0
    rw [zero_add] at h0
    rw [hout v h]
    exact mul_left_cancel (show c (γ v).val 0 * c (γ v).val 0 = c (γ v).val 0 * 1 by
      rw [← h0,mul_one])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupport]
  refine sum_to_product S e Nat.card_pos (fun v => d v (coordinates (c (γ v).val)))
    (fun v => ∑ i ∈ Finset.range e, z v ((γ v).val^i) (γ v).val) _ ?_
    (fun v => coordinates_eval _ (hadd _ (hw v)) _) div
  intro v
  have hμ (i : ℕ) (y : M n) : d v (a ((γ v).val^i) y) = d v y :=
    hd.2.1 v ((γ v)^i) y
  have htelescope := telescope_boundary a c hadd hcc _ (hw v) (d v) hμ e
  have hfix : 1⁻¹ * (γ v).val^e ∈ J.fixingSubgroup := by
    rw [inv_one,one_mul]
    exact power_fixes J _ (dvd_refl _)
  have hc := (hj 1 (geometric_in_weil (geom_one F p)) _ (weil_pow (hw v) e) hfix).2
  rw [← hc,add_sub_cancel_left] at htelescope
  exact htelescope

end
end LB4

set_option maxHeartbeats 1500000 in
theorem LB4.reduce_to_sumlaw (law : LB4.GlobalSum) : (by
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
  LB4.reduce_to_ray (LB4.ray_of_sum law)
