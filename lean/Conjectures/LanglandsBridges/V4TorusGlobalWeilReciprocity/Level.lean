import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.Dual.Basis
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Descent
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Algebra.Ring.GeomSum

namespace LB4
noncomputable section
variable {k : Type} [NormedField k]

theorem one_near [IsUltrametricDist k] {x y : k} (h : ‖x - y‖ < 1) (hy : ‖y‖ = 1) :
    ‖x‖ = 1 := by
  have he : ‖x - y‖ < ‖y‖ := by rw [hy];exact h
  rw [← sub_add_cancel x y,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm he.ne,
    max_eq_right he.le,hy]

theorem prime_to_power [IsUltrametricDist k] (x : k) (hx : ‖x - 1‖ < 1)
    (m : ℕ) (hm : ‖(m : k)‖ = 1) : ‖x ^ m - 1‖ = ‖x - 1‖ := by
  have hpow (i : ℕ) : ‖x ^ i - 1‖ < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show x ^ (i+1) - 1 = x*(x^i-1) + (x-1) by ring]
      apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      rw [norm_mul,one_near hx norm_one,one_mul]
      exact max_lt ih hx
  have hsum (i : ℕ) : ‖(∑ j ∈ Finset.range i, x^j) - (i : k)‖ < 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ,add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih (hpow i))
  rw [← geom_sum_mul,norm_mul,one_near (hsum m) hm,one_mul]

variable {F : Type} [Field F] {n : ℕ}

theorem val_unit {T : ValuationSubring (AlgebraicClosure F)} {x : K T}
    (hx : Valued.v (x-1) < 1) : Valued.v x = 1 := by
  have h : Valued.v (x-1) < Valued.v (1 : K T) := by rw [map_one];exact hx
  rw [← sub_add_cancel x 1,Valued.v.map_add_eq_of_lt_right h,map_one]

def ray {T : ValuationSubring (AlgebraicClosure F)} {t : K T}
    (ht : Uniform T t) (r : ℕ) : Neighborhood T where
  carrier := {x | Valued.v (x-1) < Valued.v t ^ r}
  isOpen := by
    have h := (Valued.isOpen_ball (K T) (Valued.v.restrict (t ^ r))).preimage
      (continuous_id.sub (continuous_const (y := (1 : K T))))
    change IsOpen {x : K T | Valued.v.restrict (x-1) < Valued.v.restrict (t ^ r)} at h
    simp only [Valuation.restrict_lt_iff] at h
    simpa only [map_pow] using h
  one := by
    change Valued.v ((1 : K T)-1) < _
    rw [sub_self,map_zero]
    exact pow_pos (lt_of_le_of_ne zero_le ((map_ne_zero (Valued.v (R := K T))).mpr ht.2.1).symm) _
  mul := by
    intro x y hx hy
    change Valued.v (x - 1) < Valued.v t ^ r at hx
    have hx' := val_unit (T := T) (hx.trans_le (pow_le_one₀ zero_le ht.small.le))
    change Valued.v (x*y - 1) < _
    rw [show x*y - 1 = x*(y-1) + (x-1) by ring]
    apply lt_of_le_of_lt (Valued.v.map_add _ _)
    rw [map_mul,hx',one_mul]
    exact max_lt hy hx
  inv := by
    intro x hx
    change Valued.v (x - 1) < Valued.v t ^ r at hx
    have hx' := val_unit (T := T) (hx.trans_le (pow_le_one₀ zero_le ht.small.le))
    have h0 : x ≠ 0 := fun e => by rw [e,map_zero] at hx';exact zero_ne_one hx'
    change Valued.v (x⁻¹ - 1) < _
    rw [show x⁻¹-1 = x⁻¹*(1-x) by rw [mul_sub,mul_one,inv_mul_cancel₀ h0],
      map_mul,map_inv₀,hx',inv_one,one_mul,Valued.v.map_sub_swap]
    exact hx

variable (L : IntermediateField F (AlgebraicClosure F)) (a : Action F n)
    (W : Prolong F) (U : Set (Place F)) (t : ∀ v, K (W v))
    (ht : ∀ v, Uniform (W v) (t v)) (α : Place F → Y n → kˣ)

abbrev AtLevel (r : ℕ) := Fits a W U t (fun v => ray (ht v) r)

variable (p : ℕ) [hp : Fact p.Prime]

theorem raise_level [CharP F p] (x : Adeles L a W) (d : Place F → Y n) (r j : ℕ)
    (hd : AtLevel a W U t ht (r+1) x.val d) :
    AtLevel a W U t ht (p^j) (x^(p^j)).val ((p^j) • d) := by
  let hpair : (x,Multiplicative.ofAdd d) ∈ pairs L a W U t (fun v => ray (ht v) (r+1)) ht := hd
  have h : AtLevel a W U t ht (r+1) (x^(p^j)).val ((p^j) • d) :=
    (pairs L a W U t (fun v => ray (ht v) (r+1)) ht).pow_mem hpair (p^j)
  refine ⟨h.1,h.2.1,h.2.2.1,fun v hv => ⟨(h.2.2.2 v hv).1,fun m => ?_⟩⟩
  have hsmall : Valued.v ((x.val v m).val - 1) < Valued.v (t v) ^ (r+1) :=
    (hd.2.2.2 v hv).2 m
  have he : Valued.v ((x.val v m).val - 1) < Valued.v (t v) := by
    rw [pow_succ] at hsmall
    exact hsmall.trans_le (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (ht v).small.le))
  let : CharP (K (W v)) p := charP_of_injective_ringHom (incl (W v)).injective p
  change Valued.v (((x.val ^ (p^j)) v m).val - 1) < Valued.v (t v) ^ (p ^ j)
  rw [Pi.pow_apply,Pi.pow_apply,Units.val_pow_eq_pow_val,
    show (x.val v m).val ^ (p^j) - 1 = ((x.val v m).val - 1) ^ (p^j) by
      rw [sub_pow_char_pow,one_pow],map_pow]
  exact pow_lt_pow_left₀ he zero_le (pow_ne_zero _ hp.out.ne_zero)

variable (hα : ∀ v μ ν, α v (μ + ν) = α v μ * α v ν)

include hα in
theorem support_product (d : Place F → Y n) (hd : (Function.support d).Finite) :
    (Function.mulSupport (fun v => α v (d v))).Finite := by
  apply hd.subset
  intro v h hv
  apply h
  change d v = 0 at hv
  change α v (d v) = 1
  rw [hv,zero_value α hα]

include hα in
theorem raise_product (d : Place F → Y n) (hd : (Function.support d).Finite) (r : ℕ) :
    (∏ᶠ v, α v (d v)) ^ r = ∏ᶠ v, α v ((r • d) v) := by
  rw [finprod_pow (support_product α hα d hd)]
  apply finprod_congr
  intro v
  simp only [Pi.smul_apply]
  induction r with
  | zero => rw [pow_zero,zero_smul,zero_value α hα]
  | succ r ih => rw [pow_succ,succ_nsmul,hα,ih]

def Approximate : Prop := ∀ ε : ℝ, 0 < ε → ∃ r : ℕ,
    ∀ x : Adeles L a W, Rational L a W x.val →
    ∀ d : Place F → Y n, AtLevel a W U t ht r x.val d →
      ‖(∏ᶠ v, α v (d v)).val - 1‖ < ε

variable (l : ℕ) [hl : Fact l.Prime] [halg : NormedAlgebra (Padic l) k]

/- The level in a congruence version of reciprocity may depend on the precision.
Raising a rational point to p-powers increases its level while preserving the
distance to one of a principal product already trivial in the residue field. -/
include hα halg in
theorem exact_of_approx [CharP F p] (hpl : p ≠ l)
    (h : Approximate L a W U t ht α) :
    ∃ r : ℕ, Principal L a W U t (fun v => ray (ht v) r) α := by
  let : IsUltrametricDist k := IsUltrametricDist.of_normedAlgebra (Padic l)
  obtain ⟨r,hr⟩ := h 1 one_pos
  refine ⟨r+1,fun x hx d hd => ?_⟩
  let z := (∏ᶠ v, α v (d v)).val
  have hz : ‖z - 1‖ < 1 := by
    apply hr x hx d
    refine ⟨hd.1,hd.2.1,hd.2.2.1,fun v hv => ⟨(hd.2.2.2 v hv).1,fun m => ?_⟩⟩
    have hlt : Valued.v ((x.val v m).val - 1) < Valued.v (t v) ^ (r+1) :=
      (hd.2.2.2 v hv).2 m
    rw [pow_succ] at hlt
    exact hlt.trans_le (mul_le_of_le_one_right zero_le (ht v).small.le)
  apply Units.ext
  change z = 1
  by_contra hn
  obtain ⟨j,hj⟩ := h ‖z - 1‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  have hfit := raise_level L a W U t ht p x d r j hd
  have hfit' : AtLevel a W U t ht j (x^(p^j)).val ((p^j) • d) := by
    refine ⟨hfit.1,hfit.2.1,hfit.2.2.1,fun v hv => ⟨(hfit.2.2.2 v hv).1,fun m => ?_⟩⟩
    have hlt : Valued.v (((x^(p^j)).val v m).val - 1) < Valued.v (t v) ^ (p^j) :=
      (hfit.2.2.2 v hv).2 m
    exact hlt.trans_le (pow_le_pow_of_le_one zero_le (ht v).small.le
      (Nat.lt_pow_self hp.out.one_lt).le)
  have hz' := hj _ ((Diagonal L a W).pow_mem hx (p^j)) _ hfit'
  have hpj : ‖((p ^ j : ℕ) : k)‖ = 1 := by
    rw [← map_natCast (algebraMap (Padic l) k),norm_algebraMap',Padic.norm_natCast_eq_one_iff]
    exact ((Nat.coprime_primes hl.out hp.out).mpr hpl.symm).pow_right _
  rw [← raise_product α hα d hd.1,Units.val_pow_eq_pow_val,prime_to_power z hz _ hpj] at hz'
  exact lt_irrefl _ hz'

end
end LB4

namespace LB4
noncomputable section
open Filter Topology

variable {k : Type} [NormedField k] [IsUltrametricDist k] {ε : ℝ}

/-- Principal units with a prescribed precision in the coefficient field. -/
def congruence (k : Type) [NormedField k] [IsUltrametricDist k] {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) : Subgroup kˣ where
  carrier := {z | ‖z.val - 1‖ < ε}
  one_mem' := by change ‖(1 : k) - 1‖ < ε; simpa using hε
  mul_mem' := by
    intro x y hx hy
    change ‖x.val - 1‖ < ε at hx
    change ‖x.val * y.val - 1‖ < ε
    rw [show x.val * y.val - 1 = x.val*(y.val-1) + (x.val-1) by ring]
    apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    rw [norm_mul,one_near (hx.trans_le hε') norm_one,one_mul]
    exact max_lt hy hx
  inv_mem' := by
    intro x hx
    change ‖x.val - 1‖ < ε at hx
    change ‖(x⁻¹).val - 1‖ < ε
    rw [Units.val_inv_eq_inv_val,show x.val⁻¹-1 = x.val⁻¹*(1-x.val) by
      rw [mul_sub,mul_one,inv_mul_cancel₀ x.ne_zero],norm_mul,norm_inv,
      one_near (hx.trans_le hε') norm_one,inv_one,one_mul,norm_sub_rev]
    exact hx

variable {F : Type} [Field F] {n p : ℕ}

def Geometric (p : ℕ) (F : Type) [Field F] : Set (Aut F) :=
  {g | ∀ x, IsConst p x → g x = x}

theorem geometric_in_weil : Geometric p F ⊆ Weil p F := by
  intro g hg
  exact ⟨0,Or.inl (fun x hx => by rw [pow_zero,pow_one];exact hg x hx)⟩

def dualCoord (n : ℕ) (i : Fin n) : Y n :=
  ((Pi.basisFun ℤ (Fin n)).dualBasis i).toAddMonoidHom

theorem dual_trivial {A : Type} [CommGroup A] (f : Y n → A)
    (ha : ∀ μ ν, f (μ + ν) = f μ * f ν)
    (he : ∀ i, f (dualCoord n i) = 1) (μ : Y n) : f μ = 1 := by
  have hz := ha 0 0
  rw [zero_add] at hz
  have hf : f 0 = 1 := mul_left_cancel (show f 0 * f 0 = f 0 * 1 by rw [← hz,mul_one])
  let b : Module.Dual ℤ (M n) →+ Additive A :=
    { toFun := fun phi => Additive.ofMul (f phi.toAddMonoidHom)
      map_zero' := congrArg Additive.ofMul hf
      map_add' := fun phi ν => congrArg Additive.ofMul (ha phi.toAddMonoidHom ν.toAddMonoidHom) }
  have hb : b.toIntLinearMap = 0 := by
    apply (Pi.basisFun ℤ (Fin n)).dualBasis.ext
    intro i
    exact congrArg Additive.ofMul (he i)
  exact congrArg Additive.toMul (DFunLike.congr_fun hb μ.toIntLinearMap)

/-- The geometric part of the cocycle is trivial modulo a given precision on
the subgroup fixing a single finite normal extension, simultaneously for all
cocharacters. -/
theorem geometric_kernel (c : Aut F → Y n → kˣ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hcont : ∀ μ, ContinuousOn (fun g => (c g μ).val) (Geometric p F))
    (h1 : ∀ μ, c 1 μ = 1)
    (hadd : ∀ g ∈ Weil p F, ∀ μ ν, c g (μ+ν) = c g μ * c g ν) :
    ∃ J : IntermediateField F (AlgebraicClosure F),
      FiniteDimensional F J ∧ Normal F J ∧ ∀ g ∈ Geometric p F,
        g ∈ J.fixingSubgroup → ∀ μ, c g μ ∈ congruence k hε hε' := by
  have ho : (1 : Aut F) ∈ Geometric p F := fun _ _ => rfl
  have hcoord (i : Fin n) : ∀ᶠ g in 𝓝[Geometric p F] (1 : Aut F),
      c g (dualCoord n i) ∈ congruence k hε hε' := by
    have hc := (hcont (dualCoord n i) 1 ho).tendsto
    rw [h1,Units.val_one] at hc
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ hε)] with g hg
    change ‖(c g (dualCoord n i)).val - 1‖ < ε
    rw [← dist_eq_norm_sub]
    exact Metric.mem_ball.mp hg
  have h := eventually_nhdsWithin_iff.mp (Filter.eventually_all.mpr hcoord)
  obtain ⟨J,hJ,hN,hsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F
    (AlgebraicClosure F) {g | g ∈ Geometric p F → ∀ i,
      c g (dualCoord n i) ∈ congruence k hε hε'}).mp h
  refine ⟨J,hJ,hN,fun g hg hJg μ => ?_⟩
  let q := QuotientGroup.mk' (congruence k hε hε')
  apply (QuotientGroup.eq_one_iff _).mp
  refine dual_trivial (fun ν => q (c g ν)) ?_ ?_ μ
  · intro ν ρ
    rw [hadd g (geometric_in_weil hg),map_mul]
  · exact fun i => (QuotientGroup.eq_one_iff _).mpr (hsub hJg hg i)

def DiscreteReciprocity : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (a : Action F n) (W : Prolong F) (U : Set (Place F))
    (γ : ∀ v, D (W v)) (t : ∀ v, K (W v)) (ht : ∀ v, Uniform (W v) (t v))
    (A : Type) [CommGroup A] (c : Aut F → Y n → A),
    (∀ g : Aut F, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, Above v (W v)) → (∀ v, Frob v (W v) (γ v)) →
    (∀ g ∈ Weil p F, ∀ μ ν, c g (μ + ν) = c g μ * c g ν) →
    (∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g*h) μ = c g μ * c h (μ.comp (a g).toLinearMap.toAddMonoidHom)) →
    Uᶜ.Finite → (∀ v ∈ U, ∀ s ∈ (W v).inertiaSubgroup F,
      a s.val = 1 ∧ ∀ μ, c s.val μ = 1) →
    (∃ J : IntermediateField F (AlgebraicClosure F), FiniteDimensional F J ∧ Normal F J ∧
      ∀ g ∈ Geometric p F, g ∈ J.fixingSubgroup → ∀ μ, c g μ = 1) →
    ∃ r : ℕ, ∀ x : Adeles L a W, Rational L a W x.val →
      ∀ d : Place F → Y n, AtLevel a W U t ht r x.val d →
        (∏ᶠ v, c (γ v).val (d v)) = 1

end
end LB4

set_option maxHeartbeats 1600000 in
theorem LB4.reduce_to_discrete (law : LB4.DiscreteReciprocity) : (by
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
          ∀ x : A, single v μ t x.val → (f x).val = ι (c γ.val μ).val) := by
  classical
  apply LB4.reduce_to_principal
  intro p l n _ _ F k _ _ _ _ _ _ _ _ι P E G M Y consts geom weil
    L _ _ a c _B W D U q frob K j base uniform hpl hL hW _hB _hcB hct hadd hcc hU
  let : IsUltrametricDist k := IsUltrametricDist.of_normedAlgebra (Padic l)
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  choose γ hγ hw using fun v => (LB4.frob_at (p := p) v (W v) (hW v)).1
  choose t ht using fun v => LB4.exists_uniform (v := v) (T := W v) (hW v)
  let α : P → Y → kˣ := fun v => c (γ v).val
  have hα (v : P) : ∀ μ ν, α v (μ+ν) = α v μ * α v ν := hadd _ (hw v)
  refine ⟨γ,hγ,t,ht,?_⟩
  suffices ∃ r : ℕ, LB4.Principal L a W U t (fun v => LB4.ray (ht v) r) α by
    obtain ⟨r,hr⟩ := this
    exact ⟨_,hr⟩
  apply LB4.exact_of_approx L a W U t ht α p hα l hpl
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hδ' : δ ≤ 1 := min_le_right _ _
  let S := LB4.congruence k hδ hδ'
  let π : kˣ →* kˣ ⧸ S := QuotientGroup.mk' S
  have hπ (z : kˣ) : π z = 1 ↔ z ∈ S := by
    change (z : kˣ ⧸ S) = 1 ↔ z ∈ S
    exact QuotientGroup.eq_one_iff _
  have ho : (1 : G) ∈ weil := LB4.geometric_in_weil (p := p) (F := F) (fun _ _ => rfl)
  have h1 (μ : Y) : c 1 μ = 1 := by
    have hh := hcc _ ho _ ho μ
    rw [one_mul,map_one] at hh
    change c 1 μ = c 1 μ * c 1 μ at hh
    exact mul_left_cancel (show c 1 μ * c 1 μ = c 1 μ * 1 by rw [← hh,mul_one])
  obtain ⟨J,hJ,hn,hker⟩ :=
    LB4.geometric_kernel (p := p) c hδ hδ' hct h1 hadd
  obtain ⟨r,hr⟩ := law p n F L a W U γ t ht (kˣ ⧸ S) (fun g μ => π (c g μ)) hL hW hγ
    (fun g hg μ ν => by rw [hadd g hg,map_mul])
    (fun g hg h hh μ => by rw [hcc g hg h hh,map_mul])
    hU (fun v hv s hs => ⟨(hv s hs).1,fun μ => by rw [(hv s hs).2 μ,map_one]⟩)
    ⟨J,hJ,hn,fun g hg hj μ => (hπ _).mpr (hker g hg hj μ)⟩
  refine ⟨r,fun x hx d hd => ?_⟩
  have he : π (∏ᶠ v, α v (d v)) = 1 := by
    exact (MonoidHom.map_finprod (N := kˣ ⧸ S) π (LB4.support_product α hα d hd.1)).trans (hr x hx d hd)
  have hlt : ‖(∏ᶠ v, α v (d v)).val - 1‖ < δ := (hπ _).mp he
  exact hlt.trans_le (min_le_left _ _)

namespace LB4
noncomputable section

variable {F : Type} [Field F] {n p : ℕ}
abbrev Chains (F : Type) [Field F] (n : ℕ) := FreeAbelianGroup (Aut F × Y n)

def symbol (g : Aut F) (μ : Y n) : Chains F n := FreeAbelianGroup.of (g,μ)

def twist (a : Action F n) (g : Aut F) (μ : Y n) : Y n :=
  μ.comp (a g).toLinearMap.toAddMonoidHom

/-- Relations on integral Weil chains after killing good inertia and the
geometric subgroup fixing the finite auxiliary field. -/
inductive Relation (p : ℕ) (a : Action F n) (W : Prolong F) (U : Set (Place F))
    (J : IntermediateField F (AlgebraicClosure F)) : Chains F n → Prop
  | linear (g : Aut F) (hg : g ∈ Weil p F) (μ ν : Y n) :
      Relation p a W U J (symbol g (μ+ν) - (symbol g μ + symbol g ν))
  | boundary (g h : Aut F) (hg : g ∈ Weil p F) (hh : h ∈ Weil p F) (μ : Y n) :
      Relation p a W U J (symbol (g*h) μ - (symbol g μ + symbol h (twist a g μ)))
  | inertia (v : Place F) (hv : v ∈ U) (s : D (W v))
      (hs : s ∈ (W v).inertiaSubgroup F) (μ : Y n) : Relation p a W U J (symbol s.val μ)
  | kernel (g : Aut F) (hg : g ∈ Geometric p F) (hg' : g ∈ J.fixingSubgroup)
      (μ : Y n) : Relation p a W U J (symbol g μ)

def Relations (p : ℕ) (a : Action F n) (W : Prolong F) (U : Set (Place F))
    (J : IntermediateField F (AlgebraicClosure F)) : AddSubgroup (Chains F n) :=
  AddSubgroup.closure {z | Relation p a W U J z}

variable {A : Type} [CommGroup A] {a : Action F n} {W : Prolong F} {U : Set (Place F)}
    {J : IntermediateField F (AlgebraicClosure F)}

def evaluate (c : Aut F → Y n → A) : Chains F n →+ Additive A :=
  FreeAbelianGroup.lift fun z => Additive.ofMul (c z.1 z.2)

theorem annihilates (c : Aut F → Y n → A)
    (hadd : ∀ g ∈ Weil p F, ∀ μ ν, c g (μ + ν) = c g μ * c g ν)
    (hcc : ∀ g ∈ Weil p F, ∀ h ∈ Weil p F, ∀ μ,
      c (g*h) μ = c g μ * c h (twist a g μ))
    (hi : ∀ v ∈ U, ∀ s ∈ (W v).inertiaSubgroup F, a s.val = 1 ∧ ∀ μ, c s.val μ = 1)
    (hk : ∀ g ∈ Geometric p F, g ∈ J.fixingSubgroup → ∀ μ, c g μ = 1) :
    Relations p a W U J ≤ (evaluate c).ker := by
  unfold Relations
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change Relation p a W U J x at hx
  change evaluate c x = 0
  have ev (g : Aut F) (μ : Y n) : evaluate c (symbol g μ) = Additive.ofMul (c g μ) :=
    FreeAbelianGroup.lift_apply_of _ _
  cases hx with
  | linear g hg μ ν =>
    rw [map_sub,map_add,ev,ev,ev,sub_eq_zero]
    exact congrArg Additive.ofMul (hadd g hg μ ν)
  | boundary g h hg hh μ =>
    rw [map_sub,map_add,ev,ev,ev,sub_eq_zero]
    exact congrArg Additive.ofMul (hcc g hg h hh μ)
  | inertia v hv s hs μ => rw [ev,(hi v hv s hs).2 μ] <;> rfl
  | kernel g hg hg' μ => rw [ev,hk g hg hg' μ] <;> rfl

-- This remaining assertion contains no coefficient field, cocycle, adeles
-- or character. Its input is an equivariant rational point with its valuations.
def PrincipalCycles : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (a : Action F n) (W : Prolong F) (U : Set (Place F))
    (γ : ∀ v, D (W v)) (t : ∀ v, K (W v))
    (J : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F J] [Normal F J],
    (∀ g : Aut F, (∀ y : L, g y.val = y.val) → a g = 1) →
    (∀ v, Above v (W v)) → (∀ v, Frob v (W v) (γ v)) →
    (∀ v, Uniform (W v) (t v)) → Uᶜ.Finite →
    (∀ v ∈ U, ∀ s ∈ (W v).inertiaSubgroup F, a s.val = 1) →
    ∃ r : ℕ, ∀ b : M n → Lˣ, (∀ m m', b (m + m') = b m * b m') →
      (∀ (g : Aut F) m, g (b m).val.val = (b (a g m)).val.val) →
      ∀ d : Place F → Y n, ∀ S : Finset (Place F), (∀ v ∉ S, d v = 0) →
      (∀ v, Invariant a (W v) (d v)) →
      (∀ v ∈ U, ∀ m, (W v).valuation (b m).val.val = Valued.v (t v) ^ (d v m)) →
      (∀ v ∉ U, d v = 0 ∧ ∀ m, (W v).valuation ((b m).val.val-1) < Valued.v (t v) ^ r) →
      (∑ v ∈ S, symbol (γ v).val (d v)) ∈ Relations p a W U J

set_option maxHeartbeats 1200000 in
theorem discrete_of_cycles (law : PrincipalCycles) : DiscreteReciprocity := by
  classical
  intro p n _ F _ _ _ L _ _ a W U γ t ht A _ c hL hW hγ hadd hcc hf hi hk
  obtain ⟨J,hJ,hn,hk⟩ := hk
  obtain ⟨r,hr⟩ := law p n F L a W U γ t J hL hW hγ ht hf
    (fun v hv s hs => (hi v hv s hs).1)
  refine ⟨r,fun x hx d hd => ?_⟩
  obtain ⟨b,hb,eb,jb⟩ := hx
  let S := hd.1.toFinset
  have hout (v : Place F) (hv : v ∉ S) : d v = 0 :=
    by_contra fun h => hv (hd.1.mem_toFinset.mpr h)
  have hu (v : Place F) (hv : v ∈ U) (m : M n) :
      (W v).valuation (b m).val.val = Valued.v (t v) ^ (d v m) := by
    rw [← val_inc,← jb v m]
    exact hd.2.2.1 v hv m
  have hbad (v : Place F) (hv : v ∉ U) : d v = 0 ∧
      ∀ m, (W v).valuation ((b m).val.val-1) < Valued.v (t v) ^ r := by
    refine ⟨(hd.2.2.2 v hv).1,fun m => ?_⟩
    rw [← val_inc,map_sub,map_one,← jb v m]
    exact (hd.2.2.2 v hv).2 m
  have hz : evaluate c (∑ v ∈ S, symbol (γ v).val (d v)) = 0 :=
    annihilates c hadd hcc hi hk (hr b hb eb d S hout hd.2.1 hu hbad)
  simp only [map_sum,symbol,evaluate,FreeAbelianGroup.lift_apply_of] at hz
  have hsupport : Function.mulSupport (fun v => c (γ v).val (d v)) ⊆ (S : Set (Place F)) := by
    intro v hv
    by_contra h
    apply hv
    change c (γ v).val (d v) = 1
    have hw := (frob_at (p := p) v (W v) (hW v)).2 _ (hγ v)
    have h0 := hadd _ hw 0 0
    rw [zero_add] at h0
    rw [hout v h]
    exact mul_left_cancel (show c (γ v).val 0 * c (γ v).val 0 = c (γ v).val 0 * 1 by
      rw [← h0,mul_one])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupport]
  exact congrArg Additive.toMul hz

end
end LB4

namespace LB4

/-- Cocycle changes by a coboundary do not change any prescribed value.
In particular, a coboundary satisfies the principal-product identity at full
level for any torus, split or nonsplit. -/
theorem principal_coboundary {F k : Type} [Field F] [Field k] {n : ℕ}
    (L : IntermediateField F (AlgebraicClosure F)) (a : Action F n)
    (W : Prolong F) (U : Set (Place F)) (t : ∀ v, K (W v)) (N : ∀ v, Neighborhood (W v))
    (γ : ∀ v, D (W v)) (z : Y n → kˣ) :
    Principal L a W U t N (fun v μ => z μ / z (twist a (γ v).val μ)) := by
  intro x _ d hd
  apply finprod_eq_one_of_forall_eq_one
  intro v
  have he : twist a (γ v).val (d v) = d v := AddMonoidHom.ext (hd.2.1 v (γ v))
  exact div_eq_one.mpr (congrArg z he.symm)

end LB4


set_option maxHeartbeats 1500000 in
theorem LB4.reduce_to_cycles (law : LB4.PrincipalCycles) : (by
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
  LB4.reduce_to_discrete (LB4.discrete_of_cycles law)
