import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M04CI

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

-- ==== SOURCE: OAI.NumberTheory.ShaAV.PV.Regular ====
section
/-! # Topology and regular functions -/

section
noncomputable section


namespace SAV.PV

open Filter TopologicalSpace



variable (X : PV) {d e : ℕ} {f g : X → ℂ} {x : X}


theorem basis_nhds {s : Set X} (h : s ∈ Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X x) :
    ∃ d f, 0 < d ∧ f ∈ X.forms d ∧ f x ≠ 0 ∧ Function.support f ⊆ s := by
  obtain ⟨d,f,hf,hx,hsub⟩ := (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.mem_nhds X).mp h
  refine ⟨_, _, Nat.succ_pos d, X.mul_mem hf (X.var_mem (X.lead x)), ?_, ?_⟩
  · simpa [Conjectures.Bsd.ShaAvCoarseV1.SAV.PV.var, SAV.PV.coord_lead] using hx
  · intro y hy
    exact hsub ((mul_ne_zero_iff.mp hy).1)

theorem isOpen_support (hf : f ∈ X.forms d) : @IsOpen X X.top (Function.support f) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨d, f, hf, rfl⟩

theorem isClosed_zero (hf : f ∈ X.forms d) : @IsClosed X X.top {x | f x = 0} := by letI := X.top; exact ⟨X.isOpen_support hf⟩

theorem eventually_ne_zero (hf : f ∈ X.forms d) (hx : f x ≠ 0) :
    ∀ᶠ y in Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X x, f y ≠ 0 :=
  by letI := X.top; exact (X.isOpen_support hf).mem_nhds hx

theorem isClosed_iff {s : Set X} :
    @IsClosed X X.top s ↔ ∀ x, (∀ d f, f ∈ X.forms d → (∀ y ∈ s, f y = 0) → f x = 0) → x ∈ s := by
  letI := X.top
  constructor
  · intro hs x hx
    by_contra hn
    obtain ⟨d,f,hf,hfx,hsub⟩ := (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.mem_nhds X).mp (hs.isOpen_compl.mem_nhds hn)
    refine hfx (hx d f hf (fun y hy => not_not.mp fun h => ?_))
    exact hsub h hy

  · intro hs
    refine ⟨isOpen_iff_mem_nhds.mpr fun x hn => ?_⟩
    by_contra h
    refine hn (hs x fun d f hf hvan => not_not.mp fun hx => ?_)
    exact h ((Conjectures.Bsd.ShaAvApproxBaseV1.PVH.mem_nhds X).mpr ⟨d,f,hf,hx,fun y hy hys => hy (hvan y hys)⟩)

namespace RegAt

variable {X}

theorem const (c : ℂ) : X.RegAt x (fun _ => c) :=
  ⟨0,1,X.one_mem,one_ne_zero,by rw [one_mul]; exact X.const_mem _⟩

theorem zero : X.RegAt x 0 := const 0

theorem one : X.RegAt x 1 := const 1

theorem add (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f + g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,X.mul_mem ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_add, mul_right_comm a b f, mul_assoc a b g]
  exact Submodule.add_mem _ (X.mul_mem haf hb) (X.mul_mem ha hbg)

theorem neg (h : X.RegAt x f) : X.RegAt x (-f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact ⟨d,a,ha,hax,by rw [mul_neg]; exact Submodule.neg_mem _ haf⟩

theorem sub (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f - g) := by
  rw [sub_eq_add_neg]
  exact RegAt.add h (RegAt.neg k)


theorem mul (h : X.RegAt x f) (k : X.RegAt x g) : X.RegAt x (f * g) := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  obtain ⟨e,b,hb,hbx,hbg⟩ := k
  refine ⟨_,_,X.mul_mem ha hb,mul_ne_zero hax hbx, ?_⟩
  rw [mul_mul_mul_comm]
  exact X.mul_mem haf hbg

theorem pow (h : X.RegAt x f) (n : ℕ) : X.RegAt x (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact RegAt.mul ih h

theorem eventually (h : X.RegAt x f) : ∀ᶠ y in Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X x, X.RegAt y f := by
  obtain ⟨d,a,ha,hax,haf⟩ := h
  exact (X.eventually_ne_zero ha hax).mono fun y hy => ⟨d,a,ha,hy,haf⟩

theorem eventually_ne (h : X.RegAt x f) (hx : f x ≠ 0) :
    ∀ᶠ y in Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X x, f y ≠ 0 := by
  obtain ⟨_d,a,_ha,hax,haf⟩ := h
  exact (X.eventually_ne_zero haf (mul_ne_zero hax hx)).mono fun y hy =>
    (mul_ne_zero_iff.mp hy).2

end RegAt

theorem regAt_of_fraction {a b : X → ℂ} (ha : a ∈ X.forms d) (hb : b ∈ X.forms d)
    (hx : b x ≠ 0) (h : ∀ᶠ y in Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X x, b y * f y = a y) : X.RegAt x f := by

  obtain ⟨e,c,hc,hcx,hsub⟩ := (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.mem_nhds X).mp h
  refine ⟨_,_,X.mul_mem hc hb, mul_ne_zero hcx hx, ?_⟩
  have eq : c * b * f = c * a := funext fun y => by
    simp only [Pi.mul_apply, mul_assoc]
    by_cases hy : c y = 0
    · rw [hy, zero_mul, zero_mul]
    exact congrArg _ (hsub hy)
  rw [eq]
  exact X.mul_mem hc ha

theorem regAt_div (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g x ≠ 0) :
    X.RegAt x (f / g) :=
  X.regAt_of_fraction hf hg hx ((X.eventually_ne_zero hg hx).mono fun _ hy =>
    mul_div_cancel₀ _ hy)

theorem regAt_aff {i : X.ι} (hx : X.coord x i ≠ 0) (j : X.ι) :
    X.RegAt x (fun y => X.aff y i j) :=
  X.regAt_div (X.var_mem j) (X.var_mem i) hx

namespace RegAt

variable {X}

theorem congr (h : X.RegAt x f) (k : f =ᶠ[Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X x] g) : X.RegAt x g := by
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  exact X.regAt_of_fraction haf ha hax (k.mono fun y hy => by rw [← hy]; rfl)


theorem inv (h : X.RegAt x f) (hx : f x ≠ 0) : X.RegAt x f⁻¹ := by
  have hev := RegAt.eventually_ne h hx
  obtain ⟨_d,a,ha,hax,haf⟩ := h
  refine X.regAt_of_fraction ha haf (mul_ne_zero hax hx) (hev.mono fun y hy => ?_)
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel₀ hy, mul_one]

theorem div (h : X.RegAt x f) (k : X.RegAt x g) (hx : g x ≠ 0) : X.RegAt x (f / g) := by
  rw [div_eq_mul_inv]
  exact RegAt.mul h (RegAt.inv k hx)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → ℂ}
    (h : ∀ i ∈ s, X.RegAt x (f i)) : X.RegAt x (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end RegAt

end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.Affine ====
section
/-!
# Tangent vectors and chart normalization
-/

section
noncomputable section


namespace SAV.PV
variable (X : PV)

lemma aff_eq_smul_coord (x : X) (i : X.ι) :
    X.aff x i = (X.coord x i)⁻¹ • X.coord x := by
  funext j
  simp [aff, div_eq_inv_mul]

lemma eval_aff_eq_zero {d : ℕ} {f : MvPolynomial X.ι ℂ}
    (hf : f.IsHomogeneous d) (hv : ∀ y, f.eval (X.coord y) = 0) (x : X) (i : X.ι) :
    f.eval (X.aff x i) = 0 := by
  rw [X.aff_eq_smul_coord, hf.eval_smul, hv, mul_zero]

lemma mem_tangent_aff {x : X} {i : X.ι} (hx : X.coord x i ≠ 0) {v : X.ι → ℂ} :
    v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X x i ↔
      v i = 0 ∧ ∀ (d : ℕ) (f : MvPolynomial X.ι ℂ),
        f.IsHomogeneous d → (∀ y, f.eval (X.coord y) = 0) → dPol f (X.aff x i) v = 0 := by
  change (_ ∧ _) ↔ _; rw [X.aff_eq_smul_coord]
  refine and_congr Iff.rfl (forall_congr' fun d => forall_congr' fun f =>
    forall_congr' fun hf => forall_congr' fun _ => ?_)
  rw [dPol_smul_point _ _ hf,
    mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hx))]

end SAV.PV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.PDeriv ====
section
/-!
# Euler derivations and part_ derivatives of multivariate power series

We define the Euler derivation for any additive weighting of monomials. For the
weight which takes the exponent at variable `i`, dividing the result by that variable
gives the part_ derivative.
-/

section
noncomputable section


namespace MVPSExt
open MvPowerSeries

variable {σ R : Type*} [CommSemiring R]

section Euler

variable (w : (σ →₀ ℕ) →+ ℕ)

def eulerLinear : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  LinearMap.pi (φ := fun _ => R) fun d => (w d : R) • coeff d

lemma coeff_eulerLinear (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerLinear w f) = w d * coeff d f := rfl

/-- The Euler derivation for monomial weight `w`. -/
def euler : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toLinearMap := eulerLinear w
  map_one_eq_zero' := by
    classical
    ext d
    rw [coeff_eulerLinear, coeff_one]
    split
    · subst d; simp
    · simp
  leibniz' f g := by
    classical
    rw [smul_eq_mul, smul_eq_mul, mul_comm g]
    ext d
    rw [coeff_eulerLinear, coeff_mul, map_add, coeff_mul, coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : w d = w p.1 + w p.2 := by rw [← map_add]; congr 1; exact (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
    rw [hpd, Nat.cast_add, coeff_eulerLinear,
      coeff_eulerLinear, add_mul]
    ac_rfl

lemma coeff_euler (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (euler w f) = w d * coeff d f := rfl

lemma euler_X (i : σ) :
    euler w (X i : MvPowerSeries σ R) = (w (Finsupp.single i 1) : R) • X i := by
  classical
  ext d
  rw [coeff_euler, coeff_smul, coeff_X]
  split
  · subst d; rfl
  · simp

end Euler

def eulerPDerivLinear (i : σ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  LinearMap.pi (φ := fun _ => R) fun d => ((d i : R) + 1) • coeff (d + Finsupp.single i 1)

lemma coeff_eulerPDerivLinear (i : σ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerPDerivLinear i f) = ((d i : R) + 1) * coeff (d + Finsupp.single i 1) f := rfl

lemma X_mul_injective (i : σ) :
    Function.Injective (HMul.hMul (X i : MvPowerSeries σ R) : MvPowerSeries σ R → MvPowerSeries σ R) := by
  intro f g h
  ext d
  replace h := congrArg (coeff (d + Finsupp.single i 1)) h
  simpa [X, coeff_monomial_mul] using h

lemma X_mul_eulerPDerivLinear (i : σ) (f : MvPowerSeries σ R) :
    X i * eulerPDerivLinear i f = euler (Finsupp.applyAddHom i) f := by
  ext d
  rw [X, coeff_monomial_mul, coeff_euler]
  by_cases h : Finsupp.single i 1 ≤ d
  · obtain ⟨e, rfl⟩ := exists_add_of_le h
    rw [add_comm (Finsupp.single i 1)]
    simp [coeff_eulerPDerivLinear]
  · rw [if_neg h]
    rw [Finsupp.single_le_iff] at h
    have hd : d i = 0 := Nat.eq_zero_of_not_pos h
    simp [hd]

/-- Partial differentiation in one variable. -/
def eulerPDeriv (i : σ) : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toLinearMap := eulerPDerivLinear i
  map_one_eq_zero' := by
    apply X_mul_injective i
    rw [X_mul_eulerPDerivLinear, Derivation.map_one_eq_zero, mul_zero]
  leibniz' f g := by
    apply X_mul_injective i
    rw [smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm (X i) f, mul_left_comm (X i) g,
      X_mul_eulerPDerivLinear, X_mul_eulerPDerivLinear, X_mul_eulerPDerivLinear, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]

lemma coeff_eulerPDeriv (i : σ) (d : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    coeff d (eulerPDeriv i f) = ((d i : R) + 1) * coeff (d + Finsupp.single i 1) f := rfl

lemma X_mul_eulerPDeriv (i : σ) (f : MvPowerSeries σ R) :
    X i * eulerPDeriv i f = euler (Finsupp.applyAddHom i) f :=
  X_mul_eulerPDerivLinear i f

lemma constantCoeff_eulerPDeriv (i : σ) (f : MvPowerSeries σ R) :
    constantCoeff (eulerPDeriv i f) = coeff (Finsupp.single i 1) f := by
  simpa using coeff_eulerPDeriv i 0 f

lemma eulerPDeriv_C (i : σ) (r : R) : eulerPDeriv i (C r) = 0 :=
  (eulerPDeriv i).map_algebraMap r

lemma eulerPDeriv_X [DecidableEq σ] (i j : σ) :
    eulerPDeriv i (X j : MvPowerSeries σ R) = if i = j then 1 else 0 := by
  apply X_mul_injective i
  rw [X_mul_eulerPDeriv, euler_X]
  split
  · subst j; simp
  · rename_i h; simp [Ne.symm h]

end MVPSExt
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.ParamsLinear ====
section
/-!
# Parameter linear algebra
-/

section
noncomputable section


namespace SAV.AV

instance params_nonempty (X : AV) : Nonempty (Conjectures.Bsd.ShaAvApproxBaseV1.Params X) := by
  let e : (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV 0 X.den) ≃ₗ[ℂ] (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → ℂ) := (Module.finBasis ℂ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV 0 (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X))).equivFun
  obtain ⟨g, hg⟩ := e.toLinearMap.exists_extend
  let f := g - (LinearMap.proj X.den).smulRight (g (X.coord 0))
  have hf (v : X.ι → ℂ) : f v = g v - v X.den • g (X.coord 0) := rfl
  refine ⟨⟨LinearMap.toMatrix' f, ?_, ?_⟩⟩
  · intro a
    change (LinearMap.toMatrix' f).mulVec (X.coord 0) a = 0
    rw [LinearMap.toMatrix'_mulVec, hf, (show X.coord 0 (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X) = 1 from (X.normalized 0).choose_spec.1), one_smul, sub_self]
    rfl
  · intro v hv h
    have h' : (LinearMap.toMatrix' f).mulVec v = 0 := funext h
    rw [LinearMap.toMatrix'_mulVec, hf, hv.1, zero_smul, sub_zero] at h'
    have he : (⟨v, hv⟩ : Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV 0 X.den) = 0 := by
      apply e.injective
      rw [map_zero]
      change e.toLinearMap _ = 0
      rw [← hg]
      exact h'
    exact congrArg Subtype.val he

namespace Params

variable {X : AV} (p : Conjectures.Bsd.ShaAvApproxBaseV1.Params X)

/-- The linear map defined by the parameter matrix. -/
def lin : (X.ι → ℂ) →ₗ[ℂ] (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → ℂ) :=
  Matrix.toLin' p.mat

lemma lin_apply (v : X.ι → ℂ) (a : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) :
    (Params.lin p) v a = ∑ j, p.mat a j * v j := rfl

lemma reg_iff_injective {x : X} (hx : X.coord x X.den ≠ 0) :
    p.Reg x ↔ Function.Injective ((Params.lin p).comp (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV x X.den).subtype) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h v hv
    exact Subtype.ext (h.2 _ v.property (congrFun hv))
  · intro h
    exact ⟨hx, fun v hv he => congrArg Subtype.val (h ⟨v,hv⟩ (funext he))⟩

lemma reg_iff_surjective {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV x X.den) = (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) :
    p.Reg x ↔ Function.Surjective ((Params.lin p).comp (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV x X.den).subtype) := by
  rw [Params.reg_iff_injective p hx,
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])]

lemma reg_iff_exists {x : X} (hx : X.coord x X.den ≠ 0)
    (hdim : Module.finrank ℂ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV x X.den) = (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) :
    p.Reg x ↔ ∀ z, ∃ v ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV x X.den, (Params.lin p) v = z := by
  rw [Params.reg_iff_surjective p hx hdim]
  simp only [Function.Surjective, Subtype.exists, LinearMap.comp_apply, Submodule.coe_subtype, exists_prop]

end Params
end SAV.AV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Taylor.Index ====
section
/-!
# Taylor packet indices

The Taylor packet index type records monomials within a weighted cutoff.
It is a direct analogue of a subtype; the dedicated structure allows an
unambiguous `Fintype` instance.
-/

section
noncomputable section
namespace SAV.Taylor

variable {σ : Type*} (w : σ → ℕ) (n : ℕ)

/-- Monomial indices of weight ≤ n. -/

structure idx where
  val : σ →₀ ℕ
  property : val.weight w ≤ n

namespace idx

/-- Identify with the corresponding subtype. -/

def equivSubtype : idx w n ≃ {d : σ →₀ ℕ // d.weight w ≤ n} where
  toFun a := ⟨a.val, a.property⟩
  invFun d := ⟨d.val, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {w n}

instance : CoeOut (idx w n) (σ →₀ ℕ) := ⟨val⟩

theorem val_injective : Function.Injective (val : idx w n → _) :=
  fun a b h ↦ by cases a; cases b; congr


theorem val_inj {a b : idx w n} : a.val = b.val ↔ a = b :=
  val_injective.eq_iff


theorem weight_le (a : idx w n) : a.val.weight w ≤ n :=
  a.property

instance [DecidableEq σ] : DecidableEq (idx w n) :=
  fun _ _ ↦ decidable_of_iff _ val_inj

instance : Zero (idx w n) := ⟨⟨0, by simp⟩⟩


theorem val_zero : (0 : idx w n).val = 0 := rfl


theorem val_eq_zero (a : idx w n) : a.val = 0 ↔ a = 0 := val_inj (a := a) (b := 0)

instance : Inhabited (idx w n) := ⟨0⟩

theorem finite [Finite σ] (hw : ∀ i, 0 < w i) : Finite (idx w n) := by
  haveI : Finite {d : σ →₀ ℕ // d.weight w ≤ n} :=
    Finsupp.finite_of_nat_weight_le w (fun i ↦ (hw i).ne') n
  exact Finite.of_equiv _ (equivSubtype w n).symm

instance [Finite σ] [h : Fact (∀ i, 0 < w i)] : Fintype (idx w n) :=
  @Fintype.ofFinite _ (finite h.out)

end idx

section

variable {w}

theorem degree_le_weight (hw : ∀ i, 0 < w i) (d : σ →₀ ℕ) :
    d.degree ≤ d.weight w := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hw i)

end

/-- Standard weights: 1 in the curve direction `z`, `e` in other directions. -/
def weights (z : σ) (e : ℕ) : σ → ℕ :=
  by classical exact fun i ↦ if i = z then 1 else e

section

variable (z : σ) (e : ℕ)


theorem weights_self : weights z e z = 1 := by
  simp [weights]

variable {z} in
theorem weights_of_ne {i : σ} (hi : i ≠ z) : weights z e i = e := by
  simp [weights, hi]

theorem weights_apply [DecidableEq σ] (i : σ) :
    weights z e i = if i = z then 1 else e := by
  split
  · subst i; exact weights_self z e
  · exact weights_of_ne _ ‹_›

theorem weights_pos {e : ℕ} (he : 0 < e) (i : σ) : 0 < weights z e i := by
  classical
  rw [weights_apply]
  split
  · exact Nat.zero_lt_one
  · exact he

instance [NeZero e] : Fact (∀ i, 0 < weights z e i) :=
  ⟨weights_pos z (NeZero.pos e)⟩

end

instance : Fact (∀ i, 0 < (1 : σ → ℕ) i) :=
  ⟨fun _ ↦ Nat.zero_lt_one⟩

end SAV.Taylor
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Regularity ====
section
/-!
# Uniform interpolation

Applying the separator construction to common zeros of a transverse system.
-/

section

namespace SAV.CI

open MvPolynomial

variable (X : PV)

private lemma separators (G : Generators X) {ι : Type*} {d D : ℕ} {f : ι → X → ℂ}
    (hG : G.bound ≤ D) (hd : d ≤ D)
    (hf : ∀ i, f i ∈ X.forms d) (ht : Conjectures.Bsd.ShaAvApproxBaseV1.Transverse X d f) :
    Nonempty (Separators X d f (Fintype.card X.ι * D)) := by
  choose P hP he using fun i => X.mem_forms.mp (hf i)
  let J := Ideal.span (Set.range (Sum.elim G.poly P))
  have tangent (x : zeros f) (v : X.ι → ℂ) (vs : v (X.lead x) = 0)
      (hv : ∀ {n} {p : MvPolynomial X.ι ℂ}, n ≤ D + 1 → p.IsHomogeneous n →
        p ∈ J → eval (X.coord x) p = 0 → dPol p (X.coord x) v = 0) :
      v = 0 := by
    have hgen : ∀ p ∈ Set.range G.poly, ∃ n, p.IsHomogeneous n := by
      rintro _ ⟨i,rfl⟩
      exact ⟨_, G.homogeneous i⟩
    refine ht x x.property P hP he v ((X.mem_tangent_of_generators G.span hgen).mpr
      ⟨vs, ?_⟩) ?_
    · rintro _ ⟨i,rfl⟩
      refine hv ((G.le_bound i).trans (hG.trans (Nat.le_succ _))) (G.homogeneous i)
        (Ideal.subset_span ⟨.inl i,rfl⟩) ?_
      rw [← X.ev_apply, G.ev, Pi.zero_apply]
    · intro i
      refine hv (hd.trans (Nat.le_succ _)) (hP i) (Ideal.subset_span ⟨.inr i,rfl⟩) ?_
      rw [← X.ev_apply, he]
      exact x.property i
  choose b hb hval hmul using fun x : zeros f => separator (X.coord_lead x) (tangent x)
  refine ⟨⟨fun x => X.ev (b x), fun x => X.ev_mem (hb x), fun x => ?_, ?_⟩⟩
  · rw [X.ev_apply, hval]
  · intro x n g hg hv
    obtain ⟨p,hp,rfl⟩ := X.mem_forms.mp hg
    rw [← map_mul]
    exact G.ev_mul_span hP he (hp.mul (hb x)) (hmul x hp ((X.ev_apply p x).symm.trans hv))

/-- Uniform interpolation bound. -/
lemma exists_bound : ∃ r ≥ 2, Conjectures.Bsd.ShaAvApproxBaseV1.CI.Bound X r := by
  obtain ⟨G⟩ : Nonempty (Generators X) := inferInstance
  obtain ⟨c,hc,hfree⟩ := SAV.PV.exists_baseFree_mixed X
  let a := Fintype.card X.ι * (G.bound + 1)
  refine ⟨c * (a + 1) + 2, Nat.le_add_left _ _, ?_⟩
  intro d ι f m hd hf ht hm
  have hG : G.bound ≤ (G.bound + 1) * d :=
    le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨s⟩ := separators X G hG (Nat.le_mul_of_pos_left d (Nat.succ_pos _)) hf ht
  have he : Fintype.card X.ι * ((G.bound + 1) * d) ≤ (a + 1) * d := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hm' : c * ((a + 1) * d) ≤ m := by
    rw [← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right d (Nat.le_add_right _ _)) hm
  refine s.interp (he.trans ((Nat.le_mul_of_pos_left _ hc).trans hm'))
    (hfree (Nat.mul_pos (Nat.succ_pos _) hd) ?_ hm' ?_ s.free)
  · rintro (i | i)
    · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · exact he
  · rintro (i | i)
    · exact hf i
    · exact s.mem i

end SAV.CI
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Inf.Eval ====
section
/-!
# Evaluation on infinitesimal points: local API

Evaluation depends only on the germ and is compatible with regular arithmetic operations.
One can compute evaluation in any affine chart meeting the infinitesimal point, reducing to
plain polynomial evaluation in affine coordinates. Conversely one can construct the point
by giving its affine coordinates in that chart.

-/

section
noncomputable section

namespace SAV.PV

open MvPolynomial hiding X eval
open Conjectures.Bsd.ShaAvApproxBaseV1.Inf
open Filter

namespace Inf

lemma Conjectures.Bsd.ShaAvApproxBaseV1.PVH.aeval_hom_smul {ι R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d) (c : S) (u : ι → S) :
    aeval (c • u) P = c ^ d * aeval u P := by
  have e := (h.map (algebraMap R S)).eval_smul c u
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map] at e
  exact e

variable {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
  (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R) {f g : X → ℂ}

lemma eval_neg (hf : X.RegAt p.base f) : p.eval (-f) = -p.eval f :=
  eq_neg_of_add_eq_zero_left (by rw [← SAV.PV.Inf.eval_add p (SAV.PV.RegAt.neg hf) hf, neg_add_cancel, eval_zero])

lemma eval_sub (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) :
    p.eval (f - g) = p.eval f - p.eval g := by
  rw [sub_eq_add_neg, SAV.PV.Inf.eval_add p hf (SAV.PV.RegAt.neg hg), SAV.PV.Inf.eval_neg p hg, sub_eq_add_neg]

lemma eval_eq_zero (he : ∀ᶠ x in Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X p.base, f x = 0) : p.eval f = 0 := by
  obtain ⟨d,g,hg,hx,hy⟩ := (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.mem_nhds X).mp he
  obtain ⟨Q,hq,rfl⟩ := X.mem_forms.mp hg
  rw [SAV.PV.Inf.eval_eq p (isHomogeneous_zero ..) hq hx, map_zero, zero_mul]
  rw [map_zero]
  funext x
  by_cases h : X.ev Q x = 0
  · simp [h]
  · have hy' : f x = 0 := hy h
    simp [hy']

lemma eval_congr (he : f =ᶠ[Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X p.base] g) : p.eval f = p.eval g := by
  by_cases hf : X.RegAt p.base f
  · rw [← sub_eq_zero, ← SAV.PV.Inf.eval_sub p hf (SAV.PV.RegAt.congr hf he)]
    exact SAV.PV.Inf.eval_eq_zero p (he.mono fun x hx => sub_eq_zero.mpr hx)
  · have hg : ¬X.RegAt p.base g := fun hg => hf (SAV.PV.RegAt.congr hg he.symm)
    letI := X.top
    rw [SAV.PV.Inf.eval_of_not_regAt p hf, SAV.PV.Inf.eval_of_not_regAt p hg, he.eq_of_nhds]

lemma eval_inv (hf : X.RegAt p.base f) (hx : f p.base ≠ 0) :
    p.eval (f⁻¹) = Ring.inverse (p.eval f) := by
  apply ((SAV.PV.Inf.unit_eval p).mpr hx).mul_left_cancel
  rw [Ring.mul_inverse_cancel _ ((SAV.PV.Inf.unit_eval p).mpr hx),
    ← SAV.PV.Inf.eval_mul p hf ((SAV.PV.RegAt.inv hf) hx), ← SAV.PV.Inf.eval_one p]
  exact SAV.PV.Inf.eval_congr p ((SAV.PV.RegAt.eventually_ne hf hx).mono fun x h => mul_inv_cancel₀ h)

lemma eval_div (hf : X.RegAt p.base f) (hg : X.RegAt p.base g) (hx : g p.base ≠ 0) :
    p.eval (f / g) = p.eval f * Ring.inverse (p.eval g) := by
  rw [div_eq_mul_inv, SAV.PV.Inf.eval_mul p hf ((SAV.PV.RegAt.inv hg) hx), SAV.PV.Inf.eval_inv p hg hx]

lemma eval_pow (hf : X.RegAt p.base f) (n : ℕ) :
    p.eval (f ^ n) = p.eval f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (SAV.PV.Inf.eval_const p 1).trans (map_one _)
  | succ n ih => rw [pow_succ, SAV.PV.Inf.eval_mul p (SAV.PV.RegAt.pow hf n) hf, ih, pow_succ]

lemma eval_smul (c : ℂ) (hf : X.RegAt p.base f) :
    p.eval (c • f) = c • p.eval f := by
  change p.eval ((fun _ => c) * f) = _
  rw [SAV.PV.Inf.eval_mul p (SAV.PV.RegAt.const c) hf, SAV.PV.Inf.eval_const p, Algebra.smul_def]

lemma eval_sum {ι : Type*} (s : Finset ι) {f : ι → X → ℂ}
    (hf : ∀ i ∈ s, X.RegAt p.base (f i)) :
    p.eval (∑ i ∈ s, f i) = ∑ i ∈ s, p.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (SAV.PV.Inf.eval_const p 0).trans (map_zero _)
  | @insert i s hi ih =>
    have h : ∀ j ∈ s, X.RegAt p.base (f j) :=
      fun j hj => hf _ (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      SAV.PV.Inf.eval_add p (hf i (Finset.mem_insert_self ..)) (SAV.PV.RegAt.sum h), ih h]

lemma regAt_eval_poly {ι : Type*} {x : X} {f : X → ι → ℂ}
    (hf : ∀ i, X.RegAt x (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    X.RegAt x (fun x => P.eval (f x)) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact Conjectures.Bsd.ShaAvApproxBaseV1.PVH.regAt_const X _
  | add P Q hp hq => simp only [map_add]; exact (SAV.PV.RegAt.add hp) hq
  | mul_X P i hp => simp only [map_mul, eval_X]; exact (SAV.PV.RegAt.mul hp) (hf _)

lemma eval_poly {ι : Type*} {f : X → ι → ℂ}
    (hf : ∀ i, X.RegAt p.base (fun x => f x i)) (P : MvPolynomial ι ℂ) :
    p.eval (fun x => P.eval (f x)) =
      aeval (fun i => p.eval (fun x => f x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C, aeval_C]; exact SAV.PV.Inf.eval_const p c
  | add P Q hp hq =>
    simp only [map_add]
    rw [SAV.PV.Inf.eval_add_apply p (regAt_eval_poly hf _) (regAt_eval_poly hf _), hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, eval_X, aeval_X]
    rw [SAV.PV.Inf.eval_mul_apply p (regAt_eval_poly hf _) (hf _), hp]

lemma res_aff (i j : X.ι) : Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (p.aff i j) = X.aff p.base i j := by
  rw [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff, map_mul, p.reduce]
  by_cases hi : X.coord p.base i = 0
  · have hnu : ¬IsUnit (p.coord i) := by rw [Conjectures.Bsd.ShaAvApproxBaseV1.Aug.isUnit_iff, p.reduce]; exact not_not.mpr hi
    rw [Ring.inverse_non_unit _ hnu, map_zero, mul_zero]
    change 0 = X.coord p.base j / X.coord p.base i
    rw [hi, div_zero]
  · have hu : IsUnit (p.coord i) := Conjectures.Bsd.ShaAvApproxBaseV1.Aug.unit (by rwa [p.reduce])
    have hri : Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (Ring.inverse (p.coord i)) = (X.coord p.base i)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← p.reduce i, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one])
    rw [hri, ← div_eq_mul_inv]; rfl

lemma aff_mul_coord {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.aff i j * p.coord i = p.coord j :=
  Ring.inverse_mul_cancel_right _ _ (Conjectures.Bsd.ShaAvApproxBaseV1.Aug.unit (by rwa [p.reduce]))

lemma aff_self {i : X.ι} (hi : X.coord p.base i ≠ 0) : p.aff i i = 1 :=
  Ring.mul_inverse_cancel _ (Conjectures.Bsd.ShaAvApproxBaseV1.Aug.unit (by rwa [p.reduce]))

lemma eval_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.eval (fun x => X.aff x i j) = p.aff i j := by
  change p.eval (X.var j / X.var i) = _
  rw [SAV.PV.Inf.eval_ratio p (X.var_mem _) (X.var_mem _) hi, SAV.PV.Inf.form_var p, SAV.PV.Inf.form_var p]
  rfl

lemma eval_poly_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (P : MvPolynomial X.ι ℂ) :
    p.eval (fun x => P.eval (X.aff x i)) = aeval (p.aff i) P := by
  rw [SAV.PV.Inf.eval_poly p (f := fun x => X.aff x i) (fun j => X.regAt_aff hi j)]
  rw [show (fun j => p.eval (fun x => X.aff x i j)) = p.aff i from
    funext (SAV.PV.Inf.eval_aff p hi)]

lemma aeval_aff {P : MvPolynomial X.ι ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (i : X.ι) :
    aeval (p.aff i) P = Ring.inverse (p.coord i)^d * aeval p.coord P := by
  rw [show p.aff i = Ring.inverse (p.coord i) • p.coord from
    funext fun _ => mul_comm _ _, Conjectures.Bsd.ShaAvApproxBaseV1.PVH.aeval_hom_smul hp]

lemma form_ratio {d : ℕ} (hf : f ∈ X.forms d) (hg : g ∈ X.forms d) (hx : g p.base ≠ 0) :
    p.eval (f / g) * p.form d g = p.form d f := by
  rw [SAV.PV.Inf.eval_ratio p hf hg hx, Ring.inverse_mul_cancel_right _ _ ((SAV.PV.Inf.unit_form p).mpr hx)]

lemma form_congr (d : ℕ) (he : f =ᶠ[Conjectures.Bsd.ShaAvApproxBaseV1.PVH.nhds X p.base] g) :
    p.form d f = p.form d g :=
  SAV.PV.Inf.eval_congr p (he.mono fun _ hx => congrArg (· / _) hx)

lemma form_local {i : X.ι} (hi : X.coord p.base i ≠ 0) {d : ℕ}
    (hf : X.RegAt p.base (fun x => f x / X.coord x i ^ d)) :
    p.eval (fun x => f x / X.coord x i ^ d) * p.coord i ^ d = p.form d f := by
  let l := X.lead p.base
  have hl : X.coord p.base l ≠ 0 := by rw [SAV.PV.coord_lead]; exact one_ne_zero
  have he : p.eval (fun x => X.aff x l i) = p.coord i :=
    (SAV.PV.Inf.eval_aff p hl i).trans (by dsimp only [Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff, id]; rw [p.norm, Ring.inverse_one, mul_one])
  rw [← he, ← SAV.PV.Inf.eval_pow p (X.regAt_aff hl i),
    ← SAV.PV.Inf.eval_mul p hf (SAV.PV.RegAt.pow (X.regAt_aff hl i) d)]
  apply SAV.PV.Inf.eval_congr p
  refine (X.eventually_ne_zero (X.var_mem i) hi).mono fun x hx => ?_
  change f x / X.coord x i ^ d * X.aff x l i ^ d = _
  rw [PV.aff, div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero d hx)]

lemma regAt_form_div {x : X} {d : ℕ} (hf : f ∈ X.forms d) {i : X.ι}
    (hi : X.coord x i ≠ 0) : X.RegAt x (fun y => f y / X.coord y i ^ d) := by
  have hg : X.var i ^ d ∈ X.forms d := by
    simpa using X.pow_mem (X.var_mem i) d
  exact X.regAt_div hf hg (pow_ne_zero _ hi)

lemma form_coord {d : ℕ} (hf : f ∈ X.forms d) {i : X.ι}
    (hi : X.coord p.base i ≠ 0) :
    p.eval (fun x => f x / X.coord x i ^ d) * p.coord i ^ d = p.form d f :=
  SAV.PV.Inf.form_local p hi (regAt_form_div hf hi)

lemma coord_via_aff {i : X.ι} (hi : X.coord p.base i ≠ 0) (j : X.ι) :
    p.coord j = p.aff i j * Ring.inverse (p.aff i (X.lead p.base)) := by
  change _ = _ * Ring.inverse (p.coord (X.lead p.base) * Ring.inverse (p.coord i))
  rw [p.norm, one_mul, Ring.inverse_inverse (Conjectures.Bsd.ShaAvApproxBaseV1.Aug.unit (by rwa [p.reduce])),
    SAV.PV.Inf.aff_mul_coord p hi]

lemma ext_aff {q : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R} (hb : p.base = q.base) {i : X.ι}
    (hi : X.coord p.base i ≠ 0) (he : p.aff i = q.aff i) : p = q :=
  by
    have hc : p.coord = q.coord := funext fun j => by rw [SAV.PV.Inf.coord_via_aff p hi, SAV.PV.Inf.coord_via_aff q (hb ▸ hi), he, hb]
    cases p; cases q; dsimp at hb hc; subst hb hc; rfl

end Inf

/-- Construct an infinitesimal point using any chart meeting `x`. -/
lemma exists_inf_aff (X : PV) {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    (x : X) {i : X.ι} (hi : X.coord x i ≠ 0) (z : X.ι → R)
    (zi : z i = 1) (red : ∀ j, Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (z j) = X.aff x i j)
    (vanish : ∀ {d : ℕ} {P : MvPolynomial X.ι ℂ}, P.IsHomogeneous d →
      (∀ y, P.eval (X.coord y) = 0) → aeval z P = 0) :
    ∃ p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R, p.base = x ∧ p.aff i = z := by
  have hz : Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (z (X.lead x)) = (X.coord x i)⁻¹ := by
    rw [red, aff, X.coord_lead, one_div]
  have hu : IsUnit (z (X.lead x)) := Conjectures.Bsd.ShaAvApproxBaseV1.Aug.unit (by simpa only [hz] using inv_ne_zero hi)
  let p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X R :=
    { base := x
      coord := Ring.inverse (z (X.lead x)) • z
      reduce := by
        intro j
        have hri : Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (Ring.inverse (z (X.lead x))) = (Conjectures.Bsd.ShaAvApproxBaseV1.Aug.res (z (X.lead x)))⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul, Ring.inverse_mul_cancel _ hu, map_one])
        rw [Pi.smul_apply, smul_eq_mul, map_mul, hri, hz, inv_inv, red]; exact mul_div_cancel₀ _ hi
      norm := Ring.inverse_mul_cancel _ hu
      vanish := fun hp h => by rw [Conjectures.Bsd.ShaAvApproxBaseV1.PVH.aeval_hom_smul hp, vanish hp h, mul_zero] }
  refine ⟨p,rfl,funext fun j => ?_⟩
  apply (Conjectures.Bsd.ShaAvApproxBaseV1.Aug.unit (by rwa [p.reduce])).mul_right_cancel
  rw [SAV.PV.Inf.aff_mul_coord p hi j]
  change _ * z j = z j * (_ * z i)
  rw [zi, mul_one, mul_comm]

end SAV.PV
end
end
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
