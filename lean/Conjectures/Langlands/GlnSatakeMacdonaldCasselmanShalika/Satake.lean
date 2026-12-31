import Conjectures.Langlands.GlnSatakeMacdonaldCasselmanShalika.Foundation
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.AddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Inlined finite coset summation lemmas from the verified module Conjectures.LanglandsBridges.BridgeV1SatakeConvolutionGenerators. -/

namespace SatakeGen
noncomputable section
open scoped Classical
variable {M : Type} [Group M] {D : Subgroup M}
variable {E : Type} [AddCommGroup E] [Module ℂ E]

def q (D : Subgroup M) (x : M) : M ⧸ D := x

theorem qr (a : M ⧸ D) : q D (Quotient.out a) = a := Quotient.out_eq a

theorem shift {x y : M} (h : q D x = q D y) : ∃ k ∈ D, y = x*k :=
  ⟨_, QuotientGroup.eq.mp h, (mul_inv_cancel_left x y).symm⟩

theorem qm (x : M) {k : M} (hk : k ∈ D) : q D (x*k) = q D x := by
  symm
  apply QuotientGroup.eq.mpr
  simpa using hk

def bi (D : Subgroup M) (f : M → ℂ) :=
  (∀ x, ∀ k ∈ D, f (k*x) = f x ∧ f (x*k) = f x) ∧
  (Function.support (fun a : M ⧸ D => f (Quotient.out a))).Finite

theorem same {f : M → ℂ} (hf : bi D f) {x y : M} (h : q D x = q D y) : f x = f y := by
  obtain ⟨k,hk,rfl⟩ := shift h
  exact (hf.1 x k hk).2.symm

def supp (D : Subgroup M) (f : M → ℂ) (hf : bi D f) := hf.2.toFinset

theorem mem {f : M → ℂ} (hf : bi D f) (x : M) : q D x ∈ supp D f hf ↔ f x ≠ 0 := by
  simp only [supp, Set.Finite.mem_toFinset, Function.mem_support, same hf (qr (q D x))]

def total (D : Subgroup M) (f : M → ℂ) (W : M → E) :=
  ∑ᶠ a : M ⧸ D, f (Quotient.out a) • W (Quotient.out a)

theorem restrictSum {I : Type} (A : Finset I) (p : I → M) (hi : Set.InjOn (fun i => q D (p i)) ↑A)
    {f : M → ℂ} (hf : bi D f) (hc : ∀ x, f x ≠ 0 → ∃ i ∈ A, q D (p i) = q D x)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D f W = ∑ i ∈ A, f (p i) • W (p i) := by
  unfold total
  rw [finsum_eq_sum_of_support_subset _ (s := A.image (fun i => q D (p i))) (by
    intro a ha
    obtain ⟨i,hi',he⟩ := hc (Quotient.out a) (by
      intro h; exact ha (by simp [h]))
    exact Finset.mem_image.mpr ⟨i,hi',he.trans (qr a)⟩), Finset.sum_image hi]
  exact Finset.sum_congr rfl fun i _ => by rw [same hf (qr (q D (p i))), hw _ _ (qr (q D (p i)))]

theorem basic {f : M → ℂ} (hf : bi D f) (W : M → E) :
    total D f W = ∑ a ∈ supp D f hf, f (Quotient.out a) • W (Quotient.out a) := by
  apply finsum_eq_sum_of_support_subset
  intro a ha
  change a ∈ supp D f hf
  simp only [supp, Set.Finite.mem_toFinset, Function.mem_support]
  intro h
  exact ha (by change f (Quotient.out a) = 0 at h; simp [h])

theorem translate {f : M → ℂ} (hf : bi D f) {k : M} (hk : k ∈ D)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D f (fun y => W (k*y)) = total D f W := by
  rw [basic hf, restrictSum (supp D f hf) (fun a => k * Quotient.out a) (D := D) (by
    intro i _ j _ h
    change k • q D (Quotient.out i) = k • q D (Quotient.out j) at h
    rw [qr,qr] at h
    simpa using congrArg (fun a : M ⧸ D => k⁻¹ • a) h) hf (by
      intro x hx
      refine ⟨_,(mem hf (k⁻¹*x)).mpr (by rw [(hf.1 _ _ (D.inv_mem hk)).1]; exact hx),?_⟩
      change k • q D (Quotient.out (q D (k⁻¹*x))) = q D x
      rw [qr]; change q D (k*(k⁻¹*x)) = _; rw [mul_inv_cancel_left]) W hw]
  exact Finset.sum_congr rfl fun i _ => by rw [(hf.1 _ k hk).1]

def cv (D : Subgroup M) (f g : M → ℂ) (x : M) :=
  ∑ᶠ a : M ⧸ D, f (Quotient.out a) * g ((Quotient.out a)⁻¹*x)

theorem cvsum {f : M → ℂ} (hf : bi D f) (g : M → ℂ) (x : M) :
    cv D f g x = ∑ a ∈ supp D f hf, f (Quotient.out a) * g ((Quotient.out a)⁻¹*x) :=
  basic hf (fun y => g (y⁻¹*x))

theorem cvbi {f g : M → ℂ} (hf : bi D f) (hg : bi D g) : bi D (cv D f g) := by
  constructor
  · intro x k hk
    constructor
    · have h := translate hf hk (fun y => g (y⁻¹*(k*x))) (by
        intro y z e
        obtain ⟨j,hj,rfl⟩ := shift e
        rw [mul_inv_rev, mul_assoc, (hg.1 _ _ (D.inv_mem hj)).1])
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h
      exact h.symm
    · unfold cv
      apply congrArg finsum
      funext a
      rw [← mul_assoc, (hg.1 _ k hk).2]
  · refine ((supp D f hf).finite_toSet.biUnion (fun a _ =>
      ((supp D g hg).finite_toSet.image (fun c => (Quotient.out a : M) • c)))).subset ?_
    intro c hc
    change cv D f g (Quotient.out c) ≠ 0 at hc
    rw [cvsum hf] at hc
    obtain ⟨a,ha,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    refine Set.mem_iUnion₂.mpr ⟨a,ha,_,(mem hg _).mpr (right_ne_zero_of_mul hn),?_⟩
    change q D (Quotient.out a * ((Quotient.out a)⁻¹ * Quotient.out c)) = c
    rw [mul_inv_cancel_left, qr]

theorem cvtotal {f g : M → ℂ} (hf : bi D f) (hg : bi D g)
    (W : M → E) (hw : ∀ x y, q D x = q D y → W x = W y) :
    total D (cv D f g) W = ∑ a ∈ supp D f hf, f (Quotient.out a) •
      total D g (fun y => W (Quotient.out a * y)) := by
  let C := supp D (cv D f g) (cvbi hf hg)
  let A := C ∪ (supp D f hf).biUnion (fun a => (supp D g hg).image (fun c => (Quotient.out a : M) • c))
  have hi : Set.InjOn (fun a : M ⧸ D => q D (Quotient.out a)) ↑A := by
    intro a _ c _ h; simpa only [qr] using h
  rw [restrictSum A Quotient.out hi (cvbi hf hg) (by
    intro x hx; exact ⟨_,Finset.mem_union_left _ ((mem (cvbi hf hg) x).mpr hx),qr _⟩) W hw]
  simp only [cvsum hf, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  let t : M := Quotient.out a
  have eq (c : M ⧸ D) : q D (t⁻¹ * Quotient.out c) = t⁻¹ • c := by
    change t⁻¹ • q D (Quotient.out c) = _
    rw [qr]
  have inj : Set.InjOn (fun c : M ⧸ D => q D (t⁻¹ * Quotient.out c)) ↑A := by
    intro i _ j _ h
    simp only [eq] at h
    simpa using congrArg (fun a : M ⧸ D => t • a) h
  have cov (x : M) (hx : g x ≠ 0) : ∃ i ∈ A, q D (t⁻¹ * Quotient.out i) = q D x := by
    refine ⟨t • q D x, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_image.mpr ⟨_,(mem hg x).mpr hx,rfl⟩⟩), ?_⟩
    rw [eq, inv_smul_smul]
  rw [restrictSum A (fun c => t⁻¹ * Quotient.out c) inj hg cov (fun y => W (t*y)) (by
    intro x y h; exact hw _ _ (congrArg (fun c : M ⧸ D => t • c) h)), Finset.smul_sum]
  simp only [t, mul_inv_cancel_left]


theorem addTotal {f g : M → ℂ} (hf : bi D f) (hg : bi D g) (W : M → E) :
    total D (f+g) W = total D f W + total D g W := by
  have fin (u : M → ℂ) (hu : bi D u) : (Function.support (fun a : M ⧸ D => u (Quotient.out a) • W (Quotient.out a))).Finite := by
    refine hu.2.subset ?_
    intro a ha h
    change u (Quotient.out a) = 0 at h
    exact ha (by simp [h])
  unfold total
  simp only [Pi.add_apply, add_smul]
  exact finsum_add_distrib (fin f hf) (fin g hg)

theorem scaleTotal {f : M → ℂ} (hf : bi D f) (c : ℂ) (W : M → E) :
    total D (c • f) W = c • total D f W := by
  rw [basic hf, Finset.smul_sum]
  unfold total
  rw [finsum_eq_sum_of_support_subset _ (s := supp D f hf) (by
    intro a ha; change a ∈ supp D f hf
    simp only [supp, Set.Finite.mem_toFinset, Function.mem_support]; intro h
    change f (Quotient.out a) = 0 at h; exact ha (by simp [h]))]
  simp only [Pi.smul_apply, smul_assoc]

end
end SatakeGen

/-! ## Integral and unipotent subgroups over Laurent series -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL

abbrev Wt (n : ℕ) := Fin n → ℤ

structure LocalData (F : Type) [Field F] where
  O : Subring F
  π : F
  hπ : π ≠ 0
  size : ℕ
  lift : Fin size → F
  res : Residues O π lift
  disc : discrete O π
  Q : ℂ
  sq : Q ^ 2 = size
  nz : Q ≠ 0
  cartan : ∀ {m : ℕ} (g : GroupOf m F), ∃! μ : Wt m,
    Antitone μ ∧ g ∈ doubleCoset O (torus hπ μ)

namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}

abbrev K (n : ℕ) := compact D.O n
abbrev t (μ : Wt n) := torus D.hπ μ
abbrev delta (μ : Wt n) := CS.halfModulus D.Q μ
abbrev cell (μ : Wt n) := doubleCoset D.O (D.t μ)
def N (n : ℕ) : Subgroup (GroupOf n F) where
  carrier := {u | unipotent u}
  mul_mem' := upper_mul
  one_mem' := upper_one
  inv_mem' := upper_inv

theorem closure_eq (n : ℕ) : Subgroup.closure {u : GroupOf n F | unipotent u} = N n :=
  Subgroup.closure_eq (N n)

theorem compact_eq (O : Subring F) (m : ℕ) :
    (Matrix.GeneralLinearGroup.map (n := Fin m) O.subtype).range = compact O m := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun i j => (a.val i j).property, fun i j => (a.inv i j).property⟩
  · intro h
    let u := Matrix.of fun i j => (⟨g.val i j, h.1 i j⟩ : O)
    let v := Matrix.of fun i j => (⟨g.inv i j, h.2 i j⟩ : O)
    have inj : Function.Injective (RingHom.mapMatrix O.subtype (m := Fin m)) := by
      intro a b ha
      exact Matrix.ext fun i j => Subtype.ext (congrArg (fun A => A i j) ha)
    have hu : O.subtype.mapMatrix u = g.val := rfl
    have hv : O.subtype.mapMatrix v = g.inv := rfl
    refine ⟨⟨u,v,inj ?_,inj ?_⟩,Units.ext rfl⟩
    · rw [map_mul, hu, hv, Units.val_inv, map_one]
    · rw [map_mul, hu, hv, Units.inv_val, map_one]

theorem t_perm (μ : Wt n) (σ : Equiv.Perm (Fin n)) :
    D.t (μ ∘ σ) = perm F σ * D.t μ * (perm F σ)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  change Matrix.diagonal _ * σ.permMatrix F = σ.permMatrix F * Matrix.diagonal _
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, perm_apply]
  split
  · next h => subst j; simp
  · simp

theorem central (a : ℤ) (g : GroupOf n F) : D.t (fun _ => a) * g = g * D.t (fun _ => a) := by
  apply Units.ext
  change Matrix.diagonal _ * g.val = g.val * Matrix.diagonal _
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem t_inv (μ : Wt n) : (D.t μ)⁻¹ = D.t (-μ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [t, t, torus_add, add_neg_cancel, torus_zero]

end LocalData

section Concrete
open HahnSeries
variable {k : Type} [Field k]
abbrev PS (k : Type) [Field k] := LaurentSeries.powerSeries_as_subring k
abbrev X (k : Type) [Field k] : LaurentSeries k := single 1 1
abbrev inc (k : Type) [Field k] := ofPowerSeries ℤ k

theorem Xne : X k ≠ 0 := by simp [X]
theorem image_mem (f : PowerSeries k) : inc k f ∈ PS k := ⟨f, trivial, rfl⟩
theorem inv_integral (f : PowerSeries k) (hf : IsUnit f) : (inc k f)⁻¹ ∈ PS k := by
  obtain ⟨u, rfl⟩ := hf
  have h := image_mem (u⁻¹).val
  have he : (inc k u.val)⁻¹ = inc k (u⁻¹).val := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, Units.mul_inv, map_one]
  rwa [he]

theorem integral_div (f : PowerSeries k) :
    (X k)⁻¹ * inc k f ∈ PS k ↔ PowerSeries.constantCoeff f = 0 := by
  rw [← PowerSeries.X_dvd_iff]
  have hx : inc k PowerSeries.X = X k := PowerSeries.coe_X
  constructor
  · rintro ⟨g,_,hg⟩
    refine ⟨g, ofPowerSeries_injective (Γ := ℤ) ?_⟩
    change inc k f = inc k (_ * g)
    rw [map_mul, hx, hg, mul_inv_cancel_left₀ Xne]
  · rintro ⟨g, rfl⟩
    rw [map_mul, hx, inv_mul_cancel_left₀ Xne]
    exact image_mem _

theorem ps_disc : discrete (PS k) (X k) := by
  intro x hx
  refine ⟨x.order, inc k x.powerSeriesPart, ?_, image_mem _, inv_integral _ ?_⟩
  · rw [mul_comm, show X k ^ x.order = single x.order 1 from (RatFunc.single_zpow x.order).symm]
    exact x.single_order_mul_powerSeriesPart.symm
  · rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
    exact mt coeff_order_eq_zero.mp hx

variable [Fintype k]
def digits (k : Type) [Field k] [Fintype k] (a : Fin (Fintype.card k)) :=
  inc k (PowerSeries.C ((Fintype.equivFin k).symm a))

theorem ps_res : Residues (PS k) (X k) (digits k) := by
  refine ⟨by rw [show X k = inc k PowerSeries.X from PowerSeries.coe_X.symm]; exact image_mem _, ?_, ?_, fun _ => image_mem _, ?_, ?_⟩
  · have h := integral_div (1 : PowerSeries k)
    simpa using h
  · rintro _ ⟨f,_,rfl⟩ h
    exact inv_integral f (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
      (mt (integral_div f).mpr h)))
  · rintro _ ⟨f,_,rfl⟩
    refine ⟨Fintype.equivFin k (PowerSeries.constantCoeff f), ?_⟩
    change _ * (inc k f - digits k _) ∈ _
    rw [digits, ← map_sub, integral_div]
    simp
  · intro a b hab
    rw [digits, digits, ← map_sub, integral_div, map_sub, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, sub_eq_zero] at hab
    exact (Fintype.equivFin k).symm.injective hab

omit [Fintype k] in
set_option maxHeartbeats 800000 in
theorem ps_cartan {n : ℕ} (g : GroupOf n (LaurentSeries k)) : ∃! μ : Wt n,
    Antitone μ ∧ g ∈ doubleCoset (PS k) (torus Xne μ) := by
  have eq (μ : Wt n) : LFInfra.BruhatTits.Cartan (PowerSeries.X : PowerSeries k) g μ ↔
      g ∈ doubleCoset (PS k) (torus Xne μ) := by
    unfold LFInfra.BruhatTits.Cartan doubleCoset
    have hx : algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X = X k := PowerSeries.coe_X
    simp only [hx]
    rw [← LocalData.compact_eq]
    let emb := Matrix.GeneralLinearGroup.map (n := Fin n) (inc k)
    let e := Matrix.GeneralLinearGroup.mapEquiv (Fin n) (LaurentSeries.powerSeriesEquivSubring k)
    constructor
    · rintro ⟨u,v,h⟩
      exact ⟨emb u, ⟨e u,rfl⟩, emb v, ⟨e v,rfl⟩, Units.ext h⟩
    · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,he⟩
      obtain ⟨u,rfl⟩ := e.surjective u
      obtain ⟨v,rfl⟩ := e.surjective v
      exact ⟨u,v,congrArg Units.val he⟩
  simp_rw [← eq]
  exact LFInfra.BruhatTits.cartan PowerSeries.irreducible_X g

def series (k : Type) [Field k] [Fintype k] : LocalData (LaurentSeries k) where
  O := PS k
  π := X k
  hπ := Xne
  size := Fintype.card k
  lift := digits k
  res := ps_res
  disc := ps_disc
  Q := ↑(Real.sqrt (Fintype.card k))
  sq := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  nz := by simp
  cartan := ps_cartan
end Concrete

end LSGL
end

/-! ## Iwasawa coordinates and Satake convolution -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL

abbrev Param (n : ℕ) := Fin n → ℂˣ
def mon {n : ℕ} (z : Param n) (μ : Wt n) := ∏ i, (z i : ℂ) ^ μ i
theorem mon_add {n : ℕ} (z : Param n) (μ ν : Wt n) : mon z (μ+ν) = mon z μ * mon z ν := by
  simp only [mon, Pi.add_apply, zpow_add₀ (Units.ne_zero _), prod_mul_distrib]

namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}
variable {f g : GroupOf n F → ℂ}

abbrev Good (f : GroupOf n F → ℂ) := bi (D.K n) f
abbrev CV (f g : GroupOf n F → ℂ) := cv (D.K n) f g
def act (f W : GroupOf n F → ℂ) (g : GroupOf n F) :=
  total (D.K n) f (fun x => W (g*x))
def Right (W : GroupOf n F → ℂ) : Prop :=
  ∀ g k, k ∈ D.K n → W (g*k) = W g

theorem aq {W : GroupOf n F → ℂ} (h : D.Right W) (a x y : GroupOf n F)
    (he : q (D.K n) x = q (D.K n) y) : W (a*x) = W (a*y) := by
  obtain ⟨k,hk,rfl⟩ := shift he
  rw [← mul_assoc, h _ _ hk]

theorem stable (hf : D.Good f) {W : GroupOf n F → ℂ} (h : D.Right W) :
    D.Right (D.act f W) := by
  intro g k hk
  simpa only [act,mul_assoc] using translate hf hk (fun y => W (g*y)) (D.aq h g)

theorem compose (hf : D.Good f) (hg : D.Good g) {W : GroupOf n F → ℂ} (h : D.Right W)
    (a : GroupOf n F) : D.act (D.CV f g) W a = D.act f (D.act g W) a := by
  unfold act CV
  rw [cvtotal hf hg _ (D.aq h a), basic hf]
  simp only [mul_assoc]

theorem total_tsum (hf : D.Good f) (W : GroupOf n F → ℂ) :
    (∑' x : GroupOf n F ⧸ D.K n, f x.out * W x.out) = total (D.K n) f W := by
  apply tsum_eq_finsum
  exact hf.2.subset fun _ h => left_ne_zero_of_mul h

theorem move (μ : Wt n) {u : GroupOf n F} (hu : unipotent u) :
    ∃ v, unipotent v ∧ D.t μ * u = v * D.t μ := by
  refine ⟨D.t μ * u * (D.t μ)⁻¹, ?_, by group⟩
  have e (i j) : (D.t μ * u * (D.t μ)⁻¹).val i j = D.π ^ μ i * u.val i j * (D.π ^ μ j)⁻¹ := by
    change (Matrix.diagonal (fun a => D.π ^ μ a) * u.val * Matrix.diagonal (fun a => (D.π ^ μ a)⁻¹)) i j = _
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact ⟨fun i => by rw [e,hu.1,mul_one,mul_inv_cancel₀ (zpow_ne_zero _ D.hπ)],
    fun i j h => by rw [e,hu.2 i j h,mul_zero,zero_mul]⟩

theorem iw (g : GroupOf n F) : ∃ μ : Wt n, ∃ u, unipotent u ∧
    q (D.K n) g = q (D.K n) (u * D.t μ) := by
  obtain ⟨u,hu,μ,k,hk,rfl⟩ := iwasawa D.hπ D.res.uniformizer D.res.nonunit D.disc g
  exact ⟨μ,u,hu,qm _ hk⟩

def wt (g : GroupOf n F) := (D.iw g).choose

theorem wt_eq {x u : GroupOf n F} {μ : Wt n} (hu : unipotent u)
    (he : q (D.K n) x = q (D.K n) (u * D.t μ)) : D.wt x = μ := by
  obtain ⟨v,hv,hv'⟩ := (D.iw x).choose_spec
  have e := hv'.symm.trans he
  exact le_antisymm
    (weight_le D.hπ D.res.uniformizer D.res.nonunit hv hu (QuotientGroup.eq.mp e))
    (weight_le D.hπ D.res.uniformizer D.res.nonunit hu hv (QuotientGroup.eq.mp e.symm))

theorem wt_q {x y : GroupOf n F} (he : q (D.K n) x = q (D.K n) y) :
    D.wt x = D.wt y := by
  obtain ⟨v,hv,h⟩ := (D.iw y).choose_spec
  exact D.wt_eq hv (he.trans h)

theorem wt_t (μ : Wt n) : D.wt (D.t μ) = μ := D.wt_eq upper_one (by rw [one_mul])

theorem wt_mul {u : GroupOf n F} (hu : unipotent u) (μ : Wt n) (x : GroupOf n F) :
    D.wt (u * D.t μ * x) = μ + D.wt x := by
  obtain ⟨v,hv,h⟩ := (D.iw x).choose_spec
  obtain ⟨w,hw,he⟩ := D.move μ hv
  apply D.wt_eq (upper_mul hu hw)
  have hh : q (D.K n) (u * D.t μ * x) = q (D.K n) (u * D.t μ * (v * D.t (D.wt x))) :=
    congrArg (fun y : GroupOf n F ⧸ D.K n => (u * D.t μ) • y) h
  rw [hh, mul_assoc u, ← mul_assoc (D.t μ), he, mul_assoc w, t, t, torus_add, ← mul_assoc u w]

abbrev U (F : Type) [Field F] (n : ℕ) := N (F := F) n
abbrev J (n : ℕ) := (D.K n).comap (U F n).subtype
def row (μ : Wt n) (x : U F n ⧸ D.J n) :=
  q (D.K n) (D.t μ * x.out.val)

theorem wt_row (μ : Wt n) (x : U F n ⧸ D.J n) : D.wt (D.row μ x).out = μ := by
  obtain ⟨v,hv,e⟩ := D.move μ (u := x.out.val) x.out.property
  exact D.wt_eq hv ((qr _).trans (congrArg (q (D.K n)) e))

theorem row_inj (μ : Wt n) : Function.Injective (D.row μ) := by
  intro x y h
  have H : (D.t μ * x.out.val)⁻¹ * (D.t μ * y.out.val) ∈ D.K n := QuotientGroup.eq.mp h
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left] at H
  have e : q (D.J n) x.out = q (D.J n) y.out := QuotientGroup.eq.mpr H
  rwa [qr,qr] at e

theorem row_cover (x : GroupOf n F ⧸ D.K n) : x ∈ Set.range (D.row (D.wt x.out)) := by
  obtain ⟨v,hv,h⟩ := (D.iw x.out).choose_spec
  obtain ⟨w,hw,he⟩ := D.move (-(D.wt x.out)) hv
  rw [← D.t_inv] at he
  have hw' : D.t (D.wt x.out) * w = v * D.t (D.wt x.out) := by rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← he, mul_inv_cancel_left]
  let z : U F n := ⟨w,hw⟩
  refine ⟨q (D.J n) z, ?_⟩
  have hx : (q (D.J n) z).out⁻¹ * z ∈ D.J n := QuotientGroup.eq.mp (qr (q (D.J n) z))
  refine Eq.trans (b := q (D.K n) (D.t (D.wt x.out) * w)) (QuotientGroup.eq.mpr ?_) ?_
  · rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact hx
  · rw [hw']
    exact h.symm.trans (qr _)

def push (f : GroupOf n F → ℂ) (b : Wt n → ℂ) :=
  total (D.K n) f (fun x => D.delta (D.wt x) * b (D.wt x))
def sc (f : GroupOf n F → ℂ) (μ : Wt n) := D.push f (fun ν => if ν = μ then 1 else 0)
def ev (f : GroupOf n F → ℂ) (z : Param n) := D.push f (mon z)

theorem sc_eq (hf : D.Good f) (μ : Wt n) :
    D.delta μ * (∑' x : U F n ⧸ D.J n, f (D.t μ * x.out.val)) = D.sc f μ := by
  unfold sc push
  rw [← D.total_tsum hf, ← (D.row_inj μ).tsum_eq, ← tsum_mul_left]
  · apply tsum_congr
    intro x
    have e : q (D.K n) (D.row μ x).out = q (D.K n) (D.t μ * x.out.val) := qr _
    simp [same hf e, D.wt_row, mul_comm]
  · intro x hx
    have he : D.wt x.out = μ := by
      by_contra h
      apply hx
      simp [h]
    rw [← he]
    exact D.row_cover x

theorem sc_support (hf : D.Good f) :
    Function.support (D.sc f) ⊆ ↑((supp (D.K n) f hf).image (fun a => D.wt a.out)) := by
  intro μ h
  by_contra hn
  apply h
  rw [sc,push,basic hf]
  exact sum_eq_zero fun a ha => by
    have hne : D.wt a.out ≠ μ := fun e => hn (mem_image.mpr ⟨a,ha,e⟩)
    simp [hne]

theorem push_sum (hf : D.Good f) (b : Wt n → ℂ) :
    (∑' μ, D.sc f μ * b μ) = D.push f b := by
  let A := (supp (D.K n) f hf).image (fun a => D.wt a.out)
  rw [tsum_eq_sum (s := A) (fun μ h => mul_eq_zero_of_left (by
    by_contra he; exact h (D.sc_support hf he)) _)]
  simp only [sc, push, basic hf, smul_eq_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_eq_single_of_mem (D.wt a.out) (show D.wt a.out ∈ A from mem_image.mpr ⟨a,ha,rfl⟩)]
  · simp [mul_assoc]
  · intro μ _ hne
    simp [Ne.symm hne]

theorem push_prod (hf : D.Good f) (hg : D.Good g) (b : Wt n → ℂ) :
    D.push (D.CV f g) b = D.push f (fun μ => D.push g (fun ν => b (μ+ν))) := by
  let W := fun x : GroupOf n F => D.delta (D.wt x) * b (D.wt x)
  have r : ∀ x y, q (D.K n) x = q (D.K n) y → W x = W y :=
    fun x y h => by simp only [W, D.wt_q h]
  change total _ (cv _ _ _) W = _
  rw [cvtotal hf hg W r, push, basic hf]
  refine sum_congr rfl fun a _ => ?_
  obtain ⟨u,hu,he⟩ := (D.iw a.out).choose_spec
  obtain ⟨k,hk,h⟩ := shift he.symm
  have e : a.out = u * D.t (D.wt a.out) * k := h
  congr 1
  conv_lhs => arg 3; ext x; rw [e, mul_assoc]
  rw [translate hg hk (fun y => W (u * D.t (D.wt a.out) * y)) (fun x y hy =>
    r _ _ (congrArg (fun v : GroupOf n F ⧸ D.K n => (u * D.t (D.wt a.out)) • v) hy))]
  rw [basic hg,push,basic hg,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hadd (μ ν : Wt n) : D.delta (μ+ν) = D.delta μ * D.delta ν := by
    unfold delta CS.halfModulus
    rw [show CS.weight (μ+ν) = _ from CS.weight_add μ ν,zpow_add₀ D.nz]
  simp only [W, D.wt_mul hu, hadd, smul_eq_mul]
  ring

theorem ev_mul (hf : D.Good f) (hg : D.Good g) (z : Param n) :
    D.ev (D.CV f g) z = D.ev f z * D.ev g z := by
  rw [ev, D.push_prod hf hg]
  simp only [ev,push,basic hf,basic hg,smul_eq_mul,mon_add,sum_mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

end LocalData

end LSGL
end

/-! ## Central and minuscule operators -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL

def Box {n : ℕ} (a : ℤ) (b : ℕ) (μ : Wt n) := ∀ i, a ≤ μ i ∧ μ i ≤ a+b
def Sym {n : ℕ} (c : Wt n → ℂ) := ∀ (σ : Equiv.Perm (Fin n)) μ, c (μ ∘ σ) = c μ
def eigval {n : ℕ} (Q : ℂ) (z : Param n) (r : ℕ) :=
  Q ^ (r * (n-r)) * CS.e (fun i => (z i : ℂ)) r

theorem mon_col (n : ℕ) (z : Param n) (S : Finset (Fin n)) :
    mon z (column S) = ∏ i ∈ S, (z i : ℂ) := by
  simp [mon,column,prod_ite_mem]

namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}
variable {f g : GroupOf n F → ℂ}

def Bounded (a : ℤ) (b : ℕ) (f : GroupOf n F → ℂ) :=
  ∀ x, f x ≠ 0 → ∃ μ, Antitone μ ∧ Box a b μ ∧ x ∈ D.cell μ

def charFn (μ : Wt n) (x : GroupOf n F) : ℂ := if x ∈ D.cell μ then 1 else 0
abbrev T (n r : ℕ) := D.charFn (column (front n r))
abbrev Z (n : ℕ) (a : ℤ) := D.charFn (fun _ : Fin n => a)

theorem char_ne {μ : Wt n} {x : GroupOf n F} : D.charFn μ x ≠ 0 ↔ x ∈ D.cell μ := by
  simp [charFn]

theorem char_good (μ : Wt n) [Finite (Fiber D.O (D.t μ))] : D.Good (D.charFn μ) := by
  constructor
  · intro x k hk
    have hl : k*x ∈ D.cell μ ↔ x ∈ D.cell μ := by
      constructor
      · rintro ⟨u,hu,v,hv,e⟩
        exact ⟨k⁻¹*u,(D.K n).mul_mem ((D.K n).inv_mem hk) hu,v,hv,by rw [mul_assoc,mul_assoc,← mul_assoc u,← e,inv_mul_cancel_left]⟩
      · rintro ⟨u,hu,v,hv,rfl⟩
        exact ⟨k*u,(D.K n).mul_mem hk hu,v,hv,by simp only [mul_assoc]⟩
    have hr : x*k ∈ D.cell μ ↔ x ∈ D.cell μ := by
      constructor
      · rintro ⟨u,hu,v,hv,e⟩
        exact ⟨u,hu,v*k⁻¹,(D.K n).mul_mem hv ((D.K n).inv_mem hk),by rw [← mul_assoc,← e,mul_inv_cancel_right]⟩
      · rintro ⟨u,hu,v,hv,rfl⟩
        exact ⟨u,hu,v*k,(D.K n).mul_mem hv hk, mul_assoc _ _ _⟩
    simp [charFn,hl,hr]
  · refine (Set.finite_range (fun x : Fiber D.O (D.t μ) => x.val)).subset ?_
    intro x hx
    exact ⟨⟨x,x.out,D.char_ne.mp hx,qr x⟩,rfl⟩

theorem goodT {r : ℕ} (hr : r ≤ n) : D.Good (D.T n r) := by
  let := Fintype.ofEquiv _ (Equiv.ofBijective _ (toFiber_bijective D.hπ D.res hr))
  exact D.char_good _

theorem goodZ (n : ℕ) (a : ℤ) : D.Good (D.Z n a) := by
  let t₀ := D.t (fun _ : Fin n => a)
  have he (x : Fiber D.O t₀) : x.val = q (D.K n) t₀ := by
    obtain ⟨x,g,⟨k,hk,l,hl,rfl⟩,rfl⟩ := x
    change q (D.K n) (k * D.t _ * l) = _
    rw [qm _ hl, ← D.central, qm _ hk]
  let : Subsingleton (Fiber D.O t₀) := ⟨fun x y => Subtype.ext ((he x).trans (he y).symm)⟩
  exact D.char_good _

theorem totalZ (a : ℤ) (W : GroupOf n F → ℂ) (hw : D.Right W) :
    total (D.K n) (D.Z n a) W = W (D.t (fun _ => a)) := by
  let t₀ := D.t (fun _ : Fin n => a)
  have ht : t₀ ∈ D.cell (fun _ => a) :=
    ⟨1,(D.K n).one_mem,1,(D.K n).one_mem,by simp [t₀]⟩
  rw [restrictSum ({t₀} : Finset _) id (by
      intro x hx y hy _; exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
      (D.goodZ n a) (by
        intro x hx
        obtain ⟨k,hk,l,hl,rfl⟩ := D.char_ne.mp hx
        refine ⟨t₀,mem_singleton_self _,?_⟩
        rw [qm _ hl,← D.central,qm _ hk];rfl) W (by
          intro x y h; obtain ⟨k,hk,rfl⟩ := shift h; exact (hw x k hk).symm)]
  simp only [sum_singleton,id_eq,Z,charFn,ite_eq_left ht,one_smul]
  rfl

theorem totalT {r : ℕ} (hr : r ≤ n) (W : GroupOf n F → ℂ) (hw : D.Right W) :
    total (D.K n) (D.T n r) W = convolution D.hπ D.lift r W 1 := by
  let A := Indices n D.size r
  let P := fun p : A => rep D.hπ D.lift p.1.val p.2
  have hp (p : A) : P p ∈ D.cell (column (front n r)) :=
    rep_mem D.hπ D.res ((mem_powersetCard.mp p.1.property).2.trans (card_front hr).symm) _
  rw [restrictSum (univ : Finset A) P (by
      intro i _ j _ h
      exact (toFiber_bijective D.hπ D.res hr).1 (Subtype.ext h))
      (D.goodT hr) (by
        intro x hx
        obtain ⟨p,hp⟩ := (toFiber_bijective D.hπ D.res hr).2 ⟨q _ x,x,D.char_ne.mp hx,rfl⟩
        exact ⟨p,mem_univ _,congrArg Subtype.val hp⟩) W (by
          intro x y h; obtain ⟨k,hk,rfl⟩ := shift h; exact (hw x k hk).symm)]
  simp only [T,charFn,hp,ite_true,one_smul]
  unfold A Indices
  rw [Fintype.sum_sigma,convolution]
  simpa only [P,one_mul] using sum_coe_sort ((univ : Finset (Fin n)).powersetCard r)
    (fun S => ∑ v : ↥(slots S) → Fin D.size, W (rep D.hπ D.lift S v))

theorem actT {r : ℕ} (hr : r ≤ n) {W : GroupOf n F → ℂ} (h : D.Right W) (x : GroupOf n F) :
    D.act (D.T n r) W x = convolution D.hπ D.lift r W x := by
  rw [act, D.totalT hr _ (fun g k hk => by rw [← mul_assoc,h _ _ hk])]
  simp [convolution]

theorem pushZ (a : ℤ) (b : Wt n → ℂ) :
    D.push (D.Z n a) b = b (fun _ => a) := by
  rw [push,D.totalZ _ _ (fun g k hk => by simp only [D.wt_q (qm g hk)]), D.wt_t]
  simp [delta,CS.halfModulus,CS.weight]

theorem pushT {r : ℕ} (hr : r ≤ n) (b : Wt n → ℂ) :
    D.push (D.T n r) b = D.Q ^ (r*(n-r)) *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, b (column S) := by
  rw [push,D.totalT hr _ (fun g k hk => by simp only [D.wt_q (qm g hk)]),convolution,mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have e (v : ↥(slots S) → Fin D.size) : D.wt (1 * rep D.hπ D.lift S v) = column S :=
    D.wt_eq (shear_upper (block_sparse D.lift S v)) (by rw [one_mul]; rfl)
  simp only [e,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    card_slots,nsmul_eq_mul,Nat.cast_pow,← D.sq,← mul_assoc]
  have h := CS.halfModulus_shift D.nz (0 : Wt n) S
  simp only [Pi.zero_apply,zero_add,CS.halfModulus_zero,mul_one,(mem_powersetCard.mp hS).2] at h
  exact congrArg (· * b (column S)) h

theorem evT {r : ℕ} (hr : r ≤ n) (z : Param n) :
    D.ev (D.T n r) z = eigval D.Q z r := by
  simp only [ev, D.pushT hr, mon_col, eigval, CS.e]

theorem scT (hf : D.Good f) {r : ℕ} (hr : r ≤ n) (μ : Wt n) :
    D.sc (D.CV f (D.T n r)) μ = D.Q ^ (r*(n-r)) *
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, D.sc f (μ - column S) := by
  rw [sc,D.push_prod hf (D.goodT hr)]
  simp only [D.pushT hr]
  simp only [sc, push,basic hf,smul_eq_mul,mul_sum,← eq_sub_iff_add_eq]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun i _ => ?_
  ring

end LocalData

end LSGL
end

/-! ## Support intervals and vertical strips -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL

variable {n : ℕ} {a : ℤ} {b : ℕ}
def ord (μ : Wt n) := μ ∘ Tuple.sortDesc μ

theorem ord_dom (μ : Wt n) : Antitone (ord μ) := Tuple.antitone_sortDesc μ
theorem ord_eq {μ : Wt n} (h : Antitone μ) : ord μ = μ :=
  Tuple.unique_antitone (Tuple.antitone_sortDesc μ) (σ := Tuple.sortDesc μ)
    (τ := Equiv.refl _) h
theorem ord_perm (μ : Wt n) (σ : Equiv.Perm (Fin n)) : ord (μ ∘ σ) = ord μ :=
  Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc
theorem ord_box {μ : Wt n} (h : Box a b μ) : Box a b (ord μ) := fun _ => h _
theorem box_ord {μ : Wt n} (h : Box a b (ord μ)) : Box a b μ := by
  intro i
  simpa [ord] using h ((Tuple.sortDesc μ).symm i)
theorem box_finite (n : ℕ) (a : ℤ) (b : ℕ) : Set.Finite {μ : Wt n | Box a b μ} := by
  let A := Set.Icc a (a + (b : ℤ))
  let : Fintype A := (Set.finite_Icc _ _).fintype
  refine (Set.finite_range (fun f : Fin n → A => fun i => (f i).val)).subset ?_
  exact fun μ h => ⟨fun i => ⟨μ i,h i⟩,rfl⟩

def idx (n : ℕ) (a : ℤ) (b : ℕ) := (box_finite n a b).toFinset.filter Antitone
theorem idx_mem {μ : Wt n} : μ ∈ idx n a b ↔ Box a b μ ∧ Antitone μ := by simp [idx]

def orb (μ ν : Wt n) : ℂ := if ord ν = μ then 1 else 0
theorem orb_sym (μ : Wt n) : Sym (orb μ) := fun σ ν => by simp [orb,ord_perm]
def pos (a : ℤ) (μ : Wt n) := univ.filter (fun i => a < μ i)
theorem pos_perm (a : ℤ) (μ : Wt n) (σ : Equiv.Perm (Fin n)) :
    pos a μ = (pos a (μ ∘ σ)).map σ.toEmbedding := by
  ext i
  simp [pos]
theorem step_eq (μ : Wt n) (h : Box a (b+1) μ) :
    Box a b (μ - column (pos a μ)) := by
  intro i
  have := h i
  simp only [Pi.sub_apply,column,pos,mem_filter,mem_univ,true_and]
  split <;> omega
theorem step_dom {μ : Wt n} (h : Antitone μ) (a : ℤ) :
    Antitone (μ - column (pos a μ)) := by
  intro i j hij
  have := h hij
  simp only [Pi.sub_apply,column,pos,mem_filter,mem_univ,true_and]
  split_ifs <;> omega

theorem vert_sym {c : Wt n → ℂ} (hs : Sym c) (r : ℕ) :
    Sym (fun μ => ∑ S ∈ (univ : Finset (Fin n)).powersetCard r, c (μ - column S)) := by
  intro σ μ
  dsimp only
  conv_rhs => rw [CS.subset_rename σ r (fun S => c (μ - column S))]
  apply sum_congr rfl
  intro S _
  rw [← hs σ (μ - column (S.map σ.toEmbedding))]
  congr 1
  funext i
  simp [column]

theorem strip {μ ν : Wt n} (hm : Box a (b+1) μ) (hd : Antitone μ)
    {S : Finset (Fin n)} (hs : S.card = (pos a μ).card)
    (he : ord (ν - column S) = μ - column (pos a μ)) :
    Box a (b+1) ν ∧ (ord ν = μ ∨ (pos a μ).card < (pos a ν).card) := by
  have hv : Box a b (ν - column S) := box_ord (by rw [he]; exact step_eq μ hm)
  have sub : S ⊆ pos a ν := by
    intro i hi
    have h := (hv i).1
    simp only [Pi.sub_apply,column,ite_eq_left hi] at h
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine ⟨fun i => ?_,?_⟩
  · have h := hv i
    simp only [Pi.sub_apply,column] at h
    split at h <;> omega
  by_cases hlt : (pos a μ).card < (pos a ν).card
  · exact Or.inr hlt
  left
  have e : S = pos a ν := eq_of_subset_of_card_le sub (by omega)
  subst S
  let σ := Tuple.sortDesc ν
  have em : Antitone ((ν - column (pos a ν)) ∘ σ) := by
    intro i j hij
    have h := ord_dom ν hij
    change ν (σ j) ≤ ν (σ i) at h
    simp only [Function.comp_apply,Pi.sub_apply,column,pos,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have em' : (ν - column (pos a ν)) ∘ σ = μ - column (pos a μ) :=
    (Tuple.unique_antitone em (ord_dom _)).trans he
  have hs' : pos a (ord ν) = pos a μ := by
    have hc := congrArg card (pos_perm a ν σ)
    rw [card_map] at hc
    have init {x : Wt n} (hx : Antitone x) (i : Fin n) :
        i ∈ pos a x ↔ i.val < (pos a x).card := by
      simp only [pos,mem_filter,mem_univ,true_and]
      exact (Tuple.lt_card_gt_iff_apply_gt_of_antitone hx).symm
    ext i
    rw [init (ord_dom _),init hd,← hs]
    exact (congrArg (i.val < ·) hc.symm).to_iff
  funext i
  have h := congrFun em' i
  have hi : σ i ∈ pos a ν ↔ i ∈ pos a μ := by
    rw [← hs']
    change σ i ∈ univ.filter (fun j => a < ν j) ↔ i ∈ univ.filter (fun j => a < ν (σ j))
    rw [mem_filter, mem_filter, and_iff_right (mem_univ _), and_iff_right (mem_univ _)]
  simp only [Function.comp_apply,Pi.sub_apply,column,hi] at h
  exact sub_left_inj.mp h

namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}
variable {f g : GroupOf n F → ℂ}

theorem sort_cell {g : GroupOf n F} {μ : Wt n} (h : g ∈ D.cell μ) :
    g ∈ D.cell (ord μ) := by
  obtain ⟨k,hk,l,hl,rfl⟩ := h
  let p := perm F (Tuple.sortDesc μ)
  have hp : p ∈ D.K n := perm_mem _
  refine ⟨k*p⁻¹,(D.K n).mul_mem hk ((D.K n).inv_mem hp),p*l,(D.K n).mul_mem hp hl,?_⟩
  rw [ord,D.t_perm]
  unfold p
  group

theorem step_band (hf : D.Good f) (hb : D.Bounded a b f) {r : ℕ} (hr : r ≤ n) :
    D.Bounded a (b+1) (D.CV f (D.T n r)) := by
  intro x hx
  rw [CV,cvsum hf] at hx
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨μ,hm,hbox,k,hk,l,hl,e⟩ := hb _ (left_ne_zero_of_mul hy)
  have h : l * (y.out⁻¹*x) ∈ D.cell (column (front n r)) := by
    apply D.char_ne.mp
    change D.T n r _ ≠ 0
    rw [((D.goodT hr).1 _ l hl).1]
    exact right_ne_zero_of_mul hy
  obtain ⟨S,_,v,hv⟩ := rep_cover D.hπ D.res h
  obtain ⟨w,hw,ew⟩ := shift (QuotientGroup.eq.mpr hv)
  have hs := block_sparse D.lift S v
  have hc := shear_mem (twist_sparse D.π μ hs)
    (twist_integral D.res.uniformizer hm hs (block_integral D.res.integral S v))
  refine ⟨ord (μ + column S),ord_dom _,ord_box ?_,D.sort_cell ?_⟩
  · intro i
    have := hbox i
    simp only [Pi.add_apply,column]
    split <;> omega
  · refine ⟨k * _,(D.K n).mul_mem hk hc,w,hw,?_⟩
    calc
      x = k * D.t μ * (l * (y.out⁻¹ * x)) := by rw [← mul_assoc, ← e, mul_inv_cancel_left]
      _ = _ := by
        rw [ew,rep,← mul_assoc, mul_assoc k, ← mul_assoc (D.t μ),t,torus_shear,
          mul_assoc (shear _),torus_add,← mul_assoc]

end LocalData
end LSGL
end

/-! ## Stability of simultaneous eigenrelations -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL
namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}
variable {f g : GroupOf n F → ℂ}

variable {a : ℤ} {b : ℕ}

def Eig (z : Param n) (W f : GroupOf n F → ℂ) :=
  ∀ x, D.act f W x = D.ev f z * W x

def MinEig (z : Param n) (W : GroupOf n F → ℂ) :=
  D.Right W ∧ ∀ r, 1 ≤ r → r ≤ n → ∀ x, D.act (D.T n r) W x = eigval D.Q z r * W x

def Ad (a : ℤ) (b : ℕ) (f : GroupOf n F → ℂ) : Prop :=
  D.Good f ∧ D.Bounded a b f ∧ Sym (D.sc f) ∧
    ∀ z W, D.MinEig z W → D.Eig z W f

theorem addGood (hf : D.Good f) (hg : D.Good g) : D.Good (f+g) := by
  refine ⟨?_, (hf.2.union hg.2).subset (Function.support_add _ _)⟩
  intro x k hk
  simp only [Pi.add_apply,(hf.1 x k hk).1,(hf.1 x k hk).2,(hg.1 x k hk).1,(hg.1 x k hk).2,and_self]

theorem ad_add (hf : D.Ad a b f) (hg : D.Ad a b g) : D.Ad a b (f+g) := by
  refine ⟨D.addGood hf.1 hg.1, ?_, ?_, ?_⟩
  · intro x h
    by_cases e : f x = 0
    · exact hg.2.1 x (by simpa [e] using h)
    exact hf.2.1 x e
  · intro σ μ
    have e (ν : Wt n) : D.sc (f+g) ν = D.sc f ν + D.sc g ν := by rw [sc,push,addTotal hf.1 hg.1];rfl
    rw [e,e,hf.2.2.1,hg.2.2.1]
  · intro z W hW x
    rw [act,addTotal hf.1 hg.1,ev,push,addTotal hf.1 hg.1,add_mul]
    exact congrArg₂ (·+·) (hf.2.2.2 z W hW x) (hg.2.2.2 z W hW x)

theorem ad_scale (hf : D.Ad a b f) (c : ℂ) : D.Ad a b (c • f) := by
  refine ⟨⟨?_,hf.1.2.subset ?_⟩, fun x h => hf.2.1 x (right_ne_zero_of_mul h), ?_, ?_⟩
  · intro x k hk
    simp only [Pi.smul_apply,(hf.1.1 x k hk).1,(hf.1.1 x k hk).2,and_self]
  · exact fun _ h => right_ne_zero_of_mul h
  · intro σ μ
    have e (ν : Wt n) : D.sc (c • f) ν = c * D.sc f ν := by simp only [sc,push,scaleTotal hf.1 c, smul_eq_mul]
    rw [e,e,hf.2.2.1]
  · intro z W hW x
    have e : D.act (c • f) W x = c * D.act f W x := by simp only [act,scaleTotal hf.1 c, smul_eq_mul]
    have e' : D.ev (c • f) z = c * D.ev f z := by simp only [ev,push,scaleTotal hf.1 c, smul_eq_mul]
    rw [e,e',hf.2.2.2 z W hW,mul_assoc]

theorem ad_sum {I : Type} (s : Finset I) (w : I → GroupOf n F → ℂ)
    (h : ∀ i ∈ s, D.Ad a b (w i)) :
    D.Ad a b (∑ i ∈ s, w i) ∧ ∀ μ, D.sc (∑ i ∈ s, w i) μ = ∑ i ∈ s, D.sc (w i) μ := by
  induction s using Finset.induction_on with
  | empty =>
    have z (W : GroupOf n F → ℂ) : total (D.K n) 0 W = 0 := by simp [total]
    have sc0 (μ : Wt n) : D.sc 0 μ = 0 := by rw [sc,push,z]
    simp only [sum_empty]
    exact ⟨⟨⟨by simp,by simp⟩,fun x hx => (hx rfl).elim,
      fun σ μ => by rw [sc0,sc0],fun z' W hW x => by rw [act,z,ev,push,z,zero_mul]⟩,sc0⟩
  | @insert i s hi ih =>
    obtain ⟨hs,he⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hi' := h i (mem_insert_self _ _)
    rw [sum_insert hi]
    refine ⟨D.ad_add hi' hs,fun μ => ?_⟩
    rw [sum_insert hi,← he]
    rw [sc,push,addTotal hi'.1 hs.1];rfl

theorem ad_step (hf : D.Ad a b f) {r : ℕ} (hp : 1 ≤ r) (hr : r ≤ n) :
    D.Ad a (b+1) (D.CV f (D.T n r)) := by
  refine ⟨cvbi hf.1 (D.goodT hr), D.step_band hf.1 hf.2.1 hr, ?_, ?_⟩
  · intro σ μ
    rw [D.scT hf.1 hr, D.scT hf.1 hr]
    exact congrArg (D.Q ^ (r*(n-r)) * ·) (vert_sym hf.2.2.1 r σ μ)
  · intro z W hW x
    rw [D.compose hf.1 (D.goodT hr) hW.1, D.ev_mul hf.1 (D.goodT hr),D.evT hr,
      mul_right_comm, ← hf.2.2.2 z W hW x]
    simp only [act,basic hf.1,smul_eq_mul,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have h := hW.2 r hp hr
    unfold act at h
    rw [h]
    ring

theorem actZ (a : ℤ) {W : GroupOf n F → ℂ} (h : D.Right W) (x : GroupOf n F) :
    D.act (D.Z n a) W x = W (x * D.t (fun _ => a)) :=
  D.totalZ a _ (fun g k hk => by rw [← mul_assoc,h _ _ hk])

theorem central_eig (hn : 1 ≤ n) (z : Param n) (W : GroupOf n F → ℂ) (h : D.MinEig z W)
    (x : GroupOf n F) (a : ℤ) :
    W (x * D.t (fun _ => a)) = mon z (fun _ => a) * W x := by
  have ht : D.T n n = D.Z n 1 := by
    unfold T Z
    congr 1
    funext i
    simp [column,front]
  let d := mon z (fun _ => 1)
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (z i).ne_zero)
  have step (j : ℤ) : W (x * D.t (fun _ => j+1)) = d * W (x * D.t (fun _ => j)) := by
    have he := h.2 n hn le_rfl (x * D.t (fun _ => j))
    rw [← D.evT le_rfl, ht,D.actZ _ h.1,ev,D.pushZ,mul_assoc,t,t,torus_add] at he
    exact he
  have em (j : ℤ) : mon z (fun _ => j+1) = d * mon z (fun _ => j) :=
    (mon_add z (fun _ => j) (fun _ => 1)).trans (mul_comm _ _)
  induction a using Int.induction_on with
  | zero =>
    change W (x * torus D.hπ (0 : Wt n)) = _
    rw [torus_zero,mul_one]
    simp [mon]
  | succ i ih => rw [step,ih,em,mul_assoc]
  | pred i ih =>
    apply mul_left_cancel₀ hd
    rw [← step,← mul_assoc,← em,sub_add_cancel,ih]

theorem ad_Z (hn : 1 ≤ n) (a : ℤ) (b : ℕ) :
    D.Ad a b (D.Z n a) ∧ D.sc (D.Z n a) = orb (fun _ => a) := by
  have he : D.sc (D.Z n a) = orb (fun _ => a) := by
    funext μ
    have e : ord μ = (fun _ => a) ↔ (fun _ => a) = μ := by
      constructor
      · intro h
        funext i
        simpa [ord] using (congrFun h ((Tuple.sortDesc μ).symm i)).symm
      · rintro rfl; rfl
    simp only [sc,D.pushZ,orb,e]
  refine ⟨⟨D.goodZ _ _,?_,he.symm ▸ orb_sym _,?_⟩,he⟩
  · exact fun x hx => ⟨fun _ => a, fun _ _ _ => le_rfl,fun _ => by simp,D.char_ne.mp hx⟩
  · intro z W h x
    rw [D.actZ _ h.1,ev,D.pushZ]
    exact D.central_eig hn z W h x a

end LocalData

end LSGL
end

/-! ## Triangular construction of symmetric orbit preimages -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL
namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}
variable {f g : GroupOf n F → ℂ}

variable {a : ℤ} {b : ℕ}
def Lift (a : ℤ) (b : ℕ) (c : Wt n → ℂ) := ∃ f, D.Ad a b f ∧ D.sc f = c

theorem lift_of_orbs {c : Wt n → ℂ} (hs : Sym c)
    (hb : ∀ μ, c μ ≠ 0 → Box a b μ)
    (h : ∀ μ, Box a b μ → Antitone μ → c μ ≠ 0 → D.Lift a b (orb μ)) :
    D.Lift a b c := by
  let A := (idx n a b).filter (fun μ => c μ ≠ 0)
  have e (μ : Wt n) (hm : μ ∈ A) : ∃ f, D.Ad a b f ∧ D.sc f = orb μ := by
    obtain ⟨hi,hc⟩ := mem_filter.mp hm
    exact h μ (idx_mem.mp hi).1 (idx_mem.mp hi).2 hc
  choose! v hv he using e
  obtain ⟨ha,eq⟩ := D.ad_sum A (fun μ => c μ • v μ) (fun μ hm => D.ad_scale (hv μ hm) _)
  refine ⟨_,ha,?_⟩
  funext ν
  rw [eq]
  by_cases hc : c ν = 0
  · rw [hc]
    apply sum_eq_zero
    intro μ hm
    have hd : ord ν ≠ μ := by
      rintro rfl
      exact (mem_filter.mp hm).2 ((hs _ _).trans hc)
    have eq' : D.sc (c μ • v μ) ν = c μ * D.sc (v μ) ν := by
      simp only [sc,push,scaleTotal (hv _ hm).1,smul_eq_mul]
    rw [eq',he _ hm,orb,ite_eq_right hd,mul_zero]
  · have ho : c (ord ν) = c ν := hs _ _
    have hi : ord ν ∈ A := mem_filter.mpr ⟨idx_mem.mpr ⟨ord_box (hb ν hc),ord_dom ν⟩,by rwa [ho]⟩
    rw [sum_eq_single_of_mem (ord ν) hi]
    · have eq' : D.sc (c (ord ν) • v (ord ν)) ν = c (ord ν) * D.sc (v (ord ν)) ν := by
        simp only [sc,push,scaleTotal (hv _ hi).1,smul_eq_mul]
      rw [eq',he _ hi,ho,orb,ite_eq_left rfl,mul_one]
    intro μ hm hne
    have eq' : D.sc (c μ • v μ) ν = c μ * D.sc (v μ) ν := by
      simp only [sc,push,scaleTotal (hv _ hm).1,smul_eq_mul]
    rw [eq', he _ hm, orb, ite_eq_right (Ne.symm hne),mul_zero]

theorem lift_orb (hn : 1 ≤ n) {μ : Wt n} (hbox : Box a b μ) (hd : Antitone μ) :
    D.Lift a b (orb μ) := by
  induction b generalizing μ with
  | zero =>
    have e : μ = fun _ => a := by funext i; have := hbox i; omega
    rw [e]
    exact ⟨_,D.ad_Z hn a 0⟩
  | succ b ih =>
    generalize hd' : n - (pos a μ).card = d
    induction d using Nat.strong_induction_on generalizing μ with
    | ind d step =>
      by_cases hp : (pos a μ).card = 0
      · have e : μ = fun _ => a := by
          funext i
          have := hbox i
          have he : ¬ a < μ i := fun h => (card_pos.mpr
            (show (pos a μ).Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)).ne' hp
          omega
        rw [e]
        exact ⟨_,D.ad_Z hn a (b+1)⟩
      let r := (pos a μ).card
      have hr : r ≤ n := by simpa [r] using card_le_univ (pos a μ)
      obtain ⟨f,hf,ef⟩ := ih (step_eq μ hbox) (step_dom hd a)
      let g := D.CV f (D.T n r)
      have hg : D.Ad a (b+1) g := D.ad_step hf (Nat.pos_of_ne_zero hp) hr
      have eq (ν) : D.sc g ν = D.Q ^ (r*(n-r)) *
          ∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
            orb (μ - column (pos a μ)) (ν - column S) := by
        unfold g
        rw [D.scT hf.1 hr,ef]
      have hnz : D.sc g μ ≠ 0 := by
        rw [eq]
        apply mul_ne_zero (pow_ne_zero _ D.nz)
        let A := (univ : Finset (Fin n)).powersetCard r
        let B := A.filter fun S => ord (μ - column S) = μ - column (pos a μ)
        have hm : pos a μ ∈ B := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩, ord_eq (step_dom hd a)⟩
        change (∑ S ∈ A, if ord (μ - column S) = μ - column (pos a μ) then (1 : ℂ) else 0) ≠ 0
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨_,hm⟩).ne'
      let c := fun ν => D.sc g ν - D.sc g μ * orb μ ν
      have hs : Sym c := fun σ ν => by simp only [c,hg.2.2.1 σ ν,orb_sym μ σ ν]
      have aux (ν) (hc : c ν ≠ 0) : Box a (b+1) ν ∧ (pos a μ).card < (pos a ν).card := by
        have he : ord ν ≠ μ := by
          intro h
          have hh : D.sc g ν = D.sc g μ := h ▸ (hg.2.2.1 (Tuple.sortDesc ν) ν).symm
          exact hc (by simp [c,orb,h,hh])
        have hg' : D.sc g ν ≠ 0 := by simpa [c,orb,he] using hc
        rw [eq] at hg'
        obtain ⟨S,hS,hh⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hg')
        have ht := strip (ν := ν) hbox hd (mem_powersetCard.mp hS).2 (by simpa [orb] using hh)
        exact ⟨ht.1,ht.2.resolve_left he⟩
      obtain ⟨v,hv,ev⟩ := D.lift_of_orbs hs (fun ν hc => (aux ν hc).1)
        (fun ν hb hdν hc => step (n - (pos a ν).card) (by
          have := (aux ν hc).2
          have hh : (pos a ν).card ≤ n := by simpa using card_le_univ (pos a ν)
          omega) hb hdν rfl)
      have h := D.ad_add hg (D.ad_scale hv (-1))
      refine ⟨_,D.ad_scale h (D.sc g μ)⁻¹,?_⟩
      funext ν
      have h₁ : D.sc ((D.sc g μ)⁻¹ • (g + (-1 : ℂ) • v)) ν =
          (D.sc g μ)⁻¹ * (D.sc g ν + (-1 : ℂ) * D.sc v ν) := by
        simp only [sc,push,scaleTotal h.1,addTotal hg.1 (D.ad_scale hv (-1)).1,
          scaleTotal hv.1,smul_eq_mul]
      rw [h₁,ev]
      dsimp only [c]
      field_simp
      ring

end LocalData

end LSGL
end

/-! ## Finite-dimensional reconstruction on each interval -/

noncomputable section
open scoped Classical
open Finset LanglandsAutomorphic.GodementJacquetCS LanglandsAutomorphic.GodementJacquetCS.Whittaker SatakeGen
namespace LSGL
namespace LocalData
variable {F : Type} [Field F] (D : LocalData F) {n : ℕ}
variable {f g : GroupOf n F → ℂ}

variable {a : ℤ} {b : ℕ}

def Bivar (f : GroupOf n F → ℂ) := ∀ k ∈ D.K n, ∀ l ∈ D.K n, ∀ x, f (k*x*l) = f x

theorem good_bi (hf : D.Good f) : D.Bivar f := by
  intro k hk l hl x
  rw [(hf.1 _ l hl).2,(hf.1 _ k hk).1]

theorem bivar_cell (hf : D.Bivar f) {x : GroupOf n F} {μ : Wt n} (hx : x ∈ D.cell μ) :
    f x = f (D.t μ) := by
  obtain ⟨k,hk,l,hl,rfl⟩ := hx
  exact hf _ hk _ hl _

abbrev Coords (n : ℕ) (a : ℤ) (b : ℕ) := ↥(idx n a b) → ℂ

theorem reconstruction (hn : 1 ≤ n) (a : ℤ) (b : ℕ) :
    ∃ L : Coords n a b → GroupOf n F → ℂ,
      (∀ u, D.Ad a b (L u)) ∧ (∀ u (i : ↥(idx n a b)), D.sc (L u) i.val = u i) ∧
      ∀ f, D.Bivar f → D.Bounded a b f → ∃ u, L u = f := by
  let I := ↥(idx n a b)
  have hv (i : I) : ∃ f, D.Ad a b f ∧ D.sc f = orb i.val :=
    D.lift_orb hn (idx_mem.mp i.property).1 (idx_mem.mp i.property).2
  choose v ha he using hv
  let L (u : I → ℂ) := ∑ i : I, u i • v i
  have H (u : I → ℂ) : D.Ad a b (L u) ∧ ∀ i : I, D.sc (L u) i.val = u i := by
    obtain ⟨h₁,h₂⟩ := D.ad_sum univ (fun i : I => u i • v i) (fun i _ => D.ad_scale (ha i) _)
    refine ⟨h₁, fun i => ?_⟩
    have eq (j : I) : D.sc (u j • v j) i.val = u j * orb j.val i.val := by
      rw [← he]
      simp only [sc,push,scaleTotal (ha j).1,smul_eq_mul]
    unfold L
    rw [h₂,sum_eq_single i,eq,orb,ord_eq (idx_mem.mp i.property).2,ite_eq_left rfl,mul_one]
    · intro j _ hj
      rw [eq,orb,ord_eq (idx_mem.mp i.property).2,ite_eq_right (fun e => hj (Subtype.ext e.symm)),mul_zero]
    · simp
  let M : (I → ℂ) →ₗ[ℂ] (I → ℂ) := {
    toFun := fun u i => L u (D.t i.val)
    map_add' := by intro u w; funext i; simp [L,add_mul,sum_add_distrib]
    map_smul' := by intro c u; funext i; simp [L,Finset.mul_sum,mul_assoc] }
  have unique {f g : GroupOf n F → ℂ} (hf : D.Bivar f) (hb : D.Bounded a b f)
      (hg : D.Bivar g) (hc : D.Bounded a b g)
      (eq : ∀ i : I, f (D.t i.val) = g (D.t i.val)) : f = g := by
    funext x
    by_cases hn' : f x = 0 ∧ g x = 0
    · exact hn'.1.trans hn'.2.symm
    have hx : ∃ μ, Antitone μ ∧ Box a b μ ∧ x ∈ D.cell μ := by
      by_cases h : f x = 0
      · exact hc _ (fun h' => hn' ⟨h,h'⟩)
      exact hb _ h
    obtain ⟨μ,hm,hi,he'⟩ := hx
    rw [D.bivar_cell hf he',D.bivar_cell hg he']
    exact eq ⟨μ,idx_mem.mpr ⟨hi,hm⟩⟩
  have hi : Function.Injective M := by
    intro u w heq
    have e : L u = L w := unique (D.good_bi (H u).1.1) (H u).1.2.1
      (D.good_bi (H w).1.1) (H w).1.2.1 (congrFun heq)
    funext i
    rw [← (H u).2 i,← (H w).2 i,e]
  refine ⟨L,fun u => (H u).1,fun u => (H u).2,?_⟩
  intro f hf hb
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective hi (fun i => f (D.t i.val))
  exact ⟨u,unique (D.good_bi (H u).1.1) (H u).1.2.1 hf hb (congrFun hu)⟩

theorem bounded_set {S : Set (Wt n)} (hs : S.Finite) : ∃ a b, ∀ μ ∈ S, Box a b μ := by
  have ht := hs.biUnion (fun μ _ => Set.finite_range μ)
  obtain ⟨l,hl⟩ := ht.bddBelow
  obtain ⟨u,hu⟩ := ht.bddAbove
  refine ⟨l,(u-l).toNat,fun μ hμ i => ?_⟩
  have hi : μ i ∈ ⋃ ν ∈ S, Set.range ν := Set.mem_iUnion₂.mpr ⟨μ,hμ,i,rfl⟩
  exact ⟨hl hi,by have := hu hi; omega⟩

def HC (f : GroupOf n F → ℂ) := D.Bivar f ∧
  ∃ S : Finset (Wt n), ∀ g, f g ≠ 0 → ∃ μ ∈ S, Antitone μ ∧ g ∈ D.cell μ

theorem HC_bd (hf : D.HC f) : ∃ a b, D.Bounded a b f := by
  obtain ⟨S,hS⟩ := hf.2
  obtain ⟨a,b,h⟩ := bounded_set S.finite_toSet
  refine ⟨a,b,fun x hx => ?_⟩
  obtain ⟨μ,hm,hd,he⟩ := hS x hx
  exact ⟨μ,hd,h μ hm,he⟩

theorem ad_HC (hf : D.Ad a b f) : D.HC f := by
  refine ⟨D.good_bi hf.1,idx n a b,fun x hx => ?_⟩
  obtain ⟨μ,hd,hb,he⟩ := hf.2.1 x hx
  exact ⟨μ,idx_mem.mpr ⟨hb,hd⟩,hd,he⟩

theorem HC_ad (hn : 1 ≤ n) (hf : D.HC f) : ∃ a b, D.Ad a b f := by
  obtain ⟨a,b,hb⟩ := D.HC_bd hf
  obtain ⟨L,h,_,sol⟩ := D.reconstruction hn a b
  obtain ⟨u,rfl⟩ := sol f hf.1 hb
  exact ⟨a,b,h u⟩

theorem good_HC (hf : D.Good f) : D.HC f := by
  let c := fun x : GroupOf n F => (D.cartan x).choose
  refine ⟨D.good_bi hf,(supp (D.K n) f hf).image (fun x => c x.out),fun x hx => ?_⟩
  have he := qr (q (D.K n) x)
  obtain ⟨k,hk,e⟩ := shift he
  obtain ⟨hm,u,hu,v,hv,h⟩ := (D.cartan (q (D.K n) x).out).choose_spec.1
  refine ⟨_,mem_image_of_mem _ ((mem hf x).mpr hx), hm,u,hu,v*k,(D.K n).mul_mem hv hk,?_⟩
  exact e.trans ((congrArg (· * k) h).trans (mul_assoc _ _ _))

theorem sc_inj (hn : 1 ≤ n) (hf : D.HC f) (hg : D.HC g) (e : D.sc f = D.sc g) : f = g := by
  obtain ⟨S,hS⟩ := hf.2
  obtain ⟨T,hT⟩ := hg.2
  obtain ⟨a,b,h⟩ := bounded_set (S ∪ T).finite_toSet
  obtain ⟨L,_,he,sol⟩ := D.reconstruction hn a b
  obtain ⟨u,rfl⟩ := sol f hf.1 (by
    intro x hx
    obtain ⟨μ,hm,hd,he⟩ := hS x hx
    exact ⟨μ,hd,h μ (mem_union_left _ hm),he⟩)
  obtain ⟨v,rfl⟩ := sol g hg.1 (by
    intro x hx
    obtain ⟨μ,hm,hd,he⟩ := hT x hx
    exact ⟨μ,hd,h μ (mem_union_right _ hm),he⟩)
  exact congrArg L (funext fun i => by rw [← he u i, ← he v i,e])

theorem sc_bij (hn : 1 ≤ n) (c : Wt n → ℂ) (hf : (Function.support c).Finite) (hs : Sym c) :
    ∃! f, D.HC f ∧ ∀ μ, D.sc f μ = c μ := by
  obtain ⟨a,b,h⟩ := bounded_set hf
  obtain ⟨f,hf,he⟩ := D.lift_of_orbs hs h (fun μ hm hd _ => D.lift_orb hn hm hd)
  exact ⟨_,⟨D.ad_HC hf,congrFun he⟩,fun g hg => D.sc_inj hn hg.1 (D.ad_HC hf) ((funext hg.2).trans he.symm)⟩

theorem cell_fin (hn : 1 ≤ n) (μ : Wt n) :
    Set.Finite {x : GroupOf n F ⧸ D.K n | ∃ k ∈ D.K n, ∃ l ∈ D.K n,
      x = QuotientGroup.mk (k * D.t μ * l)} := by
  have h : D.HC (D.charFn μ) := by
    have eq (k l x : GroupOf n F) (hk : k ∈ D.K n) (hl : l ∈ D.K n) :
        k*x*l ∈ D.cell μ ↔ x ∈ D.cell μ := by
      constructor
      · rintro ⟨a,ha,b,hb,he⟩
        refine ⟨k⁻¹*a,(D.K n).mul_mem ((D.K n).inv_mem hk) ha,b*l⁻¹,
          (D.K n).mul_mem hb ((D.K n).inv_mem hl),?_⟩
        calc
          x = k⁻¹*(k*x*l)*l⁻¹ := by group
          _ = _ := by rw [he];group
      · rintro ⟨a,ha,b,hb,rfl⟩
        exact ⟨k*a,(D.K n).mul_mem hk ha,b*l,(D.K n).mul_mem hb hl,by group⟩
    exact ⟨fun k hk l hl x => by simp only [charFn,eq k l x hk hl],
      {ord μ}, fun x hx => ⟨_,mem_singleton_self _,ord_dom _,D.sort_cell (D.char_ne.mp hx)⟩⟩
  obtain ⟨_,_,ha⟩ := D.HC_ad hn h
  apply ha.1.2.subset
  rintro _ ⟨k,hk,l,hl,rfl⟩
  change D.charFn μ (q _ (k*D.t μ*l)).out ≠ 0
  rw [same ha.1 (qr _)]
  exact D.char_ne.mpr ⟨k,hk,l,hl,rfl⟩

end LocalData

end LSGL
end
