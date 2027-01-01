import Mathlib
import Conjectures.LanglandsBridges.V4GeometricNormalPSubgroups.Geometry

section
noncomputable section
namespace NPGroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG NPHypFib
variable {k : Type} [Field k] {n : ℕ} {G U : Set (M k n)}
variable {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def unitSub (hu : GroupData U) : Subgroup (M k n)ˣ where
  carrier := {x | x.val ∈ U}
  one_mem' := hu.one
  mul_mem' := fun ha hb => (hu.group _ ha).2.2 _ hb
  inv_mem' := by
    intro x hx
    have e : x.val⁻¹ = x.inv := Matrix.inv_eq_right_inv x.val_inv
    change x.inv ∈ U
    rw [← e]
    exact (hu.group _ hx).2.1

theorem unitSub_p (p : ℕ) (hu : GroupData U) (hup : ∀ u ∈ U, ∃ r : ℕ, u^(p^r) = 1)
    (d : (↥(unitSub hu))ᵐᵒᵖ) : ∃ r : ℕ, d^(p^r) = 1 := by
  obtain ⟨r,hr⟩ := hup d.unop.val.val d.unop.property
  refine ⟨r,?_⟩
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_pow,MulOpposite.unop_one]
  apply Subtype.ext
  apply Units.ext
  change ((((d.unop ^ (p^r) : ↥(unitSub hu)) : (M k n)ˣ) : M k n)) = 1
  rw [Subgroup.coe_pow,Units.val_pow_eq_pow_val]
  exact hr

theorem nil_action (p : ℕ) [Fact p.Prime] [CharP k p] {D : Type} [Group D]
    (σ : D →* Module.End k V) [Nontrivial V] (d : D) (hd : ∃ r : ℕ, d^(p^r) = 1) :
    IsNilpotent (σ d - 1) := by
  have : CharP (Module.End k V) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k V)).injective p
  obtain ⟨r,hr⟩ := hd
  refine ⟨p^r,?_⟩
  rw [sub_pow_char_pow_of_commute p r (Commute.one_right (σ d)),← map_pow,hr,map_one,
    one_pow,sub_self]

def supportedDual (L : Module.End k V) : Submodule k (V →ₗ[k] k) :=
  ⟨⟨⟨{f | ∀ v, f (L v) = f v}, by
    intro f g hf hg v
    exact congrArg₂ (· + ·) (hf v) (hg v)⟩, fun _ => rfl⟩, by
    intro c f hf v
    exact congrArg (fun x : k => c • x) (hf v)⟩

theorem supported_nontrivial (L : Module.End k V) (hn : L ≠ 0) (hi : L*L = L) :
    Nontrivial (supportedDual L) := by
  obtain ⟨v,hv⟩ : ∃ v : V, L v ≠ 0 := by
    by_contra! hz
    exact hn (LinearMap.ext hz)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hv
  have hmem : f.comp L ∈ supportedDual L := by
    intro x
    exact congrArg f (DFunLike.congr_fun hi x)
  refine ⟨⟨⟨f.comp L,hmem⟩,0,?_⟩⟩
  intro he
  exact hf (congrArg (fun g : supportedDual L => g.val v) he)

theorem dual_action (hu : GroupData U) (hs : U ⊆ G) (ρ : Rep G V) (L : Module.End k V)
    (hc : ∀ u ∈ U, Commute L (ρ.act u)) :
    ∃ σ : (↥(unitSub hu))ᵐᵒᵖ →* Module.End k (supportedDual L),
    ∀ (d : (↥(unitSub hu))ᵐᵒᵖ) (f : supportedDual L) (v : V),
      (σ d f).val v = f.val (ρ.act d.unop.val.val v) := by
  let D := (↥(unitSub hu))ᵐᵒᵖ
  let X (d : D) := ρ.act d.unop.val.val
  have hX (d : D) : ∀ f ∈ supportedDual L, (X d).dualMap f ∈ supportedDual L := by
    intro f hf v
    have he : X d (L v) = L (X d v) :=
      DFunLike.congr_fun (hc _ d.unop.property).eq.symm v
    exact (congrArg f he).trans (hf _)
  let A (d : D) : Module.End k (supportedDual L) := (X d).dualMap.restrict (hX d)
  have ho : A 1 = 1 := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change f.val (ρ.act 1 v) = f.val v
    rw [ρ.one] <;> rfl
  have hm (d e : D) : A (d*e) = A d * A e := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change f.val (ρ.act (e.unop.val.val * d.unop.val.val) v) =
      f.val (ρ.act e.unop.val.val (ρ.act d.unop.val.val v))
    rw [ρ.mul _ (hs e.unop.property) _ (hs d.unop.property)] <;> rfl
  exact ⟨{toFun := A, map_one' := ho, map_mul' := hm},fun _ _ _ => rfl⟩

theorem covector_from_fixed
    (common : ∀ {D W : Type} [Group D] [AddCommGroup W] [Module k W]
      [FiniteDimensional k W] [Nontrivial W] (σ : D →* Module.End k W),
      (∀ d, IsNilpotent (σ d - 1)) → ∃ x : W, x ≠ 0 ∧ ∀ d, σ d x = x)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hu : GroupData U) (hs : U ⊆ G)
    (hup : ∀ u ∈ U, ∃ r : ℕ, u^(p^r) = 1) (ρ : Rep G V)
    (L : Module.End k V) (hn : L ≠ 0) (hi : L*L = L) (hc : ∀ u ∈ U, Commute L (ρ.act u)) :
    ∃ f : V →ₗ[k] k, f ≠ 0 ∧ (∀ v, f (L v) = f v) ∧
      (∀ u ∈ U, ∀ v, f (ρ.act u v) = f v) := by
  have : Nontrivial (supportedDual L) := supported_nontrivial L hn hi
  obtain ⟨σ,hσ⟩ := dual_action hu hs ρ L hc
  have hnil := fun d : (↥(unitSub hu))ᵐᵒᵖ =>
    nil_action (k:=k) (V:=↥(supportedDual L)) (D:=(↥(unitSub hu))ᵐᵒᵖ)
      p σ d (unitSub_p p hu hup d)
  obtain ⟨f,hf,hfix⟩ := common (D:=(↥(unitSub hu))ᵐᵒᵖ) (W:=↥(supportedDual L)) σ hnil
  refine ⟨f.val,fun hz => hf (Subtype.ext hz),f.property,?_⟩
  intro u hU v
  let a := (hu.group u hU).1.unit
  let d : (↥(unitSub hu))ᵐᵒᵖ := MulOpposite.op (⟨a,hU⟩ : ↥(unitSub hu))
  have he := hσ d f v
  rw [hfix d] at he
  exact he.symm

theorem projected_covector (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    (_h : GroupData G) (hu : GroupData U) (hs : U ⊆ G)
    (hup : ∀ u ∈ U, ∃ r : ℕ, u^(p^r) = 1) (ρ : Rep G V)
    (L : Module.End k V) (hn : L ≠ 0) (hi : L*L = L) (hc : ∀ u ∈ U, Commute L (ρ.act u)) :
    ∃ f : V →ₗ[k] k, f ≠ 0 ∧ (∀ v, f (L v) = f v) ∧
      (∀ u ∈ U, ∀ v, f (ρ.act u v) = f v) := by
  refine covector_from_fixed ?_ p hu hs hup ρ L hn hi hc
  intro D W _ _ _ _ _ σ hnil
  exact Liuxiv.UnipotentRadicalCriterion.common_fixed_vector σ hnil

end NPGroupRoute
end
end

section
noncomputable section
namespace NPHypFib.ConeWeights
open Polynomial

variable {k : Type} [Field k] {ι : Type}
variable {V : Type} [AddCommGroup V] [Module k V]

/-- Evaluation at zero of a polynomial extension of a function on units. -/
def NPAtZero (f : kˣ → k) (x : k) : Prop :=
  ∃ p : k[X], (∀ t : kˣ, p.eval (t : k) = f t) ∧ p.eval 0 = x

namespace NPAtZero
variable {f g : kˣ → k} {x y : k}

theorem const (a : k) : NPAtZero (fun _ => a) a :=
  ⟨C a,fun _ => eval_C,eval_C⟩

theorem add (hf : NPAtZero f x) (hg : NPAtZero g y) :
    NPAtZero (fun t => f t + g t) (x+y) := by
  obtain ⟨p,hp,hx⟩ := hf
  obtain ⟨q,hq,hy⟩ := hg
  exact ⟨p+q,fun t => by rw [eval_add,hp,hq],by rw [eval_add,hx,hy]⟩

theorem mul (hf : NPAtZero f x) (hg : NPAtZero g y) :
    NPAtZero (fun t => f t * g t) (x*y) := by
  obtain ⟨p,hp,hx⟩ := hf
  obtain ⟨q,hq,hy⟩ := hg
  exact ⟨p*q,fun t => by rw [eval_mul,hp,hq],by rw [eval_mul,hx,hy]⟩

theorem sum (s : Finset ι) {F : ι → kˣ → k} {a : ι → k}
    (h : ∀ i, NPAtZero (F i) (a i)) :
    NPAtZero (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (0:k))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem shift (hf : NPAtZero f x) (s : kˣ) : NPAtZero (fun t => f (s*t)) x := by
  obtain ⟨p,hp,hx⟩ := hf
  refine ⟨p.comp (C (s : k) * X),fun t => ?_,?_⟩
  · rw [eval_comp,eval_mul,eval_C,eval_X,← Units.val_mul,hp]
  · rw [eval_comp,eval_mul,eval_C,eval_X,mul_zero,hx]

theorem unique [Infinite k] (hf : NPAtZero f x) (hg : NPAtZero g y)
    (he : ∀ t, f t = g t) : x = y := by
  obtain ⟨p,hp,hx⟩ := hf
  obtain ⟨q,hq,hy⟩ := hg
  have h : p - q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton (0:k)) |>.mono
    intro z hz
    let t := Units.mk0 z (show z ≠ 0 from hz.2)
    change (p-q).eval (t : k) = 0
    rw [eval_sub,hp,hq,he,sub_self]
  rw [← hx,← hy,sub_eq_zero.mp h]

theorem mv_eval {F : kˣ → ι → k} {a : ι → k}
    (h : ∀ i, NPAtZero (fun t => F t i) (a i)) (p : MvPolynomial ι k) :
    NPAtZero (fun t => MvPolynomial.eval (F t) p) (MvPolynomial.eval a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact const c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (h i)

end NPAtZero

def NPVecZero (f : kˣ → V) (v : V) : Prop :=
  ∀ l : V →ₗ[k] k, NPAtZero (fun t => l (f t)) (l v)

namespace NPVecZero
variable {f g : kˣ → V} {v y : V}

theorem of_coords [Fintype ι] (b : Module.Basis ι k V)
    (hc : ∀ i, NPAtZero (fun t => b.coord i (f t)) (b.coord i v)) : NPVecZero f v := by
  intro l
  have h (z : V) : l z = ∑ i, b.coord i z * l (b i) := by
    have he := congrArg l (b.sum_repr z)
    rw [map_sum] at he
    simpa only [map_smul,smul_eq_mul,Module.Basis.coord_apply] using he.symm
  rw [show (fun t => l (f t)) = (fun t => ∑ i, b.coord i (f t) * l (b i)) from
    funext (fun t => h (f t)),h v]
  exact NPAtZero.sum Finset.univ (fun i => (hc i).mul (NPAtZero.const (l (b i))))

theorem unique [Infinite k] (b : Module.Basis ι k V)
    (hf : NPVecZero f v) (hg : NPVecZero g y) (he : ∀ t, f t = g t) : v = y := by
  apply b.repr.injective
  ext i
  exact (hf (b.coord i)).unique (hg (b.coord i)) (fun t => congrArg (b.coord i) (he t))

theorem shift (hf : NPVecZero f v) (s : kˣ) : NPVecZero (fun t => f (s*t)) v :=
  fun l => (hf l).shift s

theorem map (hf : NPVecZero f v) (A : Module.End k V) :
    NPVecZero (fun t => A (f t)) (A v) :=
  fun l => hf (l.comp A)

theorem const (v : V) : NPVecZero (fun _ : kˣ => v) v :=
  fun l => NPAtZero.const (l v)

theorem smul (hf : NPVecZero f v) (c : k) : NPVecZero (fun t => c • f t) (c • v) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact (NPAtZero.const c).mul (hf l)

theorem sum (s : Finset ι) {F : ι → kˣ → V} {a : ι → V}
    (h : ∀ i, NPVecZero (F i) (a i)) :
    NPVecZero (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, a i) := by
  intro l
  simp only [map_sum]
  exact NPAtZero.sum s (fun i => h i l)

end NPVecZero
end NPHypFib.ConeWeights
end
end

section
noncomputable section
namespace NPHypFib.ConeWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}
variable {ι : Type}

/-- The determinant of a cocharacter is a single character. -/
theorem pt_det (w : Fin n → ℤ) (t : kˣ) :
    (pt w t).det = ((t ^ (∑ i, w i) : kˣ) : k) := by
  rw [pt,Matrix.det_diagonal]
  have aux (s : Finset (Fin n)) :
      (∏ i ∈ s, ((t ^ w i : kˣ) : k)) = ((t ^ (∑ i ∈ s, w i) : kˣ) : k) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add,Units.val_mul,ih]
  exact aux Finset.univ

theorem scalar_chart (h : GroupData G) (hw : co G w) {f : M k n → k}
    (hf : regularOn G f) :
    ∃ (D : ℤ) (q : k[X]), ∀ t : kˣ, q.eval (t : k) =
      ((t ^ D : kˣ) : k) * f (pt w t) := by
  obtain ⟨F,⟨d,p,hp⟩,hF⟩ := hf
  obtain ⟨r,q,hq⟩ := co_poly w p
  refine ⟨(r : ℤ) + (∑ i, w i) * (d : ℤ),q,?_⟩
  intro t
  have he := hq k t
  rw [show ptB w t = pt w t from rfl,hp _ (h.det (hw t)),hF _ (hw t),
    pt_det,Polynomial.coe_aeval_eq_eval] at he
  rw [← he,zpow_add,zpow_mul,zpow_natCast,zpow_natCast,Units.val_mul,
    Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,mul_assoc]

def Chart (f : ι → kˣ → k) (D : ℤ) (q : ι → k[X]) : Prop :=
  ∀ (i : ι) (t : kˣ), (q i).eval (t : k) = ((t ^ D : kˣ) : k) * f i t

theorem shared_chart [Fintype ι] (f : ι → kˣ → k) (i₀ : ι)
    (hf : ∀ i, ∃ (d : ℤ) (q : k[X]), ∀ t : kˣ,
      q.eval (t : k) = ((t ^ d : kˣ) : k) * f i t) :
    ∃ (D : ℤ) (q : ι → k[X]), Chart f D q := by
  classical
  choose d q hq using hf
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ d ⟨i₀,Finset.mem_univ _⟩
  refine ⟨d j,(fun i => X ^ (d j - d i).toNat * q i),?_⟩
  intro i t
  have hi : d i ≤ d j := hj i (Finset.mem_univ _)
  rw [eval_mul,eval_pow,eval_X,hq,← mul_assoc,← Units.val_pow_eq_pow_val,
    ← Units.val_mul,← zpow_natCast,← zpow_add,Int.toNat_of_nonneg (sub_nonneg.mpr hi),
    sub_add_cancel]

/-- Choose the common Laurent shift using a single distinguished nonzero entry. -/
theorem leading_chart {f : ι → kˣ → k} {i₀ : ι} (hi : f i₀ 1 ≠ 0)
    (hf : ∃ (D : ℤ) (q : ι → k[X]), Chart f D q) :
    ∃ (D : ℤ) (q : ι → k[X]), Chart f D q ∧ ∃ i, (q i).eval 0 ≠ 0 := by
  classical
  let P (r : ℕ) := ∃ (D : ℤ) (q : ι → k[X]), Chart f D q ∧ (q i₀).natDegree = r
  have hex : ∃ r : ℕ, P r := by
    obtain ⟨D,q,hq⟩ := hf
    exact ⟨_,D,q,hq,rfl⟩
  obtain ⟨D,q,hq,hd⟩ := Nat.find_spec hex
  refine ⟨D,q,hq,?_⟩
  by_contra h
  have hdiv (i : ι) : X ∣ q i := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact Classical.byContradiction fun he => h ⟨i,he⟩
  choose r hr using hdiv
  have hr' : Chart f (D - 1) r := by
    intro i t
    apply mul_left_cancel₀ t.ne_zero
    have he := hq i t
    rw [hr,eval_mul,eval_X] at he
    rw [he,← mul_assoc,← Units.val_mul,show t * t ^ (D-1) = t ^ D by
      rw [mul_comm,← zpow_add_one,sub_add_cancel]]
  have hn : r i₀ ≠ 0 := by
    intro he
    have hz := hr' i₀ 1
    rw [he,eval_zero,one_zpow,Units.val_one,one_mul] at hz
    exact hi hz.symm
  have hle := Nat.find_min' hex (show P (r i₀).natDegree from ⟨D-1,r,hr',rfl⟩)
  rw [← hd,hr,natDegree_X_mul hn] at hle
  exact Nat.not_succ_le_self _ hle

end NPHypFib.ConeWeights
end
end

section
noncomputable section
namespace NPHypFib.ConeWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {V : Type} [AddCommGroup V] [Module k V] {ι : Type} {w : Fin n → ℤ}

def normalized (ρ : Rep G V) (w : Fin n → ℤ) (D : ℤ) (t : kˣ) : Module.End k V :=
  ((t ^ D : kˣ) : k) • ρ.act (pt w t)

theorem normalized_apply (ρ : Rep G V) (w : Fin n → ℤ) (D : ℤ) (t : kˣ) (v : V) :
    normalized ρ w D t v = ((t ^ D : kˣ) : k) • ρ.act (pt w t) v := rfl

theorem normalized_mul (hw : co G w) (ρ : Rep G V) (D : ℤ) (s t : kˣ) (v : V) :
    normalized ρ w D s (normalized ρ w D t v) = normalized ρ w D (s*t) v := by
  have hp : pt w (s*t) = pt w s * pt w t := by
    simp only [pt,mul_zpow,Units.val_mul,Matrix.diagonal_mul_diagonal]
  rw [normalized_apply,normalized_apply,normalized_apply,map_smul,smul_smul,
    mul_zpow,Units.val_mul,hp,ρ.mul _ (hw s) _ (hw t),mul_apply_eq_comp]

theorem normalized_commute [Infinite k] (hw : co G w) (ρ : Rep G V)
    (D : ℤ) (t : kˣ) {x : M k n} (hx : x ∈ levi G w) (v : V) :
    normalized ρ w D t (ρ.act x v) = ρ.act x (normalized ρ w D t v) := by
  have hc : ρ.act (pt w t) * ρ.act x = ρ.act x * ρ.act (pt w t) := by
    rw [← ρ.mul _ (hw t) _ hx.1,← ρ.mul _ hx.1 _ (hw t),(block_commute.mp hx.2 t).eq]
  rw [normalized_apply,normalized_apply,map_smul]
  exact congrArg (fun A : Module.End k V => ((t ^ D : kˣ) : k) • A v) hc

/-- The same twist works for a finite family and preserves at least one nonzero entry. -/
theorem leading_family [Fintype ι] {J : Type} [Fintype J]
    (h : GroupData G) (hw : co G w) (ρ : Rep G V) (b : Module.Basis ι k V)
    (v : J → V) (hv : ∃ j, v j ≠ 0) :
    ∃ (D : ℤ) (y : J → V), (∃ j, y j ≠ 0) ∧
      ∀ j, NPVecZero (fun t => normalized ρ w D t (v j)) (y j) := by
  classical
  obtain ⟨j₀,hj⟩ := hv
  obtain ⟨i₀,hi⟩ : ∃ i, b.coord i (v j₀) ≠ 0 := by
    by_contra hh
    exact hj (b.forall_coord_eq_zero_iff.mp fun i =>
      Classical.byContradiction fun hne => hh ⟨i,hne⟩)
  let f (a : J × ι) (t : kˣ) := b.coord a.2 (ρ.act (pt w t) (v a.1))
  have h₀ : f (j₀,i₀) 1 ≠ 0 := by
    change b.coord i₀ (ρ.act (pt w 1) (v j₀)) ≠ 0
    rw [show pt w (1:kˣ) = 1 by simp [pt],ρ.one,one_apply_eq_self]
    exact hi
  obtain ⟨D,q,hq,⟨⟨j,i⟩,hn⟩⟩ :=
    leading_chart h₀ (shared_chart f (j₀,i₀) (fun a =>
      scalar_chart h hw (ρ.reg (v a.1) (b.coord a.2))))
  let y (l : J) := b.equivFun.symm (fun u => (q (l,u)).eval 0)
  have hy (l : J) (u : ι) : b.coord u (y l) = (q (l,u)).eval 0 := by
    change b.equivFun (b.equivFun.symm (fun r => (q (l,r)).eval 0)) u = _
    rw [LinearEquiv.apply_symm_apply]
  refine ⟨D,y,⟨j,?_⟩,?_⟩
  · intro he
    exact hn (by rw [← hy,he,map_zero])
  · intro l
    apply NPVecZero.of_coords b
    intro u
    refine ⟨q (l,u),fun t => ?_,(hy l u).symm⟩
    change (q (l,u)).eval (t:k) = b.coord u (normalized ρ w D t (v l))
    rw [normalized_apply,map_smul,smul_eq_mul]
    exact hq (l,u) t

end NPHypFib.ConeWeights
end
end

section
noncomputable section
namespace NPHypFib.ConeWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {V : Type} [AddCommGroup V] [Module k V] {ι : Type} {w : Fin n → ℤ}

theorem leading_operator [Nontrivial V] [Fintype ι] (h : GroupData G) (hw : co G w)
    (ρ : Rep G V) (b : Module.Basis ι k V) :
    ∃ (D : ℤ) (L : Module.End k V), L ≠ 0 ∧
      ∀ v, NPVecZero (fun t => normalized ρ w D t v) (L v) := by
  have hb : ∃ i, b i ≠ 0 := by
    by_contra h'
    obtain ⟨z,hz⟩ := exists_ne (0 : V)
    apply hz
    rw [← b.sum_repr z]
    exact Finset.sum_eq_zero fun i _ => by
      have hi : b i = 0 := Classical.byContradiction fun e => h' ⟨i,e⟩
      rw [hi,smul_zero]
  obtain ⟨D,y,⟨i,hi⟩,hy⟩ := leading_family h hw ρ b (fun j => b j) hb
  refine ⟨D,b.constr k y,?_,?_⟩
  · intro he
    apply hi
    rw [← b.constr_basis k y i,he,LinearMap.zero_apply]
  · intro v
    have hs := NPVecZero.sum Finset.univ
      (F := fun j t => b.repr v j • normalized ρ w D t (b j))
      (a := fun j => b.repr v j • y j) (fun j => (hy j).smul (b.repr v j))
    have he (t : kˣ) :
        (∑ j, b.repr v j • normalized ρ w D t (b j)) = normalized ρ w D t v := by
      simpa only [map_sum,map_smul] using congrArg (normalized ρ w D t) (b.sum_repr v)
    simp only [he] at hs
    rw [Module.Basis.constr_apply_fintype,Module.Basis.equivFun_apply]
    exact hs

variable [Infinite k]

theorem limit_fixed (hw : co G w) (ρ : Rep G V) (b : Module.Basis ι k V)
    {D : ℤ} {v y : V} (hy : NPVecZero (fun t => normalized ρ w D t v) y) (s : kˣ) :
    normalized ρ w D s y = y := by
  exact NPVecZero.unique b (hy.map (normalized ρ w D s)) (hy.shift s)
    (fun t => normalized_mul hw ρ D s t v)

theorem limit_spec (hw : co G w) (ρ : Rep G V) (b : Module.Basis ι k V)
    {D : ℤ} {v y : V} (hy : NPVecZero (fun t => normalized ρ w D t v) y) :
    Pure ρ w y ∧ Degenerates ρ b w v y := by
  constructor
  · intro t
    refine ⟨(((t ^ D)⁻¹ : kˣ) : k),?_⟩
    calc
      ρ.act (pt w t) y =
          (((t ^ D)⁻¹ : kˣ) : k) • normalized ρ w D t y := by
        rw [normalized_apply,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
      _ = _ := by rw [limit_fixed hw ρ b hy t]
  · intro p hp
    have he := NPAtZero.mv_eval (F:=fun t => vec b (normalized ρ w D t v))
      (a:=vec b y) (fun i => hy (b.coord i)) p
    exact he.unique (NPAtZero.const 0) (fun t => hp t ((t ^ D : kˣ) : k))

/-- A nonzero idempotent projecting onto the first weight of a cocharacter. -/
theorem weight_projection [Nontrivial V] [Fintype ι]
    (h : GroupData G) (hw : co G w) (ρ : Rep G V) (b : Module.Basis ι k V) :
    ∃ L : Module.End k V, L ≠ 0 ∧ L * L = L ∧
      (∀ x ∈ levi G w, Commute L (ρ.act x)) ∧
      ∀ v, Pure ρ w (L v) ∧ Degenerates ρ b w v (L v) := by
  obtain ⟨D,L,hn,hl⟩ := leading_operator h hw ρ b
  refine ⟨L,hn,?_,?_,fun v => limit_spec hw ρ b (hl v)⟩
  · apply LinearMap.ext
    intro v
    exact NPVecZero.unique b (hl (L v)) (NPVecZero.const (L v)) (limit_fixed hw ρ b (hl v))
  · intro x hx
    change L * ρ.act x = ρ.act x * L
    apply LinearMap.ext
    intro v
    exact NPVecZero.unique b (hl (ρ.act x v)) ((hl v).map (ρ.act x))
      (fun t => normalized_commute hw ρ D t hx v)

/-- Normalize the orbit of v on its own to retain a nonzero limit. -/
theorem nonzero_limit [Fintype ι] (h : GroupData G) (hw : co G w)
    (ρ : Rep G V) (b : Module.Basis ι k V) :
    ∀ v : V, v ≠ 0 → ∃ y : V, y ≠ 0 ∧ Pure ρ w y ∧ Degenerates ρ b w v y := by
  intro v hv
  obtain ⟨D,y,⟨j,hj⟩,hy⟩ := leading_family h hw ρ b (fun _ : Unit => v) ⟨(),hv⟩
  exact ⟨y j,hj,limit_spec hw ρ b (hy j)⟩

end NPHypFib.ConeWeights
end
end

section
namespace NPHypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC

def SimpleFixNP (k : Type) [Field k] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) (G : Set (M k n))
    (w : Fin n → ℤ) (e : ℕ) (U : Set (M k n)),
    GroupData G → irred G → WG.closed G → co G w → 0 < e →
    (∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e)) →
    GroupData U → U ⊆ levi G w → irred U →
    (∀ u ∈ U, ∃ r : ℕ, u^(p^r) = 1) →
    (∀ g ∈ G, (∀ x : M k n, block w x → block w (ad g x) ∧ block w (ad g⁻¹ x)) →
        ∀ u ∈ U, ad g u ∈ U) →
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [Nontrivial V] (ρ : Rep G V), Simple ρ → Fixing ρ U

end NPHypFib
end

section
namespace NPHypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}
variable {V : Type} [AddCommGroup V] [Module k V]
variable {w : Fin n → ℤ} (ρ : Rep G V) (b : Module.Basis ι k V)

open LiuWeyl.WC

lemma cone_span (h : GroupData G) (simp : Simple ρ) {v : V} (hv : v ≠ 0) :
    Submodule.span k (cone ρ v) = ⊤ := by
  let E := Submodule.span k (cone ρ v)
  have he : Stable ρ E := by
    intro g hg
    suffices hle : E ≤ E.comap (ρ.act g) from fun _ hx => hle hx
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.subset_span (show ρ.act g x ∈ cone ρ v from
      by simpa only [one_smul] using cone_smul_act ρ h hx hg (1 : k))
  apply (simp E he).resolve_left
  intro eq
  have hm : v ∈ E := Submodule.subset_span (cone_self ρ h v)
  rw [eq, Submodule.mem_bot] at hm
  exact hv hm

lemma cone_trans (h : GroupData G) {v x y : V}
    (hx : x ∈ cone ρ v) (hn : x ≠ 0) (hy : y ∈ cone ρ v) : y ∈ cone ρ x := by
  obtain ⟨a,ha,c,rfl⟩ := hy
  exact cone_smul_act ρ h (cone_back ρ h hx hn) ha c

variable [Fintype ι] {U : Set (M k n)}

lemma cone_degen (h : GroupData G) (hw : co G w) {v x y : V}
    (hv : ClosedCone ρ b v) (hx : x ∈ cone ρ v) (hd : Degenerates ρ b w x y) :
    y ∈ cone ρ v := by
  apply hv
  intro p hp
  exact hd p (fun t c => (mem_coneIdeal ρ b v p).mp hp _
    (cone_smul_act ρ h hx (hw t) c))

variable [IsAlgClosed k] [FiniteDimensional k V] [Nontrivial V]

lemma detected_pure (p : ℕ) [Fact p.Prime] [CharP k p] (h : GroupData G)
    (hw : co G w) (hu : GroupData U) (hs : U ⊆ levi G w)
    (hup : ∀ u ∈ U, ∃ r : ℕ, u^(p^r) = 1)
    (hsim : Simple ρ) {v : V} (hv : v ≠ 0) (hcl : ClosedCone ρ b v) :
    ∃ y ∈ cone ρ v, y ≠ 0 ∧ Pure ρ w y ∧ Detected ρ U y := by
  obtain ⟨L, hn, hi, hc, hL⟩ := ConeWeights.weight_projection h hw ρ b
  obtain ⟨l,hl,hlL,hlU⟩ := NPGroupRoute.projected_covector p h hu
    (show U ⊆ G from fun _ ha => (hs ha).1) hup ρ L hn hi (fun _ ha => hc _ (hs ha))
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ cone ρ v, l x ≠ 0 := by
    by_contra! hzero
    exact hl (LinearMap.ext_on (cone_span ρ h hsim hv) (fun x hx => hzero x hx))
  have hy : l (L x) ≠ 0 := by rw [hlL]; exact hne
  exact ⟨L x, cone_degen ρ b h hw hcl hx (hL x).2, fun eq => hy (by rw [eq, map_zero]),
    (hL x).1, l, hlU, hy⟩

theorem simple_fix_np (k : Type) [Field k] [IsAlgClosed k] : SimpleFixNP k := by
  classical
  intro p hp hpk n G w e U h hir hc hw he hpow hu hs hUi hup hnor
    V _ _ _ _ ρ hsim
  let b := Module.finBasis k V
  have hsub : U ⊆ G := fun _ ha => (hs ha).1
  obtain ⟨v,hv,hcl⟩ := minimal_cone ρ b h hir hc
  obtain ⟨y,hy,hyn,py,hdy⟩ := detected_pure ρ b p h hw hu hs hup hsim hv hcl
  have hdet (x : V) (hx : x ∈ cone ρ v) (hx0 : x ≠ 0) : Detected ρ U x := by
    obtain ⟨z,hz,pz,hd⟩ := ConeWeights.nonzero_limit h hw ρ b x hx0
    have hzm := cone_degen ρ b h hw hcl hx hd
    have hzy := cone_trans ρ h hzm hz hy
    have hdz := NPGroupRoute.pure_detect_np h hc hw he hpow ρ hz hyn pz py hzy hsub hnor hdy
    exact NPGroupRoute.detect_degen h hw ρ b hs hd hdz
  intro a ha
  have eq : ρ.act a = 1 := LinearMap.ext_on (cone_span ρ h hsim hv)
    (fun _ hx => fixed_by_detection ρ b h hu hsub hUi hcl hdet hx a ha)
  intro x
  rw [eq]
  rfl

end NPHypFib
end

section
/-! Maximal weight decompositions, allowing arbitrary changes of basis. -/
noncomputable section
namespace NPGroupRoute.MaxWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {w v : Fin n → ℤ}

/-- Membership expressed in the basis whose columns are given by b. -/
def frame (G : Set (M k n)) (b : (M k n)ˣ) : Set (M k n) :=
  {x | (b : M k n) * x * (↑(b⁻¹) : M k n) ∈ G}

theorem frame_one (G : Set (M k n)) : frame G 1 = G := by
  ext x
  simp [frame]

theorem frame_frame (G : Set (M k n)) (b c : (M k n)ˣ) :
    frame (frame G b) c = frame G (b * c) := by
  ext x
  simp [frame, mul_assoc]

theorem frame_mul (h : GroupData G) {b : (M k n)ˣ} {x y : M k n}
    (hx : x ∈ frame G b) (hy : y ∈ frame G b) : x * y ∈ frame G b := by
  have hz := (h.group _ hx).2.2 _ hy
  change (b : M k n) * (x*y) * (↑(b⁻¹) : M k n) ∈ G
  simpa [mul_assoc] using hz

/-- Maximizing the number of separated ordered pairs is sufficient.
    This score strictly increases under every proper refinement. -/
def splitPairs (w : Fin n → ℤ) : Finset (IX n) :=
  Finset.univ.filter fun a => w a.1 ≠ w a.2

def maximal (G : Set (M k n)) (w : Fin n → ℤ) : Prop :=
  ∀ (b : (M k n)ˣ) (v : Fin n → ℤ), co (frame G b) v →
    (splitPairs v).card ≤ (splitPairs w).card

theorem exists_maximal (h : GroupData G) :
    ∃ (b : (M k n)ˣ) (w : Fin n → ℤ), co (frame G b) w ∧ maximal (frame G b) w := by
  classical
  let F := (Finset.univ : Finset (Finset (IX n))).filter fun p =>
    ∃ (b : (M k n)ˣ) (w : Fin n → ℤ), co (frame G b) w ∧ splitPairs w = p
  have hn : F.Nonempty := by
    refine ⟨splitPairs (0 : Fin n → ℤ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, 0, ?_, rfl⟩⟩
    rw [frame_one]
    exact h.co_zero
  obtain ⟨p, hp, hm⟩ := Finset.exists_max_image F Finset.card hn
  obtain ⟨b,w,hw,rfl⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨b,w,hw,?_⟩
  intro c v hv
  rw [frame_frame] at hv
  exact hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b*c, v, hv, rfl⟩)

theorem constant_on_blocks (h : GroupData G) (hm : maximal G w)
    {b : (M k n)ˣ} (hw : co (frame G b) w) (hv : co (frame G b) v)
    {i j : Fin n} (hij : w i = w j) : v i = v j := by
  obtain ⟨t, ht⟩ := WY.combine_avoids w v
  have hz : co (frame G b) (w + t • v) := by
    intro c
    rw [pt_add, pt_zsmul]
    exact frame_mul h (hw c) (hv _)
  have sub : splitPairs w ⊆ splitPairs (w + t • v) := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun e => (Finset.mem_filter.mp ha).2 (ht a.1 a.2 e).1⟩
  have he := Finset.eq_of_subset_of_card_le sub (hm b _ hz)
  refine (ht i j ?_).2
  by_contra hn
  have mem : (i,j) ∈ splitPairs (w + t • v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  rw [← he] at mem
  exact (Finset.mem_filter.mp mem).2 hij

end NPGroupRoute.MaxWeights
end
end

section
/-! Uniform integral consequences of a finite menu of character relations. -/
noncomputable section
namespace NPGroupRoute.MaxWeights

variable {n : ℕ}

abbrev ExpVec (n : ℕ) := Fin n → ℤ

def axis (i : Fin n) : ExpVec n := Pi.single i 1

def sat (L : Submodule ℤ (ExpVec n)) : Submodule ℤ (ExpVec n) :=
  ⟨⟨⟨{z | ∃ a : ℤ, a ≠ 0 ∧ a • z ∈ L}, by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [smul_add]
    apply L.add_mem
    · rw [mul_comm,mul_smul]
      exact L.smul_mem _ hx
    · rw [mul_smul]
      exact L.smul_mem _ hy⟩, ⟨1,one_ne_zero,by simp⟩⟩, by
    rintro c x ⟨a,ha,hx⟩
    exact ⟨a,ha,by rw [smul_comm]; exact L.smul_mem _ hx⟩⟩

theorem sat_free (L : Submodule ℤ (ExpVec n)) :
    Module.Free ℤ (ExpVec n ⧸ sat L) := by
  have : Module.IsTorsionFree ℤ (ExpVec n ⧸ sat L) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a q
    obtain ⟨x,rfl⟩ := (sat L).mkQ_surjective q
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    rintro ⟨b,hb,hx⟩
    exact or_iff_not_imp_left.mpr fun ha =>
      ⟨b*a,mul_ne_zero hb ha,by rw [mul_smul]; exact hx⟩
  exact Module.free_of_finite_type_torsion_free'

def consequence (R : Finset (ExpVec n)) (z : ExpVec n) : Prop :=
  ∀ f : ExpVec n →ₗ[ℤ] ℤ, (∀ x ∈ R, f x = 0) → f z = 0

theorem of_consequence (R : Finset (ExpVec n)) (z : ExpVec n)
    (hz : consequence R z) :
    ∃ m : ℕ, 0 < m ∧ (m : ℤ) • z ∈ Submodule.span ℤ (↑R : Set (ExpVec n)) := by
  let L := Submodule.span ℤ (↑R : Set (ExpVec n))
  let U := sat L
  have : Module.Free ℤ (ExpVec n ⧸ U) := sat_free L
  obtain ⟨r,hr⟩ := Module.projective_lifting_property U.mkQ LinearMap.id U.mkQ_surjective
  have h0 : r (U.mkQ z) = 0 := by
    ext i
    let f : ExpVec n →ₗ[ℤ] ℤ := (LinearMap.proj i).comp (r.comp U.mkQ)
    change f z = 0
    refine hz f ?_
    intro x hx
    have hu : x ∈ U := ⟨1,one_ne_zero,by
      rw [one_smul]
      exact Submodule.subset_span (show x ∈ (↑R : Set (ExpVec n)) from hx)⟩
    have hq : U.mkQ x = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact hu
    simp [f,hq]
  have hu : z ∈ U := by
    have he : U.mkQ (r (U.mkQ z)) = U.mkQ z := DFunLike.congr_fun hr (U.mkQ z)
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,← he,h0,map_zero]
  obtain ⟨a,ha,hm⟩ := hu
  refine ⟨a.natAbs,Int.natAbs_pos.mpr ha,?_⟩
  rw [Int.natCast_natAbs]
  rcases abs_choice a with e|e
  · rw [e]
    exact hm
  · rw [e,neg_smul]
    exact L.neg_mem hm

theorem uniform_consequence (B : Finset (ExpVec n)) :
    ∃ m : ℕ, 0 < m ∧ ∀ R : Finset (ExpVec n), R ⊆ B → ∀ i j : Fin n,
      consequence R (axis i - axis j) →
      (m : ℤ) • (axis i - axis j) ∈ Submodule.span ℤ (↑R : Set (ExpVec n)) := by
  classical
  have one (q : Finset (ExpVec n) × Fin n × Fin n) :
      ∃ m : ℕ, 0 < m ∧ (consequence q.1 (axis q.2.1 - axis q.2.2) →
        (m : ℤ) • (axis q.2.1 - axis q.2.2) ∈ Submodule.span ℤ (↑q.1 : Set (ExpVec n))) := by
    by_cases h : consequence q.1 (axis q.2.1 - axis q.2.2)
    · obtain ⟨m,hm,hm'⟩ := of_consequence _ _ h
      exact ⟨m,hm,fun _ => hm'⟩
    · exact ⟨1,one_pos,fun e => (h e).elim⟩
  choose m pos factor using one
  let F := B.powerset ×ˢ (Finset.univ : Finset (Fin n × Fin n))
  refine ⟨∏ q ∈ F, m q, Finset.prod_pos fun q _ => pos q, ?_⟩
  intro R hR i j h
  have hq : (R,i,j) ∈ F :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hR,Finset.mem_univ _⟩
  obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem m hq
  rw [ha,Nat.cast_mul,mul_comm,mul_smul]
  exact Submodule.smul_mem _ _ (factor (R,i,j) h)

end NPGroupRoute.MaxWeights
end
end

section
/-! A finite interpolation argument, with repeated nodes allowed. -/
namespace NPGroupRoute.MaxWeights
variable {k : Type} [Field k] {ι : Type}

theorem moment_transfer (s : Finset ι) (x y c : ι → k)
    (same : ∀ i ∈ s, ∀ j ∈ s, x i = x j → y i = y j)
    (mom : ∀ m : ℕ, ∑ i ∈ s, c i * x i ^ m = 0) :
    ∑ i ∈ s, c i * y i = 0 := by
  classical
  induction s using Finset.induction_on generalizing y c with
  | empty => simp
  | @insert i s hi ih =>
    let d (j : ι) := c j * (x j - x i)
    let z (j : ι) := (y j - y i) / (x j - x i)
    have hz : ∀ a ∈ s, ∀ b ∈ s, x a = x b → z a = z b := by
      intro a ha b hb he
      have hy := same a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) he
      simp [z,hy,he]
    have hd : ∀ m : ℕ, ∑ j ∈ s, d j * x j ^ m = 0 := by
      intro m
      have e : ∑ j ∈ insert i s, d j * x j ^ m = 0 := by
        calc
          _ = (∑ j ∈ insert i s, c j * x j ^ (m+1)) -
              x i * (∑ j ∈ insert i s, c j * x j ^ m) := by
            rw [Finset.mul_sum,← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by dsimp [d]; rw [pow_succ]; ring
          _ = 0 := by rw [mom,mom,mul_zero,sub_zero]
      rw [Finset.sum_insert hi,show d i = 0 by simp [d],zero_mul,zero_add] at e
      exact e
    have small := ih z d hz hd
    have const : ∑ j ∈ insert i s, c j = 0 := by simpa using mom 0
    have e : ∑ j ∈ insert i s, d j * z j = 0 := by
      rw [Finset.sum_insert hi,show d i = 0 by simp [d],zero_mul,zero_add]
      exact small
    calc
      _ = (∑ j ∈ insert i s, d j * z j) + (∑ j ∈ insert i s, c j) * y i := by
        rw [Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : x j = x i
        · have hy := same j hj i (Finset.mem_insert_self _ _) h
          simp [d,h,hy]
        · dsimp only [d,z]
          rw [mul_assoc,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
          ring
      _ = 0 := by rw [e,const,zero_mul,zero_add]

end NPGroupRoute.MaxWeights
end

section
noncomputable section
namespace NPGroupRoute.MaxWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG
variable {k : Type} [Field k] {n : ℕ}

def mon (u : Fin n → kˣ) (z : ExpVec n) : kˣ := ∏ i, u i ^ z i

theorem mon_axis (u : Fin n → kˣ) (i : Fin n) : mon u (axis i) = u i := by
  simp [mon, axis, Pi.single_apply]

theorem mon_add (u : Fin n → kˣ) (x y : ExpVec n) :
    mon u (x + y) = mon u x * mon u y := by
  simp only [mon, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem mon_sub (u : Fin n → kˣ) (x y : ExpVec n) :
    mon u (x - y) = mon u x / mon u y := by
  rw [mon, mon, mon, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => by simp only [Pi.sub_apply,zpow_sub,div_eq_mul_inv]

theorem mon_zsmul (u : Fin n → kˣ) (a : ℤ) (z : ExpVec n) :
    mon u (a • z) = mon u z ^ a := by
  rw [mon, mon, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  change u i ^ (a * z i) = _
  rw [mul_comm,zpow_mul]

theorem mon_pow (u : Fin n → kˣ) (m : ℕ) (z : ExpVec n) :
    mon (fun i => u i ^ m) z = mon u z ^ m := by
  rw [mon, mon, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (u i ^ m) ^ z i = (u i ^ z i) ^ m
  rw [← zpow_natCast,← zpow_natCast (u i ^ z i),← zpow_mul,mul_comm,zpow_mul]

theorem mon_lin (f : ExpVec n →ₗ[ℤ] ℤ) (c : kˣ) (z : ExpVec n) :
    mon (fun i => c ^ f (axis i)) z = c ^ f z := by
  have hs : ∑ i, z i • axis i = z := by
    ext j
    simp [axis,Finset.sum_apply,Pi.single_apply]
  have hf : f z = ∑ i, z i * f (axis i) := by
    have h := congrArg f hs
    rw [map_sum] at h
    simp only [map_smul] at h
    simpa only [zsmul_eq_mul,Int.cast_id] using h.symm
  have hprod (s : Finset (Fin n)) :
      (∏ i ∈ s, (c ^ f (axis i)) ^ z i) = c ^ (∑ i ∈ s, z i * f (axis i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add,
        mul_comm (z i),zpow_mul]
  exact (hprod Finset.univ).trans (congrArg (fun a : ℤ => c ^ a) hf.symm)

def dm (u : Fin n → kˣ) : M k n := Matrix.diagonal (fun i => (u i : k))

def changeMat (b : (M k n)ˣ) (x : M k n) : M k n :=
  (b : M k n) * x * (↑(b⁻¹) : M k n)

theorem change_entry (b : (M k n)ˣ) (u : Fin n → kˣ) (j : IX n) :
    coords (changeMat b (dm u)) j =
      ∑ l, (b.val j.1 l * (b⁻¹).val l j.2) * (u l : k) := by
  unfold coords changeMat dm
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal]
  ring

/-- Each polynomial has a finite list of exponents independent of the frame. -/
theorem expansion (p : P k n) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → ExpVec n) (a : (M k n)ˣ → ι → k),
      ∀ b u, ev (changeMat b (dm u)) p = ∑ i, a b i * (mon u (z i) : k) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Unit,inferInstance,fun _ => 0,fun _ _ => c,?_⟩
    intro b u
    simp [mon,ev]
  | add f g hf hg =>
    obtain ⟨ι,fi,z,a,ha⟩ := hf
    obtain ⟨κ,fk,y,d,hd⟩ := hg
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim z y,fun b => Sum.elim (a b) (d b),?_⟩
    intro b u
    rw [map_add,ha,hd,Fintype.sum_sum_type]
    rfl
  | mul_X f j hf =>
    obtain ⟨ι,fi,z,a,ha⟩ := hf
    refine ⟨ι × Fin n,inferInstance,fun p => z p.1 + axis p.2,
      fun b p => a b p.1 * (b.val j.1 p.2 * (b⁻¹).val p.2 j.2),?_⟩
    intro b u
    rw [map_mul,ha,show ev (changeMat b (dm u)) (MvPolynomial.X j) =
      coords (changeMat b (dm u)) j from MvPolynomial.aeval_X _ _,change_entry,
      Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [mon_add,mon_axis,Units.val_mul]
    ring

theorem polynomial_transfer (p : P k n) :
    ∃ B : Finset (ExpVec n), ∀ (b : (M k n)ˣ) (u v : Fin n → kˣ),
      (∀ z ∈ B, mon u z = 1 → mon v z = 1) →
      (∀ m : ℕ, ev (changeMat b (dm (fun i => u i ^ m))) p = 0) →
      ev (changeMat b (dm v)) p = 0 := by
  classical
  obtain ⟨ι,fi,z,a,ha⟩ := expansion p
  let D (p : ι × ι) := z p.1 - z p.2
  refine ⟨Finset.univ.image D,?_⟩
  intro b u v hv hp
  rw [ha]
  apply moment_transfer Finset.univ (fun i => (mon u (z i) : k))
    (fun i => (mon v (z i) : k)) (a b)
  · intro i _ j _ he
    have eq : mon u (z i) = mon u (z j) := Units.ext he
    have t := hv (z i - z j)
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
      (by simp [mon_sub,eq])
    rw [mon_sub,div_eq_one] at t
    exact congrArg (fun x : kˣ => (x : k)) t
  · intro m
    have h := hp m
    rw [ha] at h
    simpa only [mon_pow,Units.val_pow_eq_pow_val] using h

end NPGroupRoute.MaxWeights
end
end

section
noncomputable section
namespace NPGroupRoute.MaxWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

theorem change_mul (b : (M k n)ˣ) (x y : M k n) :
    changeMat b (x*y) = changeMat b x * changeMat b y := by
  simp [changeMat,mul_assoc]

theorem change_one (b : (M k n)ˣ) : changeMat b 1 = 1 := by
  simp [changeMat]

theorem change_pow (b : (M k n)ˣ) (x : M k n) (m : ℕ) :
    changeMat b (x ^ m) = changeMat b x ^ m := by
  induction m with
  | zero => simp [change_one]
  | succ m ih => rw [pow_succ,change_mul,ih,pow_succ]

theorem change_back (b : (M k n)ˣ) (x : M k n) :
    changeMat b⁻¹ (changeMat b x) = x := by
  simp [changeMat,mul_assoc]

theorem change_unit (b : (M k n)ˣ) {x : M k n} (hx : IsUnit x) :
    IsUnit (changeMat b x) := (b.isUnit.mul hx).mul (b⁻¹).isUnit

theorem frame_group (h : GroupData G) (b : (M k n)ˣ) : GroupData (frame G b) := by
  constructor
  · change changeMat b 1 ∈ G
    rw [change_one]
    exact h.one
  intro x hx
  change changeMat b x ∈ G at hx
  have hx' := change_unit b⁻¹ (h.group _ hx).1
  rw [change_back] at hx'
  refine ⟨hx',?_,fun _ hy => frame_mul h hx hy⟩
  change changeMat b x⁻¹ ∈ G
  have he : (changeMat b x)⁻¹ = changeMat b x⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← change_mul, Matrix.mul_nonsing_inv x ((Matrix.isUnit_iff_isUnit_det _).mp hx'),
      change_one]
  rw [← he]
  exact (h.group _ hx).2.1

theorem frame_closed (hc : WG.closed G) (b : (M k n)ˣ) : WG.closed (frame G b) := by
  intro x hx hp
  apply hc _ (change_unit b hx)
  intro f hf
  let q := MvPolynomial.bind₁ (WG.left b.val) (MvPolynomial.bind₁ (WG.right (b⁻¹).val) f)
  have eq (y : M k n) : ev y q = ev (changeMat b y) f := by
    unfold q
    rw [left_eval,right_eval]
    rfl
  rw [← eq]
  apply hp
  intro y hy
  rw [← ev_self,eq,ev_self]
  exact hf _ hy

theorem dm_unit (u : Fin n → kˣ) : IsUnit (dm u) := by
  rw [Matrix.isUnit_iff_isUnit_det,dm,Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (u i).ne_zero)

theorem dm_pow (u : Fin n → kˣ) (m : ℕ) :
    (dm u)^m = dm (fun i => u i ^ m) := by
  rw [dm,dm,Matrix.diagonal_pow]
  rfl

/-- The finite set B works simultaneously for every diagonalizing basis. -/
theorem finite_relations (h : GroupData G) (hc : WG.closed G) :
    ∃ B : Finset (ExpVec n), ∀ (b : (M k n)ˣ) (u v : Fin n → kˣ),
      dm u ∈ frame G b → (∀ z ∈ B, mon u z = 1 → mon v z = 1) →
      dm v ∈ frame G b := by
  classical
  obtain ⟨F,hF⟩ := IsNoetherian.noetherian (I G)
  choose B hB using fun f : P k n => polynomial_transfer f
  refine ⟨F.biUnion B,?_⟩
  intro b u v hu hv
  apply hc _ (change_unit b (dm_unit v))
  have low : I G ≤ RingHom.ker (ev (k:=k) (changeMat b (dm v))) := by
    rw [← hF]
    apply Submodule.span_le.mpr
    intro f hf
    have hfg : f ∈ I G := by
      rw [← hF]
      exact Submodule.subset_span hf
    apply RingHom.mem_ker.mpr
    apply hB f b u v (fun z hz => hv z (Finset.mem_biUnion.mpr ⟨f,hf,hz⟩))
    intro m
    have hp : (dm u)^m ∈ frame G b := by
      induction m with
      | zero => simpa using (frame_group h b).one
      | succ m ih => rw [pow_succ]; exact frame_mul h ih hu
    rw [dm_pow] at hp
    exact rational_point (G:=G) (x:=changeMat b (dm (fun i => u i ^ m))) hp f (mem_I.mp hfg)
  exact fun f hf => RingHom.mem_ker.mp (low (mem_I.mpr hf))

theorem mon_span {R : Finset (ExpVec n)} {u : Fin n → kˣ}
    (hu : ∀ z ∈ R, mon u z = 1) {z : ExpVec n}
    (hz : z ∈ Submodule.span ℤ (↑R : Set (ExpVec n))) : mon u z = 1 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hu x hx
  | zero => simp [mon]
  | add x y _ _ hx hy => rw [mon_add,hx,hy,one_mul]
  | smul a x _ hx => rw [mon_zsmul,hx,one_zpow]

theorem uniform_diag (h : GroupData G) (hc : WG.closed G) (hm : maximal G w) :
    ∃ m : ℕ, 0 < m ∧ ∀ (b : (M k n)ˣ) (u : Fin n → kˣ),
      co (frame G b) w → dm u ∈ frame G b →
      ∀ i j, w i = w j → u i ^ m = u j ^ m := by
  classical
  obtain ⟨B,hB⟩ := finite_relations h hc
  obtain ⟨m,hpos,hmul⟩ := uniform_consequence B
  refine ⟨m,hpos,?_⟩
  intro b u hw hu i j hij
  let R := B.filter fun z => mon u z = 1
  have hcon : consequence R (axis i - axis j) := by
    intro f hf
    let v (l : Fin n) := f (axis l)
    have hv : co (frame G b) v := by
      intro c
      apply hB b u (fun l => c ^ f (axis l)) hu
      intro z hz he
      rw [mon_lin,hf z (Finset.mem_filter.mpr ⟨hz,he⟩),zpow_zero]
    rw [map_sub,sub_eq_zero]
    exact constant_on_blocks h hm hw hv hij
  have he := mon_span (u:=u) (R:=R) (fun _ hz => (Finset.mem_filter.mp hz).2)
    (hmul R (Finset.filter_subset _ _) i j hcon)
  rw [mon_zsmul,mon_sub,mon_axis,mon_axis,zpow_natCast,div_pow,div_eq_one] at he
  exact he

end NPGroupRoute.MaxWeights
end
end

section
noncomputable section
namespace NPGroupRoute.MaxWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {w : Fin n → ℤ} {a : M k n}

def clip (k : Type) [Field k] (w : Fin n → ℤ) (j : Fin n) :
    (Fin n → k) →ₗ[k] (Fin n → k) where
  toFun v i := if w i = w j then v i else 0
  map_add' x y := by
    funext i
    by_cases h : w i = w j <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : w i = w j <;> simp [h]

theorem clip_apply (j : Fin n) (v : Fin n → k) (i : Fin n) :
    clip k w j v i = if w i = w j then v i else 0 := rfl

theorem clip_commute (ha : block w a) (j : Fin n) (v : Fin n → k) :
    Matrix.toLin' a (clip k w j v) = clip k w j (Matrix.toLin' a v) := by
  funext i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, clip_apply]
  by_cases hi : w i = w j
  · rw [if_pos hi]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : w l = w j
    · rw [if_pos hl]
    · rw [ha i l (fun e => hl (e.symm.trans hi)),zero_mul,zero_mul]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : w l = w j
    · rw [ha i l (fun e => hi (e.trans hl)),zero_mul]
    · rw [if_neg hl,mul_zero]

def detCol (b : M k n) (j : Fin n) : (Fin n → k) →ₗ[k] k where
  toFun v := (b.updateCol j v).det
  map_add' := Matrix.det_updateCol_add b j
  map_smul' := Matrix.det_updateCol_smul b j

/-- A column can be replaced by a projected eigenvector without losing rank. -/
theorem replace_column (ha : block w a)
    (he : (⨆ t : k, Module.End.eigenspace (Matrix.toLin' a) t) = ⊤)
    {b : M k n} (hb : block w b) (hd : b.det ≠ 0) (j : Fin n) :
    ∃ (v : Fin n → k) (t : k), (b.updateCol j v).det ≠ 0 ∧
      (∀ i, w i ≠ w j → v i = 0) ∧ Matrix.toLin' a v = t • v := by
  let L := (detCol b j).comp (clip k w j)
  have hex : ∃ (t : k) (v : Fin n → k),
      v ∈ Module.End.eigenspace (Matrix.toLin' a) t ∧ L v ≠ 0 := by
    by_contra h
    have hk : ⊤ ≤ LinearMap.ker L := by
      rw [← he]
      refine iSup_le fun t v hv => LinearMap.mem_ker.mpr ?_
      exact Classical.byContradiction fun hne => h ⟨t,v,hv,hne⟩
    have hz := LinearMap.mem_ker.mp (hk (Submodule.mem_top (x:=fun i => b i j)))
    have hclip : clip k w j (fun i => b i j) = fun i => b i j := by
      funext i
      by_cases hi : w i = w j
      · rw [clip_apply,if_pos hi]
      · rw [clip_apply,if_neg hi,hb i j hi]
    change (b.updateCol j (clip k w j (fun i => b i j))).det = 0 at hz
    rw [hclip,Matrix.updateCol_eq_self] at hz
    exact hd hz
  obtain ⟨t,v,hv,hl⟩ := hex
  refine ⟨clip k w j v,t,hl,fun i hi => ?_,?_⟩
  · rw [clip_apply,if_neg hi]
  · rw [clip_commute ha,Module.End.mem_eigenspace_iff.mp hv,map_smul]

theorem eigen_columns (ha : block w a)
    (he : (⨆ t : k, Module.End.eigenspace (Matrix.toLin' a) t) = ⊤)
    (s : Finset (Fin n)) :
    ∃ b : M k n, block w b ∧ b.det ≠ 0 ∧
      ∀ j ∈ s, ∃ t : k, Matrix.toLin' a (fun i => b i j) = t • (fun i => b i j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,?_,by simp,by simp⟩
    intro i j hij
    exact Matrix.one_apply_ne (fun h => hij (congrArg w h))
  | @insert j s hj ih =>
    obtain ⟨b,hb,hd,hc⟩ := ih
    obtain ⟨v,t,hv,hw,ht⟩ := replace_column ha he hb hd j
    refine ⟨b.updateCol j v,?_,hv,?_⟩
    · intro i l h
      by_cases hl : l = j
      · subst l
        rw [Matrix.updateCol_self]
        exact hw i h
      · rw [Matrix.updateCol_ne hl]
        exact hb i l h
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hls
      · exact ⟨t,by simpa only [Matrix.updateCol_self] using ht⟩
      · have hne : l ≠ j := by rintro rfl; exact hj hls
        simpa only [Matrix.updateCol_ne hne] using hc l hls

end NPGroupRoute.MaxWeights
end
end

section
noncomputable section
namespace NPGroupRoute.MaxWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ}

/-- A common positive power removes every nilpotent part of every n by n matrix. -/
theorem power_eigenspaces [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (a : M k n) :
    (⨆ t : k, Module.End.eigenspace (Matrix.toLin' (a ^ (p ^ n))) t) = ⊤ := by
  classical
  rw [Matrix.toLin'_pow]
  rcases subsingleton_or_nontrivial (Fin n → k) with h | h
  · apply top_unique
    intro v _
    rw [show v = 0 from h.elim _ _]
    exact Submodule.zero_mem _
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (Module.End k (Fin n → k)) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k _) p hp.ne_zero
  let f : Module.End k (Fin n → k) := Matrix.toLin' a
  have hdim : Module.finrank k (Fin n → k) ≤ p ^ n := by
    rw [Module.finrank_pi,Fintype.card_fin]
    exact Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)
  apply top_unique
  rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
  refine iSup_le fun t => le_iSup_of_le (t ^ (p ^ n)) ?_
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank f t,
    ← Module.End.genEigenspace_eq_genEigenspace_finrank_of_le f t hdim]
  intro v hv
  have hc : Commute f (algebraMap k (Module.End k (Fin n → k)) t) :=
    (Algebra.commutes t f).symm
  rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker,
    ← Algebra.algebraMap_eq_smul_one t,sub_pow_char_pow_of_commute p n hc,
    ← map_pow (algebraMap k (Module.End k (Fin n → k))) t (p^n),
    Algebra.algebraMap_eq_smul_one,LinearMap.sub_apply,
    LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at hv
  exact Module.End.mem_eigenspace_iff.mpr hv

end NPGroupRoute.MaxWeights
end
end

section
noncomputable section
namespace NPGroupRoute.MaxWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG

variable {k : Type} [Field k] {n : ℕ} {w : Fin n → ℤ} {a : M k n}

/-- Diagonalize an invertible operator without changing the original weight spaces. -/
theorem block_diagonalize (hu : IsUnit a) (ha : block w a)
    (he : (⨆ t : k, Module.End.eigenspace (Matrix.toLin' a) t) = ⊤) :
    ∃ (b : (M k n)ˣ) (u : Fin n → kˣ),
      block w (b : M k n) ∧ a = changeMat b (dm u) := by
  classical
  obtain ⟨b,hb,hd,hc⟩ := eigen_columns ha he Finset.univ
  choose t ht using fun j => hc j (Finset.mem_univ j)
  have hmul : a * b = b * Matrix.diagonal t := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_diagonal]
    simpa only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Pi.smul_apply,
      smul_eq_mul,mul_comm (t j)] using congrFun (ht j) i
  obtain ⟨c,rfl⟩ := (Matrix.isUnit_iff_isUnit_det b).mpr (isUnit_iff_ne_zero.mpr hd)
  have hdiag : a = changeMat c (Matrix.diagonal t) := by
    unfold changeMat
    rw [← hmul]
    simp [mul_assoc]
  have hd' : IsUnit (Matrix.diagonal t) := by
    have h := change_unit c⁻¹ hu
    rw [hdiag,change_back] at h
    exact h
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_diagonal,isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff] at hd'
  exact ⟨c,(fun i => Units.mk0 (t i) (hd' i (Finset.mem_univ i))),hb,hdiag⟩

end NPGroupRoute.MaxWeights
end
end

section
noncomputable section
namespace NPGroupRoute.MaxWeights
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC

variable {k : Type} [Field k] {n : ℕ} {w : Fin n → ℤ} {G : Set (M k n)}

theorem fixed_change {b : (M k n)ˣ} {x : M k n} (hx : Commute (b : M k n) x) :
    changeMat b x = x := by
  rw [changeMat,hx.eq,mul_assoc]
  simp

theorem block_co [Infinite k] (hw : co G w) {b : (M k n)ˣ}
    (hb : block w (b : M k n)) : co (frame G b) w := by
  intro c
  change changeMat b (pt w c) ∈ G
  rw [fixed_change (block_commute.mp hb c)]
  exact hw c

theorem block_dm_pow {u : Fin n → kˣ} {m : ℕ}
    (hu : ∀ i j, w i = w j → u i ^ m = u j ^ m)
    {x : M k n} (hx : block w x) : Commute x ((dm u) ^ m) := by
  rw [dm_pow]
  apply (diag_comm (x:=dm (fun i => u i ^ m)) (by
    intro i j hij
    simp [dm,hij])).mpr
  intro i j hne
  have he : w i = w j := Classical.byContradiction fun h => hne (hx i j h)
  simp only [dm,Matrix.diagonal_apply_eq,hu i j he]

/-- A single exponent works for every member of a maximal weight centralizer. -/
theorem uniform_block_power [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : GroupData G) (hc : WG.closed G) (hw : co G w) (hm : maximal G w) :
    ∃ e : ℕ, 0 < e ∧ ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a ^ e) := by
  obtain ⟨m,hpos,huni⟩ := uniform_diag h hc hm
  refine ⟨p ^ n * m,Nat.mul_pos (pow_pos hp.pos n) hpos,?_⟩
  intro a ha
  have hpow (r : ℕ) : a ^ r ∈ levi G w := by
    induction r with
    | zero => simpa using (levi_group h w).one
    | succ r ih =>
      rw [pow_succ]
      exact ((levi_group h w).group _ ih).2.2 _ ha
  have hA := hpow (p ^ n)
  obtain ⟨b,u,hb,he⟩ :=
    block_diagonalize (h.group _ hA.1).1 hA.2 (power_eigenspaces hp a)
  have hu : dm u ∈ frame G b := by
    change changeMat b (dm u) ∈ G
    rw [← he]
    exact hA.1
  have hconst := huni b u (block_co hw hb) hu
  intro x hx
  rw [pow_mul,he,← change_pow,fixed_change (block_dm_pow hconst hb)]
  exact block_dm_pow hconst hx

theorem exists_frame_power [IsAlgClosed k] {p : ℕ} [CharP k p] (hp : p.Prime)
    (h : GroupData G) (hc : WG.closed G) :
    ∃ (b : (M k n)ˣ) (w : Fin n → ℤ) (e : ℕ),
      co (frame G b) w ∧ 0 < e ∧
        ∀ a ∈ levi (frame G b) w, ∀ x : M k n, block w x → Commute x (a ^ e) := by
  obtain ⟨b,w,hw,hm⟩ := exists_maximal h
  obtain ⟨e,he,hpow⟩ :=
    uniform_block_power hp (frame_group h b) (frame_closed hc b) hw hm
  exact ⟨b,w,e,hw,he,hpow⟩

end NPGroupRoute.MaxWeights
end
end

section
noncomputable section
namespace NPHypFib.MatrixAssembly
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
open NPGroupRoute NPGroupRoute.MaxWeights

variable {k G : Type} [Field k] [Group G] {n : ℕ}
variable {S : Set (M k n)}

/-- Change the matrix realization while keeping the original abstract group. -/
def inFrame (f : G →* (M k n)ˣ) (b : (M k n)ˣ) : G →* (M k n)ˣ where
  toFun x := b⁻¹ * f x * b
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]

theorem inFrame_injective {f : G →* (M k n)ˣ} (hf : Function.Injective f) (b : (M k n)ˣ) :
    Function.Injective (inFrame f b) := by
  intro x y h
  change b⁻¹ * f x * b = b⁻¹ * f y * b at h
  exact hf (mul_left_cancel (mul_right_cancel h))

theorem inFrame_val (f : G →* (M k n)ˣ) (b : (M k n)ˣ) (x : G) :
    (inFrame f b x).val = changeMat b⁻¹ (f x).val := by
  change (b⁻¹ * f x * b).val = _
  rw [Units.val_mul,Units.val_mul,changeMat,inv_inv]

theorem change_forth (b : (M k n)ˣ) (x : M k n) :
    changeMat b (changeMat b⁻¹ x) = x := by
  simpa only [inv_inv] using change_back b⁻¹ x

theorem locus_inFrame (f : G →* (M k n)ˣ) (b : (M k n)ˣ) (N : Subgroup G) :
    locus (inFrame f b) N = frame (locus f N) b := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change changeMat b (inFrame f b x).val ∈ locus f N
    rw [inFrame_val,change_forth]
    exact locus_mem f N hx
  · intro y hy
    change changeMat b y ∈ locus f N at hy
    obtain ⟨x,hx,he⟩ := hy
    refine ⟨x,hx,?_⟩
    change (inFrame f b x).val = y
    change (f x).val = changeMat b y at he
    rw [inFrame_val,he,change_back]

theorem frame_irred (hi : irred S) (hu : units S) (b : (M k n)ˣ) :
    irred (frame S b) := by
  have had (x : M k n) : ad (b⁻¹).val x = changeMat b⁻¹ x := by
    rw [ad,changeMat,Matrix.coe_units_inv b⁻¹]
  have he : frame S b = ad (b⁻¹).val '' S := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨changeMat b x,hx,(had _).trans (change_back b x)⟩
    · rintro _ ⟨x,hx,rfl⟩
      change changeMat b (ad (b⁻¹).val x) ∈ S
      rw [had,change_forth]
      exact hx
  rw [he]
  exact irr_ad hi hu _

theorem inFrame_irred_iff (f : G →* (M k n)ˣ) (b : (M k n)ˣ) (N : Subgroup G) :
    irred (locus (inFrame f b) N) ↔ irred (locus f N) := by
  constructor
  · intro hi
    have hr := frame_irred hi (locus_units (inFrame f b) N) b⁻¹
    rw [locus_inFrame,frame_frame,mul_inv_cancel,frame_one] at hr
    exact hr
  · intro hi
    rw [locus_inFrame]
    exact frame_irred hi (locus_units f N) b

end NPHypFib.MatrixAssembly
end
end

section
noncomputable section
namespace NPHypFib.MatrixAssembly
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC

variable {k G : Type} [Field k] [Group G] {n : ℕ}
variable (f : G →* (M k n)ˣ) {N U : Set (M k n)}

/-- Pull a subgroup of matrices back along the representation. -/
def pull (hN : GroupData N) : Subgroup G where
  carrier := {x | (f x).val ∈ N}
  one_mem' := by
    change (f 1).val ∈ N
    rw [map_one]
    exact hN.one
  mul_mem' := by
    intro x y hx hy
    change (f (x*y)).val ∈ N
    rw [map_mul,Units.val_mul]
    exact (hN.group _ hx).2.2 _ hy
  inv_mem' := by
    intro x hx
    change (f x⁻¹).val ∈ N
    rw [rho_inv]
    exact (hN.group _ hx).2.1

theorem locus_pull (hN : GroupData N) (hng : N ⊆ locus f ⊤) :
    locus f (pull f hN) = N := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx
  · intro a ha
    obtain ⟨x,_,rfl⟩ := hng ha
    exact ⟨x,ha,rfl⟩

theorem pull_normal (hN : GroupData N)
    (hn : ∀ g ∈ locus f ⊤, ∀ x ∈ N, ad g x ∈ N) : (pull f hN).Normal := by
  constructor
  intro x hx a
  change (f (a*x*a⁻¹)).val ∈ N
  rw [map_mul,map_mul,Units.val_mul,Units.val_mul,rho_inv]
  exact hn _ (locus_mem f ⊤ (Subgroup.mem_top a)) (f x).val hx

theorem pull_pGroup (hf : Function.Injective f) (hN : GroupData N)
    {p : ℕ} (hp : ∀ a ∈ N, ∃ r : ℕ, a^(p^r) = 1) :
    pGroup p (pull f hN) := by
  intro x hx
  obtain ⟨r,hr⟩ := hp (f x).val hx
  refine ⟨r,hf ?_⟩
  rw [map_pow,map_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact hr

/-- The connected piece containing U lies in the principal subgroup of the pullback. -/
theorem trivial_piece (hf : Function.Injective f) {p : ℕ}
    (ht : ∀ H : Subgroup G, H.Normal → irred (locus f H) → pGroup p H → H = ⊥)
    (hN : GroupData N) (hng : N ⊆ locus f ⊤)
    (hn : ∀ g ∈ locus f ⊤, ∀ x ∈ N, ad g x ∈ N)
    (hp : ∀ a ∈ N, ∃ r : ℕ, a^(p^r) = 1)
    (hU : GroupData U) (hi : irred U) (hu : U ⊆ N) : U = {1} := by
  let H := pull f hN
  have hH : H.Normal := pull_normal f hN hn
  have hP : pGroup p H := pull_pGroup f hf hN hp
  have he : principal f H = ⊥ := by
    apply ht _ (principal_normal f H hH)
    · rw [principal_locus]
      exact comp_irred (locus_group f H)
    · exact fun x hx => hP x (principal_le f hf H hx)
  apply Set.Subset.antisymm
  · intro a ha
    obtain ⟨x,_,rfl⟩ := hng (hu ha)
    have hx : x ∈ principal f H := by
      change (f x).val ∈ component (locus f (pull f hN))
      rw [locus_pull f hN hng]
      exact ⟨U,hu,hi,hU.one,ha⟩
    rw [he,Subgroup.mem_bot] at hx
    change (f x).val = 1
    rw [hx,map_one,Units.val_one]
  · exact Set.singleton_subset_iff.mpr hU.one

end NPHypFib.MatrixAssembly
end
end

section
noncomputable section
namespace NPGroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

/-- The translates of a principal open containing the identity have a finite subcover. -/
theorem finite_translates (h : GroupData G) (f : P k n) (hf : ev (1 : M k n) f ≠ 0) :
    ∃ S ⊆ G, S.Finite ∧ ∀ x ∈ G, ∃ s ∈ S, ev (s*x) f ≠ 0 := by
  classical
  let R (S : Set (M k n)) := {x | x ∈ G ∧ ∀ s ∈ S, ev (s*x) f = 0}
  let A : Set (Ideal (P k n)) :=
    {J | ∃ S ⊆ G, S.Finite ∧ I (R S) = J}
  have ha : A.Nonempty := ⟨_,∅,Set.empty_subset _,Set.finite_empty,rfl⟩
  obtain ⟨J,⟨S,hs,hsf,rfl⟩,hm⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian (P k n) (P k n)) A ha
  refine ⟨S,hs,hsf,?_⟩
  intro x hx
  by_contra! hn
  have hr : x ∈ R S := ⟨hx,hn⟩
  have hsub : R (insert x⁻¹ S) ⊆ R S := by
    intro y hy
    exact ⟨hy.1,fun s hmem => hy.2 s (Set.mem_insert_of_mem _ hmem)⟩
  have hl : I (R S) ≤ I (R (insert x⁻¹ S)) :=
    fun _ hp => mem_I.mpr fun y hy => mem_I.mp hp y (hsub hy)
  have hA : I (R (insert x⁻¹ S)) ∈ A :=
    ⟨_,Set.insert_subset (h.group _ hx).2.1 hs,hsf.insert _,rfl⟩
  have he := eq_of_le_of_not_lt hl (hm _ hA)
  have hz : MvPolynomial.bind₁ (left x⁻¹) f ∈ I (R S) := by
    rw [he,mem_I]
    intro y hy
    rw [← ev_self,left_eval,show x⁻¹.map (algebraMap k k) = x⁻¹ from rfl]
    exact hy.2 _ (Set.mem_insert _ _)
  have h0 := mem_I.mp hz _ hr
  rw [← ev_self,left_eval,show x⁻¹.map (algebraMap k k) = x⁻¹ from rfl,
    Matrix.nonsing_inv_mul _ (h.det hx)] at h0
  exact hf h0

end NPGroupRoute
end
end

section
/-! On an identity neighborhood, an exponent making all the blocks scalar
can be replaced by its p-part. Use the derivative of B ↦ B^q, which is
invertible at B = 1 for q prime to the characteristic. -/
noncomputable section
namespace NPGroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}
variable {B : Type} [CommRing B]

def powJac (q : ℕ) (b : M B n) : Matrix (IX n) (IX n) B :=
  Matrix.of fun i j => ∑ l ∈ Finset.range q, (b^l) i.1 j.1 * (b^(q-1-l)) j.2 i.2

theorem powJac_one (q : ℕ) :
    powJac q (1 : M k n) = (q:k) • (1 : Matrix (IX n) (IX n) k) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases hi : i = u <;> by_cases hj : j = v
  · subst u; subst v
    simp [powJac]
  · subst u
    simp [powJac,Matrix.one_apply,hj,Ne.symm hj]
  · subst v
    simp [powJac,Matrix.one_apply,hi]
  · simp [powJac,Matrix.one_apply,hi]

theorem powJac_vec (q : ℕ) (b x : M k n) :
    (powJac q b).mulVec (coords x) =
      coords (∑ l ∈ Finset.range q, b^l*(x*b^(q-1-l))) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,powJac,Matrix.of_apply,Finset.sum_mul,coords,
    Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem powJac_comm (q : ℕ) (b x : M k n) :
    (powJac q b).mulVec (coords (b*x-x*b)) = coords (b^q*x-x*b^q) := by
  rw [powJac_vec]
  let F (l : ℕ) := b^l*(x*b^(q-l))
  have h (l : ℕ) (hl : l ∈ Finset.range q) :
      b^l*((b*x-x*b)*b^(q-1-l)) = F (l+1) - F l := by
    have hlt := Finset.mem_range.mp hl
    dsimp only [F]
    rw [Matrix.sub_mul, Matrix.mul_sub,pow_succ b l,show q-(l+1)=q-1-l by omega]
    simp only [Matrix.mul_assoc]
    rw [← pow_succ' b (q-1-l),show q-1-l+1=q-l by omega]
  rw [Finset.sum_congr rfl h,Finset.sum_range_sub]
  simp [F]

theorem jac_commute {q : ℕ} {b x : M k n} (h : (powJac q b).det ≠ 0)
    (hx : Commute x (b^q)) : Commute x b := by
  have hu : IsUnit (powJac q b) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hs : (powJac q b).mulVec (coords (b*x-x*b)) = (powJac q b).mulVec 0 := by
    rw [powJac_comm,hx.eq,sub_self,Matrix.mulVec_zero]
    rfl
  have he := Matrix.mulVec_injective_of_isUnit hu hs
  have h0 : b*x-x*b = 0 := Matrix.ext fun i j => congrFun he (i,j)
  exact (sub_eq_zero.mp h0).symm

theorem map_powJac [Algebra k B] (q : ℕ) (b : M B n) (u : B →ₐ[k] k) :
    (powJac q b).map u = powJac q (b.map u) := by
  have h (m : ℕ) : (b^m).map u = (b.map u)^m := by
    induction m with
    | zero => rw [pow_zero,pow_zero,Matrix.map_one _ (map_zero _) (map_one _)]
    | succ m ih => rw [pow_succ,pow_succ,Matrix.map_mul,ih]
  ext i j
  simp only [Matrix.map_apply,powJac,Matrix.of_apply,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [← h l,← h (q-1-l)]
  rfl

def jacPolynomial (k : Type) [Field k] (n m q : ℕ) : P k n :=
  (powJac q ((genericMatrix k n)^m)).det

theorem jacPolynomial_eval (m q : ℕ) (x : M k n) :
    ev x (jacPolynomial k n m q) = (powJac q (x^m)).det := by
  rw [jacPolynomial,AlgHom.map_det]
  change ((powJac q ((genericMatrix k n)^m)).map (ev (k:=k) x)).det = _
  rw [map_powJac,eval_pow]

theorem local_scalar (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e)) :
    ∃ (d : ℕ) (f : P k n), ev (1 : M k n) f ≠ 0 ∧
      ∀ a ∈ levi G w, ev a f ≠ 0 → ∀ x : M k n, block w x → Commute x (a^(p^d)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨d,q,hq,he'⟩ := Nat.exists_eq_pow_mul_and_not_dvd he.ne' p hp.ne_one
  refine ⟨d,jacPolynomial k n (p^d) q,?_,?_⟩
  · rw [jacPolynomial_eval,one_pow,powJac_one,Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ (fun hz => hq ((CharP.cast_eq_zero_iff k p q).mp hz))
  intro a ha hne x hx
  rw [jacPolynomial_eval] at hne
  apply jac_commute hne
  rw [← pow_mul,← he']
  exact hpow a ha x hx

end NPGroupRoute
end
end

section
noncomputable section
namespace NPGroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

/-- If the identity component is trivial, a translated nonempty irreducible
principal open consists of the identity alone. -/
theorem finite_of_component (h : GroupData G) (hc : component G = {1}) : G.Finite := by
  obtain ⟨p,⟨x,hx,hp⟩,hi⟩ := cut_irred (show G.Nonempty from ⟨1,h.one⟩)
  have hs : cut G p ⊆ G := fun _ hy => hy.1
  let R := (fun y : M k n => x⁻¹*y) '' cut G p
  have hr : R ⊆ G := by
    rintro _ ⟨y,hy,rfl⟩
    exact (h.group _ (h.group _ hx).2.1).2.2 _ hy.1
  have hir : irred R :=
    irr_image hi (units_sub h hs) ((ratMat.const x⁻¹).mul ratMat.id)
  have ho : (1 : M k n) ∈ R := ⟨x,⟨hx,hp⟩,Matrix.nonsing_inv_mul _ (h.det hx)⟩
  let f := MvPolynomial.bind₁ (left x) p
  have he (y : M k n) : ev y f = ev (x*y) p := by
    rw [show f = MvPolynomial.bind₁ (left x) p from rfl,left_eval]
    rfl
  have hf : ev (1 : M k n) f ≠ 0 := by rw [he,mul_one]; exact hp
  obtain ⟨S,hs',hfin,hcover⟩ := finite_translates h f hf
  refine (hfin.image (fun s : M k n => s⁻¹)).subset ?_
  intro y hy
  obtain ⟨s,hsy,hne⟩ := hcover y hy
  rw [he] at hne
  have hxy := (h.group _ hx).2.2 _ ((h.group _ (hs' hsy)).2.2 _ hy)
  have hc' : s*y ∈ component G :=
    ⟨R,hr,hir,ho,_,⟨hxy,hne⟩,Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hx)⟩
  rw [hc,Set.mem_singleton_iff] at hc'
  refine ⟨s,hsy,?_⟩
  have he' := congrArg (fun a : M k n => s⁻¹*a) hc'
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ (h.det (hs' hsy)),mul_one] using he'.symm

theorem component_conj (h : GroupData G) {g : M k n} (hg : IsUnit g.det)
    (hs : ∀ a ∈ G, ad g a ∈ G) {x : M k n} (hx : x ∈ component G) :
    ad g x ∈ component G := by
  refine ⟨ad g '' component G,?_,irr_ad (comp_irred h) (units_sub h comp_sub) g,
    ⟨1,(comp_group h).one,?_⟩,x,hx,rfl⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact hs a (comp_sub ha)
  rw [ad,mul_one,Matrix.mul_nonsing_inv _ hg]

def geomDet (k : Type) [Field k] (n m q : ℕ) : P k n :=
  (∑ i ∈ Finset.range q, ((genericMatrix k n)^m)^i).det

theorem geomDet_eval (x : M k n) (m q : ℕ) :
    ev x (geomDet k n m q) = (∑ i ∈ Finset.range q, (x^m)^i).det := by
  rw [geomDet,AlgHom.map_det,map_sum]
  simp only [map_pow,generic_eval]

theorem geomDet_one {q : ℕ} (hq : (q:k) ≠ 0) (n m : ℕ) :
    ev (1 : M k n) (geomDet k n m q) ≠ 0 := by
  have hsum : (∑ i ∈ Finset.range q, (1 : M k n)^i) = (q:k) • (1 : M k n) := by
    ext i j
    simp [Matrix.sum_apply,Matrix.smul_apply]
  rw [geomDet_eval,one_pow,hsum,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ hq

theorem bounded_exponent (p : ℕ) [Fact p.Prime] [CharP k p] (h : GroupData G) (hi : irred G)
    {e : ℕ} (he : 0 < e) (hpow : ∀ x ∈ G, x^e = 1) :
    ∃ d : ℕ, ∀ x ∈ G, x^(p^d) = 1 := by
  have hprime : p.Prime := Fact.out
  obtain ⟨d,q,hq,hdec⟩ := Nat.exists_eq_pow_mul_and_not_dvd he.ne' p hprime.ne_one
  let m := p^d
  let f := geomDet k n m q
  have hq' : (q:k) ≠ 0 := fun hz => hq ((CharP.cast_eq_zero_iff k p q).mp hz)
  have hf : ¬zero G f :=
    fun hz => geomDet_one hq' n m ((ev_self _ _).trans (hz _ h.one))
  have hlocal (a : M k n) (ha : a ∈ cut G f) : a^m = 1 := by
    have hne := ha.2
    change ev a (geomDet k n m q) ≠ 0 at hne
    rw [geomDet_eval] at hne
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
    have hsum := geom_sum_mul (a^m) q
    have hp : (a^m)^q = 1 := by rw [← pow_mul,show m*q=e from hdec.symm,hpow a ha.1]
    rw [hp,sub_self] at hsum
    exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp hsum)
  have hentry (a : M k n) (i j : Fin n) :
      ev (k:=k) a (((genericMatrix k n)^m - 1) i j) = (a^m - 1) i j := by
    change (ev (k:=k) a).mapMatrix ((genericMatrix k n)^m - 1) i j = _
    rw [map_sub,map_pow,generic_eval,map_one]
  refine ⟨d,?_⟩
  intro x hx
  change x^m = 1
  apply sub_eq_zero.mp
  ext i j
  have hz : zero G (((genericMatrix k n)^m - 1) i j) := by
    apply irr_cut hi hf
    intro a ha
    rw [← ev_self,hentry,hlocal _ ha,sub_self,Matrix.zero_apply]
  have hh := hz x hx
  rw [← ev_self,hentry] at hh
  exact hh

end NPGroupRoute
end
end

section
/-! Generate a subgroup from the p-elements of the block centralizer.
Every block determinant is one on this subgroup, so the scalar-power
hypothesis gives an exponent bound independent of the element. -/
noncomputable section
namespace NPGroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G S : Set (M k n)} {w : Fin n → ℤ}

def generated (S : Set (M k n)) : Set (M k n) :=
  {x | ∀ H : Set (M k n), GroupData H → S ⊆ H → x ∈ H}

theorem gen_sub (h : GroupData G) (hs : S ⊆ G) : generated S ⊆ G :=
  fun _ hx => hx G h hs

theorem sub_gen (S : Set (M k n)) : S ⊆ generated S :=
  fun _ hx _ _ hs => hs hx

theorem gen_group (h : GroupData G) (hs : S ⊆ G) : GroupData (generated S) := by
  refine ⟨fun _ hH _ => hH.one,?_⟩
  intro x hx
  refine ⟨(h.group _ (gen_sub h hs hx)).1,?_,?_⟩
  · exact fun H hH ht => (hH.group _ (hx H hH ht)).2.1
  exact fun y hy H hH ht => (hH.group _ (hx H hH ht)).2.2 _ (hy H hH ht)

theorem gen_ad {g : M k n} (hg : IsUnit g.det) (hs : ∀ a ∈ S, ad g a ∈ S)
    {x : M k n} (hx : x ∈ generated S) : ad g x ∈ generated S := by
  intro H hH ht
  have hi : IsUnit g⁻¹.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hg))
  have hsub : S ⊆ ad g⁻¹ '' H := fun a ha => ⟨_,ht (hs a ha),ad_left hg a⟩
  obtain ⟨y,hy,he⟩ := hx _ (ad_group hH hi) hsub
  rw [← he,ad_right hg]
  exact hy

/-- Retain the rows with weight w i and replace every other row by
the corresponding row of the identity. -/
def slice (w : Fin n → ℤ) (i : Fin n) (a : M k n) : M k n :=
  Matrix.of fun r j => if w r = w i then a r j else (1 : M k n) r j

theorem slice_one (w : Fin n → ℤ) (i : Fin n) : slice w i (1 : M k n) = 1 := by
  ext r j
  simp [slice]

theorem slice_mul {a : M k n} (ha : block w a) (b : M k n) (i : Fin n) :
    slice w i (a*b) = slice w i a * slice w i b := by
  ext r j
  by_cases hr : w r = w i
  · simp only [slice,Matrix.of_apply,ite_eq_left hr,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : w l = w i
    · rw [ite_eq_left hl]
    have hz := ha r l (fun he => hl (he.symm.trans hr))
    rw [hz,zero_mul,zero_mul]
  have hrow (a : M k n) (j : Fin n) : slice w i a r j = (1 : M k n) r j := by
    simp only [slice,Matrix.of_apply,ite_eq_right hr]
  rw [hrow,Matrix.mul_apply]
  simp only [hrow]
  rw [← Matrix.mul_apply,Matrix.one_mul,hrow]

theorem slice_pow {a : M k n} (ha : block w a) (i : Fin n) (m : ℕ) :
    slice w i (a^m) = (slice w i a)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,slice_one]
  | succ m ih => rw [pow_succ' a,slice_mul ha,ih,pow_succ']

def detKernel (G : Set (M k n)) (w : Fin n → ℤ) (i : Fin n) : Set (M k n) :=
  {a | a ∈ levi G w ∧ (slice w i a).det = 1}

theorem detKernel_group [Infinite k] (h : GroupData G) (w : Fin n → ℤ) (i : Fin n) :
    GroupData (detKernel G w i) := by
  have hC := levi_group h w
  refine ⟨⟨hC.one,by rw [slice_one,Matrix.det_one]⟩,?_⟩
  intro a ha
  obtain ⟨hu,hi,hm⟩ := hC.group a ha.1
  refine ⟨hu,⟨hi,?_⟩,?_⟩
  · have he := congrArg Matrix.det (slice_mul ha.1.2 a⁻¹ i)
    rw [Matrix.mul_nonsing_inv _ (hC.det ha.1),slice_one,Matrix.det_one,Matrix.det_mul,
      ha.2,one_mul] at he
    exact he.symm
  intro b hb
  exact ⟨hm b hb.1,by rw [slice_mul ha.1.2,Matrix.det_mul,ha.2,hb.2,one_mul]⟩

def pPart (p : ℕ) (G : Set (M k n)) : Set (M k n) :=
  {u | u ∈ G ∧ ∃ r : ℕ, u^(p^r) = 1}

theorem pPart_det (p : ℕ) [Fact p.Prime] [CharP k p] (G : Set (M k n))
    (w : Fin n → ℤ) (i : Fin n) : pPart p (levi G w) ⊆ detKernel G w i := by
  rintro a ⟨ha,r,hr⟩
  refine ⟨ha,?_⟩
  apply iterateFrobenius_inj k p r
  change (slice w i a).det^(p^r) = (1:k)^(p^r)
  rw [← Matrix.det_pow,← slice_pow ha.2,hr,slice_one,Matrix.det_one,one_pow]

theorem scalar_slice_det {a : M k n} (ha : ∀ x : M k n, block w x → Commute x a)
    (i : Fin n) : (slice w i a).det =
      (a i i)^((Finset.univ.filter fun j => w j = w i).card) := by
  have hd := scalar_diag ha
  have hs : slice w i a = Matrix.diagonal (fun j => if w j = w i then a i i else 1) := by
    ext r j
    by_cases hr : r = j
    · subst j
      by_cases hri : w r = w i
      · simp [slice,hri,scalar_same ha hri]
      simp [slice,hri]
    simp only [slice,Matrix.of_apply,hd _ _ hr,Matrix.one_apply_ne hr,
      Matrix.diagonal_apply_ne _ hr,ite_self]
  rw [hs,Matrix.det_diagonal,← Finset.prod_filter,Finset.prod_const]

theorem scalar_order {a : M k n} (ha : ∀ x : M k n, block w x → Commute x a)
    (hd : ∀ i : Fin n, (slice w i a).det = 1) : a^(Nat.factorial n) = 1 := by
  have he (i : Fin n) : (a i i)^(Nat.factorial n) = 1 := by
    let B := Finset.univ.filter (fun j => w j = w i)
    have hn : 0 < B.card := Finset.card_pos.mpr ⟨i,by simp [B]⟩
    have hl : B.card ≤ n := by simpa using Finset.card_le_univ B
    obtain ⟨q,hq⟩ := Nat.dvd_factorial hn hl
    have h0 := hd i
    rw [scalar_slice_det ha] at h0
    rw [hq,pow_mul,show (a i i)^B.card = 1 from h0,one_pow]
  rw [diag_eq (scalar_diag ha),Matrix.diagonal_pow]
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,Pi.pow_apply,he,Matrix.one_apply_eq]
  rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

theorem pspan_exponent (p : ℕ) [Fact p.Prime] [CharP k p] [Infinite k] (h : GroupData G)
    {e : ℕ} (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e))
    {a : M k n} (ha : a ∈ generated (pPart p (levi G w))) :
    a^(e * Nat.factorial n) = 1 := by
  have hk (i : Fin n) := ha _ (detKernel_group h w i) (pPart_det p G w i)
  have hl : a ∈ levi G w := ha _ (levi_group h w) (fun _ hx => hx.1)
  rw [pow_mul]
  apply scalar_order (hpow a hl)
  intro i
  rw [slice_pow hl.2,Matrix.det_pow,(hk i).2,one_pow]

end NPGroupRoute
end
end

section
noncomputable section
namespace NPGroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

theorem pPart_conj (p : ℕ) (h : GroupData G) {g : M k n} (hg : g ∈ G)
    (hb : ∀ x : M k n, block w x → block w (ad g x)) :
    ∀ a ∈ pPart p (levi G w), ad g a ∈ pPart p (levi G w) := by
  rintro a ⟨ha,r,hr⟩
  have hg' := h.group _ hg
  refine ⟨⟨(h.group _ (hg'.2.2 _ ha.1)).2.2 _ hg'.2.1,hb _ ha.2⟩,r,?_⟩
  rw [ad_nat_pow (h.det hg),hr,ad,mul_one,Matrix.mul_nonsing_inv _ (h.det hg)]

/-- A positive-dimensional source of unipotents unless the p-elements
of the block centralizer already form a finite set. -/
theorem unipotent_piece (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    (h : GroupData G) (hw : co G w) {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e)) :
    ∃ U : Set (M k n), GroupData U ∧ U ⊆ levi G w ∧ irred U ∧
      (∀ u ∈ U, ∃ r : ℕ, u^(p^r) = 1) ∧
      (∀ g ∈ G, (∀ x : M k n, block w x → block w (ad g x) ∧ block w (ad g⁻¹ x)) →
        ∀ u ∈ U, ad g u ∈ U) ∧
      (U = {1} → {u : M k n | u ∈ levi G w ∧ ∃ r : ℕ, u^(p^r) = 1}.Finite) := by
  let S := pPart p (levi G w)
  let K := generated S
  let U := component K
  have hC := levi_group h w
  have hS : S ⊆ levi G w := fun _ hx => hx.1
  have hK : GroupData K := gen_group hC hS
  have hU : GroupData U := comp_group hK
  have hi : irred U := comp_irred hK
  have hExp : ∀ u ∈ U, u^(e * Nat.factorial n) = 1 :=
    fun _ hu => pspan_exponent p h hpow (comp_sub hu)
  obtain ⟨d,hd⟩ := bounded_exponent p hU hi (Nat.mul_pos he (Nat.factorial_pos n)) hExp
  refine ⟨U,hU,comp_sub.trans (gen_sub hC hS),hi,fun u hu => ⟨d,hd u hu⟩,?_,?_⟩
  · intro g hg hb u hu
    have hP : ∀ a ∈ S, ad g a ∈ S := pPart_conj p h hg (fun x hx => (hb x hx).1)
    exact component_conj hK (h.det hg) (fun _ ha => gen_ad (h.det hg) hP ha) hu
  intro hc
  exact (finite_of_component hK hc).subset (sub_gen S)

end NPGroupRoute
end
end

section
noncomputable section
namespace NPGroupRoute.NP
open LiuWeyl LiuWeyl.WY LiuWeyl.WG
open NPGroupRoute.MaxWeights

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem unit_pow_inj (d : ℕ) {a b : kˣ} (h : a ^ (p ^ d) = b ^ (p ^ d)) :
    a = b := by
  apply Units.ext
  apply iterateFrobenius_inj k p d
  rw [iterateFrobenius_def,iterateFrobenius_def,← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val,h]

/-- Frobenius injectivity preserves every character relation defining a diagonal subgroup. -/
theorem dm_mem_of_pow (h : GroupData G) (hc : WG.closed G)
    {u : Fin n → kˣ} {d : ℕ} (hu : (dm u) ^ (p ^ d) ∈ G) : dm u ∈ G := by
  obtain ⟨B,hB⟩ := finite_relations h hc
  have h' := hB 1 (fun i => u i ^ (p ^ d)) u
  rw [frame_one] at h'
  rw [dm_pow] at hu
  apply h' hu
  intro z _ hz
  apply unit_pow_inj p d
  rw [one_pow,← mon_pow]
  exact hz

theorem diag_root [IsAlgClosed k] (h : GroupData G) (hc : WG.closed G)
    {a : M k n} (ha : a ∈ G) (hd : WY.diag a) (d : ℕ) :
    ∃ b ∈ G, WY.diag b ∧ b^(p^d) = a := by
  classical
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ d := pow_pos hp.pos d
  have hne : ∀ i : Fin n, a i i ≠ 0 := by
    have he := h.det ha
    rw [diag_eq hd,Matrix.det_diagonal,isUnit_iff_ne_zero,Finset.prod_ne_zero_iff] at he
    exact fun i => he i (Finset.mem_univ i)
  choose t ht using fun i : Fin n => IsAlgClosed.exists_pow_nat_eq (a i i) hpos
  have ht' (i : Fin n) : t i ≠ 0 := by
    intro he
    apply hne i
    rw [← ht,he,zero_pow hpos.ne']
  let u (i : Fin n) := Units.mk0 (t i) (ht' i)
  have hb : (dm u) ^ (p ^ d) = a := by
    rw [dm,Matrix.diagonal_pow,diag_eq hd]
    exact congrArg Matrix.diagonal (funext fun i => ht i)
  refine ⟨dm u,dm_mem_of_pow p h hc (d:=d) (by rw [hb]; exact ha),?_,hb⟩
  exact fun i j hij => Matrix.diagonal_apply_ne _ hij

theorem intertwine_diag_pow {a b x : M k n} (ha : WY.diag a) (hb : WY.diag b)
    {d : ℕ} (he : a^(p^d)*x = x*b^(p^d)) : a*x = x*b := by
  rw [diag_eq ha,diag_eq hb,Matrix.diagonal_pow,Matrix.diagonal_pow] at he
  rw [diag_eq ha,diag_eq hb]
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (x i j)]
  by_cases hz : x i j = 0
  · rw [hz,mul_zero,mul_zero]
  have h := congrArg (fun A : M k n => A i j) he
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Pi.pow_apply,mul_comm (x i j)] at h
  have h' : a i i = b j j := by
    apply iterateFrobenius_inj k p d
    exact mul_right_cancel₀ hz h
  rw [h']

end NPGroupRoute.NP
end
end

section
noncomputable section
namespace NPGroupRoute.NP
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem ad_eq_iff_intertwine {g h a b : M k n} (hg : IsUnit g.det) (hh : IsUnit h.det) :
    ad g a = ad h b ↔ a*(g⁻¹*h) = (g⁻¹*h)*b := by
  have left : g⁻¹ * ad g a * h = a*(g⁻¹*h) := by
    rw [ad,Matrix.mul_assoc g a,Matrix.nonsing_inv_mul_cancel_left _ _ hg,
      Matrix.mul_assoc a]
  have right : g⁻¹ * ad h b * h = (g⁻¹*h)*b := by
    rw [ad,Matrix.mul_assoc g⁻¹,Matrix.mul_assoc (h*b),Matrix.nonsing_inv_mul _ hh,
      mul_one,← Matrix.mul_assoc]
  rw [← left,← right]
  constructor
  · intro he
    rw [he]
  · intro he
    have undo (y : M k n) : g * (g⁻¹*y*h) * h⁻¹ = y := by
      rw [← Matrix.mul_assoc g,Matrix.mul_nonsing_inv_cancel_left _ _ hg,
        Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hh,mul_one]
    rw [← undo (ad g a),← undo (ad h b),he]

/-- Equality of Frobenius powers implies equality on semisimple matrices,
even when the two diagonalizing bases differ. -/
theorem eq_of_conjugate_diagonal_pow {g h a b : M k n}
    (hg : IsUnit g.det) (hh : IsUnit h.det) (ha : WY.diag a) (hb : WY.diag b)
    {r : ℕ} (he : (ad g a)^(p^r) = (ad h b)^(p^r)) : ad g a = ad h b := by
  rw [ad_nat_pow hg,ad_nat_pow hh] at he
  exact (ad_eq_iff_intertwine hg hh).mpr
    (intertwine_diag_pow p ha hb ((ad_eq_iff_intertwine hg hh).mp he))

/-- A diagonal p-power of a group element lifts through the closed group. -/
theorem lift_diag [IsAlgClosed k] (h : GroupData G) (hc : WG.closed G)
    {a : M k n} (ha : a ∈ G) {d : ℕ} (hd : WY.diag (a^(p^d))) :
    ∃ v ∈ G, v^(p^d) = 1 ∧ WY.diag (v*a) := by
  have hap := pow_mem h ha (p ^ d)
  obtain ⟨b,hb,hdiag,hpow⟩ := diag_root p h hc hap hd d
  have hba : Commute b a := by
    change b*a = a*b
    apply intertwine_diag_pow p hdiag hdiag (d:=d)
    rw [hpow]
    exact ((Commute.refl a).pow_left (p^d)).eq
  have hi : Commute a⁻¹ a := by
    change a⁻¹*a = a*a⁻¹
    rw [Matrix.nonsing_inv_mul _ (h.det ha),Matrix.mul_nonsing_inv _ (h.det ha)]
  let v := b*a⁻¹
  have hv : v ∈ G := (h.group _ hb).2.2 _ (h.group _ ha).2.1
  have hbody : v*a = b := by
    rw [show v = b*a⁻¹ from rfl,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (h.det ha),mul_one]
  have hva : Commute v a := hba.mul_left hi
  have hvb : v^(p^d)*a^(p^d) = a^(p^d) := by
    rw [← hva.mul_pow,hbody,hpow]
  refine ⟨v,hv,?_,by rw [hbody]; exact hdiag⟩
  calc
    _ = v^(p^d)*a^(p^d)*(a^(p^d))⁻¹ := by
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (h.det hap),mul_one]
    _ = 1 := by rw [hvb,Matrix.mul_nonsing_inv _ (h.det hap)]

end NPGroupRoute.NP
end
end

section
noncomputable section
namespace NPGroupRoute.NP
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
variable {G : Set (M k n)} {w : Fin n → ℤ}
variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The finite cover by diagonal translates needs closedness of the Levi
subgroup for extraction of diagonal roots. -/
theorem finite_cover (h : GroupData G) (hc : WG.closed G) {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e))
    (hu : {u : M k n | u ∈ levi G w ∧ ∃ r : ℕ, u^(p^r) = 1}.Finite) :
    ∃ V : Set (M k n), V.Finite ∧ V ⊆ G ∧ ∀ a ∈ levi G w, ∃ v ∈ V, WY.diag (v*a) := by
  let U := {u : M k n | u ∈ levi G w ∧ ∃ r : ℕ, u^(p^r) = 1}
  have hC := levi_group h w
  obtain ⟨d,f,hf,hlocal⟩ := local_scalar p he hpow
  obtain ⟨S,hS,hsf,hcov⟩ := finite_translates hC f hf
  let mul := fun z : M k n × M k n => z.1*z.2
  refine ⟨mul '' (U ×ˢ S),(hu.prod hsf).image mul,?_,?_⟩
  · rintro _ ⟨⟨u,s⟩,⟨hu',hs⟩,rfl⟩
    exact (h.group _ hu'.1.1).2.2 _ (hS hs).1
  intro a ha
  obtain ⟨s,hs,hne⟩ := hcov a ha
  have hsa := (hC.group _ (hS hs)).2.2 _ ha
  have hd := scalar_diag (hlocal _ hsa hne)
  obtain ⟨v,hv,hvp,hdiag⟩ := NP.lift_diag p hC (levi_closed hc w) hsa hd
  exact ⟨v*s,⟨(v,s),⟨⟨hv,d,hvp⟩,hs⟩,rfl⟩,by rw [Matrix.mul_assoc]; exact hdiag⟩

theorem central_trivial (h : GroupData G) (hi : irred G) (hc : WG.closed G)
    (hw : co G w) {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e))
    (U : Set (M k n)) (hu : U.Finite) (hus : U ⊆ G)
    (hcover : ∀ a ∈ levi G w, ∃ u ∈ U, WY.diag (u*a))
    {z : M k n} (hz : z ∈ G) (hcomm : ∀ x ∈ G, Commute z x)
    {r : ℕ} (hzp : z^(p^r) = 1) : z = 1 := by
  classical
  obtain ⟨q,hq,hq'⟩ := avoid_finite h hu.toFinset
    (fun u hmem => hus (hu.mem_toFinset.mp hmem))
  have hq0 : ¬zero (levi G w) q :=
    fun heq => hq ((ev_self _ _).trans (heq _ (levi_group h w).one))
  obtain ⟨f,hf,ho⟩ := open_blocks_np h hi hc hw he hpow hq0
  have hdiag (x : M k n) (hx : x ∈ G) (hfx : ev x f ≠ 0) :
      ∃ g ∈ G, ∃ a : M k n, WY.diag a ∧ ad g a = x := by
    obtain ⟨g,hg,a,⟨ha,hne,_⟩,rfl⟩ := ho x hx hfx
    obtain ⟨u,hu',hd⟩ := hcover a ha
    exact ⟨g,hg,a,hq' a ha.1 hne ⟨u,hu.mem_toFinset.mpr hu',hd⟩,rfl⟩
  obtain ⟨x,hx,hfx,hfz⟩ := translated_meet h hi hf hz
  obtain ⟨g,hg,a,ha,hax⟩ := hdiag x hx hfx
  obtain ⟨j,hj,b,hb,hbz⟩ := hdiag _ ((h.group _ hz).2.2 _ hx) hfz
  have heq : ad j b = ad g a := by
    apply eq_of_conjugate_diagonal_pow p (h.det hj) (h.det hg) hb ha (r:=r)
    rw [hbz,hax,(hcomm x hx).mul_pow,hzp,one_mul]
  have hzx : z*x = x := hbz.symm.trans (heq.trans hax)
  calc
    z = z*x*x⁻¹ := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (h.det hx),mul_one]
    _ = 1 := by rw [hzx,Matrix.mul_nonsing_inv _ (h.det hx)]

theorem central_of_finite (h : GroupData G) (hi : irred G) (hc : WG.closed G)
    (hw : co G w) {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi G w, ∀ x : M k n, block w x → Commute x (a^e))
    (hu : {u : M k n | u ∈ levi G w ∧ ∃ r : ℕ, u^(p^r) = 1}.Finite)
    {z : M k n} (hz : z ∈ G) (hcomm : ∀ x ∈ G, Commute z x)
    {r : ℕ} (hzp : z^(p^r) = 1) : z = 1 := by
  obtain ⟨V,hvf,hvs,hcov⟩ := NP.finite_cover p h hc he hpow hu
  exact NP.central_trivial p h hi hc hw he hpow V hvf hvs hcov hz hcomm hzp

end NPGroupRoute.NP
end
end

section
/-! Algebraic actions on a stable subspace and its quotient, and the
compatibility of p-powers with an extension of two trivial actions. -/
noncomputable section
namespace NPGroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG NPHypFib
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {V : Type} [AddCommGroup V] [Module k V] {E : Submodule k V}

theorem sub_rep (h : GroupData G) (ρ : Rep G V) (hE : Stable ρ E) :
    ∃ σ : Rep G E, ∀ a ∈ G, ∀ v : E, (σ.act a v : V) = ρ.act a v := by
  classical
  let F : M k n → Module.End k E := fun g =>
    if hg : g ∈ G then (ρ.act g).restrict (hE g hg) else 0
  have hf (g : M k n) (hg : g ∈ G) (v : E) : (F g v : V) = ρ.act g v := by
    simp only [F,dif_pos hg] <;> rfl
  refine ⟨⟨F,?_,?_,?_⟩,hf⟩
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [hf _ h.one,ρ.one] <;> rfl
  · intro a ha b hb
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (F (a*b) v : V) = (F a (F b v) : V)
    rw [hf _ ((h.group _ ha).2.2 _ hb),hf a ha,hf b hb,ρ.mul a ha b hb] <;> rfl
  intro v l
  obtain ⟨f,hf'⟩ := l.exists_extend
  obtain ⟨P,hP,he⟩ := ρ.reg v.val f
  refine ⟨P,hP,?_⟩
  intro g hg
  rw [he g hg]
  change f (ρ.act g v.val) = l (F g v)
  rw [← hf g hg v,← hf'] <;> rfl

theorem quot_rep (h : GroupData G) (ρ : Rep G V) (hE : Stable ρ E) :
    ∃ σ : Rep G (V ⧸ E), ∀ a ∈ G, ∀ v : V, σ.act a (E.mkQ v) = E.mkQ (ρ.act a v) := by
  classical
  let F : M k n → Module.End k (V ⧸ E) := fun g =>
    if hg : g ∈ G then E.mapQ E (ρ.act g) (fun x hx => hE g hg x hx) else 0
  have hf (g : M k n) (hg : g ∈ G) (v : V) : F g (E.mkQ v) = E.mkQ (ρ.act g v) := by
    simp only [F,dif_pos hg] <;> rfl
  refine ⟨⟨F,?_,?_,?_⟩,hf⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := E.mkQ_surjective x
    rw [hf _ h.one,ρ.one] <;> rfl
  · intro a ha b hb
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := E.mkQ_surjective x
    change F (a*b) (E.mkQ v) = F a (F b (E.mkQ v))
    rw [hf _ ((h.group _ ha).2.2 _ hb),hf b hb,hf a ha,ρ.mul a ha b hb] <;> rfl
  intro x l
  obtain ⟨v,rfl⟩ := E.mkQ_surjective x
  obtain ⟨P,hP,he⟩ := ρ.reg v (l.comp E.mkQ)
  refine ⟨P,hP,?_⟩
  intro g hg
  rw [he g hg]
  change l (E.mkQ (ρ.act g v)) = l (F g (E.mkQ v))
  rw [hf g hg]

theorem act_nat_pow (h : GroupData G) (ρ : Rep G V) {a : M k n} (ha : a ∈ G) (m : ℕ) :
    ρ.act (a^m) = (ρ.act a)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,ρ.one]
  | succ m ih => rw [pow_succ,pow_succ,ρ.mul _ (pow_mem h ha m) _ ha,ih]

theorem fix_longer (h : GroupData G) (ρ : Rep G V) {a : M k n} (ha : a ∈ G)
    {p r : ℕ} (he : ρ.act (a^(p^r)) = 1) (s : ℕ) :
    ρ.act (a^(p^(r+s))) = 1 := by
  rw [pow_add,pow_mul,act_nat_pow h ρ (pow_mem h ha _),he,one_pow]

theorem fix_extension (p : ℕ) [CharP k p] (h : GroupData G) (ρ : Rep G V)
    {b : M k n} (hb : b ∈ G) (hs : ∀ v ∈ E, ρ.act b v = v)
    (hq : ∀ v : V, E.mkQ (ρ.act b v) = E.mkQ v) : ρ.act (b^p) = 1 := by
  apply LinearMap.ext
  intro v
  have hd : ρ.act b v - v ∈ E := by
    rw [← E.ker_mkQ,LinearMap.mem_ker,map_sub,hq,sub_self]
  have hstep (j : ℕ) : ρ.act (b^j) v = v + (j:k) • (ρ.act b v - v) := by
    induction j with
    | zero => simp [ρ.one]
    | succ j ih =>
      rw [pow_succ',ρ.mul _ hb _ (pow_mem h hb j),Module.End.mul_apply,ih,
        map_add,map_smul,hs _ hd,Nat.cast_succ,add_smul,one_smul]
      abel
  rw [hstep,CharP.cast_eq_zero k p,zero_smul,add_zero] <;> rfl

theorem nat_rep (G : Set (M k n)) :
    ∃ σ : Rep G (Fin n → k), ∀ a, σ.act a = Matrix.mulVecLin a := by
  refine ⟨⟨Matrix.mulVecLin,Matrix.mulVecLin_one,fun a _ b _ => Matrix.mulVecLin_mul a b,?_⟩,
    fun _ => rfl⟩
  intro v l
  let f (i : Fin n) (a : M k n) := (∑ j, a i j * v j) * l (Pi.single i 1)
  have hr (i : Fin n) : rational (f i) :=
    (rat_sum Finset.univ (fun j (a : M k n) => a i j * v j)
      (fun j => (rat_entry i j).mul (rat_const (v j)))).mul (rat_const _)
  refine ⟨_,rat_sum Finset.univ f hr,?_⟩
  intro a _
  have he (x : Fin n → k) : x = ∑ i, x i • (Pi.single i (1:k)) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have hh := congrArg l (he (Matrix.mulVecLin a v))
  simp only [map_sum,map_smul,smul_eq_mul,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] at hh
  exact hh.symm

end NPGroupRoute
end
end

section
/-! The intersection of the kernels of the simple algebraic representations
acts unipotently on every finite-dimensional representation. -/
noncomputable section
namespace NPGroupRoute
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC NPHypFib
variable {k : Type} [Field k] {n : ℕ} {G U : Set (M k n)}

def simpleKernel (G : Set (M k n)) : Set (M k n) :=
  {a | a ∈ G ∧ ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [Nontrivial V] (ρ : Rep G V), Simple ρ → ρ.act a = 1}

theorem kernel_group (h : GroupData G) : GroupData (simpleKernel G) := by
  refine ⟨⟨h.one,?_⟩,?_⟩
  · intro V _ _ _ _ ρ _
    exact ρ.one
  intro a ha
  obtain ⟨hu,hi,hm⟩ := h.group a ha.1
  refine ⟨hu,⟨hi,?_⟩,?_⟩
  · intro V _ _ _ _ ρ hs
    have he := ρ.mul a ha.1 a⁻¹ hi
    rw [Matrix.mul_nonsing_inv _ (h.det ha.1),ρ.one,ha.2 V ρ hs,one_mul] at he
    exact he.symm
  intro b hb
  refine ⟨hm _ hb.1,?_⟩
  intro V _ _ _ _ ρ hs
  rw [ρ.mul a ha.1 b hb.1,ha.2 V ρ hs,hb.2 V ρ hs,one_mul]

theorem kernel_normal (h : GroupData G) {g a : M k n} (hg : g ∈ G)
    (ha : a ∈ simpleKernel G) : ad g a ∈ simpleKernel G := by
  have hi := (h.group _ hg).2.1
  have hm := (h.group _ hg).2.2 _ ha.1
  refine ⟨(h.group _ hm).2.2 _ hi,?_⟩
  intro V _ _ _ _ ρ hs
  rw [ad,ρ.mul _ hm _ hi,ρ.mul g hg a ha.1,ha.2 V ρ hs,mul_one,← ρ.mul _ hg _ hi,
    Matrix.mul_nonsing_inv _ (h.det hg),ρ.one]

theorem kernel_fix_aux (p : ℕ) [CharP k p] (h : GroupData G) {a : M k n}
    (ha : a ∈ simpleKernel G) (m : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Rep G V),
      Module.finrank k V ≤ m → ∃ r : ℕ, ρ.act (a^(p^r)) = 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ _ ρ hdim
    rcases subsingleton_or_nontrivial V with hV|hV
    · exact ⟨0,LinearMap.ext fun _ => Subsingleton.elim _ _⟩
    by_cases hs : Simple ρ
    · exact ⟨0,by rw [pow_zero,pow_one]; exact ha.2 V ρ hs⟩
    unfold Simple at hs
    push Not at hs
    obtain ⟨E,hE,hn,ht⟩ := hs
    have hn' : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hn
    have hdimE : Module.finrank k E < m := lt_of_lt_of_le (Submodule.finrank_lt ht) hdim
    have hdimQ : Module.finrank k (V ⧸ E) < m := by
      have hadd := E.finrank_quotient_add_finrank
      have hpos : 0 < Module.finrank k E := Module.finrank_pos
      omega
    obtain ⟨σ,hσ⟩ := sub_rep h ρ hE
    obtain ⟨τ,hτ⟩ := quot_rep h ρ hE
    obtain ⟨r,hr⟩ := ih _ hdimE E σ le_rfl
    obtain ⟨s,hs'⟩ := ih _ hdimQ (V ⧸ E) τ le_rfl
    let b := a^(p^(r+s))
    have hb : b ∈ G := pow_mem h ha.1 _
    have hσ' : σ.act b = 1 := fix_longer h σ ha.1 hr s
    have hτ' : τ.act b = 1 := by
      dsimp only [b]
      rw [Nat.add_comm r s]
      exact fix_longer h τ ha.1 hs' r
    have he (v : V) (hv : v ∈ E) : ρ.act b v = v := by
      have eq := hσ b hb ⟨v,hv⟩
      rw [hσ'] at eq
      exact eq.symm
    have hq (v : V) : E.mkQ (ρ.act b v) = E.mkQ v := by
      have eq := hτ b hb v
      rw [hτ'] at eq
      exact eq.symm
    refine ⟨r+s+1,?_⟩
    rw [pow_succ p (r+s),pow_mul a]
    exact fix_extension p h ρ hb he hq

theorem kernel_unipotent (p : ℕ) [CharP k p] (h : GroupData G) {a : M k n}
    (ha : a ∈ simpleKernel G) : ∃ r : ℕ, a^(p^r) = 1 := by
  obtain ⟨σ,hσ⟩ := nat_rep G
  obtain ⟨r,hr⟩ := kernel_fix_aux p h ha _ (Fin n → k) σ le_rfl
  refine ⟨r,?_⟩
  rw [hσ] at hr
  apply Matrix.mulVec_injective
  funext v
  change (a^(p^r)).mulVecLin v = (1 : M k n).mulVecLin v
  rw [hr,Matrix.mulVecLin_one] <;> rfl

theorem normal_from_simple (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (_hu : GroupData U) (hs : U ⊆ G)
    (hsimp : ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [Nontrivial V] (ρ : Rep G V), Simple ρ → Fixing ρ U) :
    ∃ N : Set (M k n), GroupData N ∧ U ⊆ N ∧ N ⊆ G ∧
      (∀ g ∈ G, ∀ x ∈ N, ad g x ∈ N) ∧
      (∀ a ∈ N, ∃ r : ℕ, a^(p^r) = 1) := by
  refine ⟨simpleKernel G,kernel_group h,?_,fun _ hx => hx.1,
    fun _ hg _ hx => kernel_normal h hg hx,fun _ hx => kernel_unipotent p h hx⟩
  intro a ha
  refine ⟨hs ha,?_⟩
  intro V _ _ _ _ ρ hρ
  exact LinearMap.ext (hsimp V ρ hρ a ha)

end NPGroupRoute
end
end

section
noncomputable section
namespace NPHypFib.MatrixAssembly
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
open NPGroupRoute NPGroupRoute.MaxWeights

variable {k G : Type} [Field k] [Group G] {n : ℕ}

/-- Assembly in a fixed basis with a cocharacter and uniform exponent. -/
theorem central_in_basis_np [IsAlgClosed k] (hs : SimpleFixNP k)
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : G →* (M k n)ˣ) (hf : Function.Injective f)
    (hi : irred (locus f ⊤)) (hc : WG.closed (locus f ⊤))
    (ht : ∀ H : Subgroup G, H.Normal → irred (locus f H) → pGroup p H → H = ⊥)
    {w : Fin n → ℤ} (hw : co (locus f ⊤) w) {e : ℕ} (he : 0 < e)
    (hpow : ∀ a ∈ levi (locus f ⊤) w, ∀ x : M k n, block w x → Commute x (a^e))
    (z : G) (hcomm : ∀ x : G, Commute x z) (hzp : ∃ r : ℕ, z^(p^r) = 1) : z = 1 := by
  have h := locus_group f ⊤
  obtain ⟨U,hU,hsub,hui,hpu,hstable,hfinite⟩ := unipotent_piece p h hw he hpow
  have hsimp := hs p n (locus f ⊤) w e U h hi hc hw he hpow hU hsub hui hpu hstable
  obtain ⟨N,hN,hun,hng,hn,hpn⟩ :=
    normal_from_simple p h hU (fun _ hu => (hsub hu).1) hsimp
  have htriv := trivial_piece f hf ht hN hng hn hpn hU hui hun
  have hz := locus_mem f ⊤ (Subgroup.mem_top z)
  have hcomm' : ∀ x ∈ locus f ⊤, Commute (f z).val x := by
    rintro _ ⟨x,_,rfl⟩
    change (f z).val * (f x).val = (f x).val * (f z).val
    rw [← Units.val_mul,← Units.val_mul,← map_mul,← map_mul,(hcomm x).eq]
  obtain ⟨r,hr⟩ := hzp
  have hz' : (f z).val ^ (p^r) = 1 := by
    rw [← Units.val_pow_eq_pow_val,← map_pow,hr,map_one,Units.val_one]
  apply hf
  rw [map_one]
  apply Units.ext
  exact NPGroupRoute.NP.central_of_finite p h hi hc hw he hpow (hfinite htriv) hz hcomm' hz'

end NPHypFib.MatrixAssembly

namespace NPHypFib
open LiuWeyl LiuWeyl.WY LiuWeyl.WG LiuWeyl.WC
open NPGroupRoute NPGroupRoute.MaxWeights MatrixAssembly

theorem matrixClaimNP_of_simpleFixNP (k : Type) [Field k] [IsAlgClosed k]
    (hs : SimpleFixNP k) : MatrixClaimNP k := by
  intro G _ n _ f hf hprime hi hc ht z hcomm hzp
  let : Fact (ringChar k).Prime := ⟨hprime⟩
  obtain ⟨b,w,e,hw,he,hpow⟩ := exists_frame_power hprime (locus_group f ⊤) hc
  let g := inFrame f b
  have hgf : locus g ⊤ = frame (locus f ⊤) b := locus_inFrame f b ⊤
  have hgi : irred (locus g ⊤) := (inFrame_irred_iff f b ⊤).mpr hi
  have hgc : WG.closed (locus g ⊤) := by
    rw [hgf]
    exact frame_closed hc b
  have hgt : ∀ H : Subgroup G, H.Normal → irred (locus g H) →
      pGroup (ringChar k) H → H = ⊥ :=
    fun H hn hir => ht H hn ((inFrame_irred_iff f b H).mp hir)
  rw [← hgf] at hw hpow
  exact central_in_basis_np hs (ringChar k) g (inFrame_injective hf b)
    hgi hgc hgt hw he hpow z hcomm hzp

end NPHypFib
end
end

set_option maxHeartbeats 2500000 in
theorem Conjectures.LanglandsBridges.V4GeometricNormalPSubgroups : (by
  classical
  exact
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      (k : Type) [Field k] [IsAlgClosed k] [Algebra O k]
      (A : Type) [CommRing A] [HopfAlgebra O A],
      let P := WithConv (A →ₐ[O] k)
      let ev := fun (x : Pˣ) {n : ℕ} (c : Fin n → k) (a : Fin n → A) =>
        ∑ i, c i * x.val.ofConv (a i)
      let closed := fun (N : Subgroup Pˣ) =>
        ∀ y : Pˣ, (∀ (n : ℕ) (c : Fin n → k) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0) → ev y c a = 0) → y ∈ N
      let connected := fun (N : Subgroup Pˣ) =>
        ∀ (n : ℕ) (c : Fin n → k) (a : Fin n → A), (∀ x ∈ N, ev x c a = 0 ∨ ev x c a = 1) →
          (∀ x ∈ N, ev x c a = 0) ∨ (∀ x ∈ N, ev x c a = 1)
      let unipotent := fun (N : Subgroup Pˣ) =>
        ∀ x ∈ N, ∃ r : ℕ, x ^ (ringChar k ^ r) = 1
      Algebra.Smooth O A →
      (∀ e : TensorProduct O k A, e * e = e → e = 0 ∨ e = 1) →
      (∀ N : Subgroup Pˣ, N.Normal → closed N → connected N → unipotent N → N = ⊥) →
      ∀ N : Subgroup Pˣ, N.Normal → unipotent N → N = ⊥) := by
  classical
  intro O _ _ _ k _ _ _ A _ _ P ev closed connected unipotent hsm hc hrad
  have : IsDomain (TensorProduct O k A) := NPHypFib.domain_fibre O A k hc
  have hm : NPHypFib.MatrixClaimNP k :=
    NPHypFib.matrixClaimNP_of_simpleFixNP k (NPHypFib.simple_fix_np k)
  exact NPHypFib.noNormalHopfNP (R := O) (A := A) (k := k) hm hrad
