import Conjectures.Bsd.ShaAvCoarsePoincareReduction.M02PoincareReduction

/-!
Isolated port part 3/3 (17 upstream modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareReduction

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Class ===
section
/-!
# Twist classes and period

The period divides every finite orbit size, by tracing. Also restrict the action
to automorphisms over a number field: relative orbit size multiplied by absolute
field degree bounds full orbit size.

Adapted from `ShaFiniteness.Descent.Class`, `ShaFiniteness.Twist.Hard`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K : Amb} {X : Type*} [AddCommGroup X]

namespace GAction

variable (A : GAction F X)

lemma boundary_apply (x : X) (g) : A.boundary x g = A.act g x - x := rfl

lemma mkClass_eq_zero (a : fixer F → X) :
    A.mkClass a = 0 ↔ ∃ x, A.boundary x = a :=
  QuotientAddGroup.eq_zero_iff _

lemma mkClass_boundary (x : X) : A.mkClass (A.boundary x) = 0 :=
  (A.mkClass_eq_zero _).mpr ⟨x,rfl⟩

end GAction

namespace Twist

variable {A : GAction F X} (T : Twist A) {x : X} {n : ℕ}

lemma toClass_eq_iff (U : Twist A) :
    T.toClass = U.toClass ↔ ∃ x, A.boundary x = T.coc - U.coc := by
  rw [← sub_eq_zero, toClass, toClass, ← map_sub, A.mkClass_eq_zero]

lemma period_dvd_iff :
    T.period ∣ n ↔ ∃ x, ∀ g, n • T.coc g = A.act g x - x := by
  rw [period, addOrderOf_dvd_iff_nsmul_eq_zero, toClass, ← map_nsmul, A.mkClass_eq_zero]
  refine exists_congr fun x => ?_
  rw [eq_comm, funext_iff]
  rfl

lemma Killed.dvd {T : Twist A} (k : T.Killed n) : T.period ∣ n :=
  T.period_dvd_iff.mpr ⟨0, fun g => by rw [k, A.act_zero, sub_zero]⟩

lemma period_dvd_orbit (h : (T.orbit F x).Finite) :
    T.period ∣ (T.orbit F x).ncard := by
  have mem (g : fixer F) (y) (hy : y ∈ h.toFinset) : T.act g y ∈ h.toFinset :=
    h.mem_toFinset.mpr (T.act_mem_orbit g g.property (h.mem_toFinset.mp hy))
  rw [← h.coe_toFinset, Set.ncard_coe_finset, T.period_dvd_iff]
  refine ⟨-∑ y ∈ h.toFinset, y, fun g => ?_⟩
  have e : ∑ y ∈ h.toFinset, T.act g y = ∑ y ∈ h.toFinset, y :=
    Finset.sum_bij _ (mem g) (fun _ _ _ _ hxy => T.act_injective g hxy)
      (fun y hy => ⟨_, mem g⁻¹ y hy, T.act_act_inv ..⟩) (fun _ _ => rfl)
  simp only [T.act_apply, Finset.sum_add_distrib, Finset.sum_const] at e
  rw [A.act_neg, neg_sub_neg, eq_sub_iff_add_eq, ← A.actHom_apply, map_sum]
  exact e

lemma period_pos : 0 < T.period := by
  have h := T.smooth_zero.finite_orbit F
  exact Nat.pos_of_dvd_of_pos (T.period_dvd_orbit h) (T.card_orbit_pos h)

lemma period_le_orbit (h : (T.orbit F x).Finite) :
    T.period ≤ (T.orbit F x).ncard :=
  Nat.le_of_dvd (T.card_orbit_pos h) (T.period_dvd_orbit h)

lemma period_le_finrank [NumberField K] (h : T.Defined K x) :
    T.period ≤ finrank ℚ K :=
  (T.period_le_orbit (h.smooth.finite_orbit F)).trans (h.card_orbit_le F)

lemma hard {r : ℝ} (h : r ≤ T.period) : T.Hard r := by
  intro x S horb
  have sub : T.orbit F x ⊆ (S : Set X) := by
    rintro _ ⟨g, _, rfl⟩
    exact horb g
  have fin := S.finite_toSet.subset sub
  apply h.trans
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  exact (T.period_le_orbit fin).trans (Set.ncard_le_ncard sub S.finite_toSet)

lemma Hard.mono {T : Twist A} {r r' : ℝ} (h : T.Hard r) (hr : r' ≤ r) : T.Hard r' :=
  fun x S hx => hr.trans (h x S hx)

lemma toClass_shift (x hx) : (T.shift x hx).toClass = T.toClass := by
  rw [toClass, shift_coc, map_sub, A.mkClass_boundary, sub_zero, toClass]

lemma scale_toClass (n : ℤ) : (T.scale n).toClass = n • T.toClass := by
  have : (T.scale n).coc = n • T.coc := funext (T.scale_coc n)
  rw [toClass, this, map_zsmul, toClass]

lemma scale_period (n : ℤ) :
    (T.scale n).period = T.period / T.period.gcd n.natAbs := by
  have ht : IsOfFinAddOrder T.toClass := addOrderOf_pos_iff.mp T.period_pos
  unfold period
  rw [scale_toClass, ← ht.addOrderOf_nsmul, ← natCast_zsmul T.toClass, Int.natCast_natAbs]
  rcases abs_choice n with h|h
  · rw [h]
  · rw [h, neg_smul, addOrderOf_neg]

lemma period_le_scale {n : ℤ} (hn : n ≠ 0) :
    T.period ≤ n.natAbs * (T.scale n).period := by
  rw [scale_period]
  have : T.period.gcd n.natAbs ≤ n.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Nat.gcd_dvd_right ..)
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left T.period n.natAbs)).symm.le.trans
    (Nat.mul_le_mul_right _ this)

end Twist

/-- A small set of automorphisms representing all cosets over the extension. -/
lemma exists_reps (F K : Amb) [NumberField K] :
    ∃ R : Finset (fixer F), R.card ≤ finrank ℚ K ∧
      ∀ g : fixer F, ∃ r ∈ R, Fixes (r⁻¹ * g).val K := by
  classical
  let f (g : fixer F) := embC K g.val
  refine ⟨Finset.univ.image (Function.invFun f), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, AlgHom.card]
  · intro g
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (f g)),
      embC_eq.mp (Function.invFun_eq (f := f) ⟨g,rfl⟩)⟩

namespace Twist

variable {A : GAction F X} {r : ℝ}

lemma Hard.le_mul_card {T : Twist A} (hard : T.Hard r)
    (K : Amb) [NumberField K] (S : Finset X) (x : X)
    (h : ∀ g : fixer F, Fixes g.val K → T.act g x ∈ S) :
    r ≤ (finrank ℚ K : ℝ) * S.card := by
  classical
  obtain ⟨R, hc, hf⟩ := exists_reps F K
  refine (hard x ((R ×ˢ S).image (fun z => T.act z.1 z.2)) (fun g => ?_)).trans ?_
  · obtain ⟨r, hr, hg⟩ := hf g
    exact Finset.mem_image.mpr ⟨(r,_), Finset.mem_product.mpr ⟨hr, h _ hg⟩,
      by dsimp; rw [← T.act_mul, mul_inv_cancel_left]⟩
  · rw [← Nat.cast_mul, Nat.cast_le]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right _ hc

lemma not_hard (T : Twist A) (K : Amb) [NumberField K] (S : Finset X) (x : X)
    (h : ∀ g : fixer F, Fixes g.val K → T.act g x ∈ S)
    (hr : (finrank ℚ K : ℝ) * S.card < r) :
    ¬ T.Hard r :=
  fun hard => hr.not_ge (hard.le_mul_card K S x h)

end Twist

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Class ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Product ===
section

namespace SAV.PV

set_option maxHeartbeats 1200000 in
theorem prod_hyper (X Y : PV) :
    (X.prod Y).hyper =
      (X.prod Y).pull X Prod.fst X.hyper * (X.prod Y).pull Y Prod.snd Y.hyper :=
  Eq.symm ((X.prod Y).eq_hyper fun i =>
    Line.mul_mem
      (Line.comp_mem (X.var_mem_Γ (ofLex i).1) (X.reg_fst Y))
      (Line.comp_mem (Y.var_mem_Γ (ofLex i).2) (X.reg_snd Y)))

variable {X Y Z : PV}

theorem pull_prod_hyper {f : Z → X} {g : Z → Y} (hf : Z.Reg X f) (hg : Z.Reg Y g) :
    Z.pull (X.prod Y) (fun z => (f z, g z)) (X.prod Y).hyper =
      Z.pull X f X.hyper * Z.pull Y g Y.hyper := by
  rw [prod_hyper, map_mul, ← pull_comp (X.reg_fst Y) (hf.pair hg),
    ← pull_comp (X.reg_snd Y) (hf.pair hg)]
  rfl

@[simp] theorem pull_prod_hyper_left (X Y : PV) (y : Y) :
    X.pull (X.prod Y) (fun x => (x, y)) (X.prod Y).hyper = X.hyper := by
  simpa using pull_prod_hyper (Reg.id X) (Reg.const X Y y)

@[simp] theorem pull_prod_hyper_right (X Y : PV) (x : X) :
    Y.pull (X.prod Y) (fun y => (x, y)) (X.prod Y).hyper = Y.hyper := by
  simpa using pull_prod_hyper (Reg.const Y X x) (Reg.id Y)

set_option maxHeartbeats 1200000 in
theorem sub_hyper (X : PV) {s : Set X} (h : X.IsClosed s) :
    (X.sub h).hyper = (X.sub h).pull X Subtype.val X.hyper :=
  Eq.symm ((X.sub h).eq_hyper fun i => Line.comp_mem (X.var_mem_Γ i) (X.reg_val h))

theorem pull_sub_hyper {f : X → Y} (hf : X.Reg Y f)
    {s : Set Y} (h : Y.IsClosed s) (mem : ∀ x, f x ∈ s) :
    X.pull (Y.sub h) (fun x => ⟨f x, mem x⟩) (Y.sub h).hyper = X.pull Y f Y.hyper := by
  rw [sub_hyper, ← pull_comp (Y.reg_val h) (hf.subtype_mk h mem)]
  rfl

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.Line.Product ===

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.PicBound ===
section
/-!
# A Picard group bound

For an isogeny of AVs, the number of line classes of order dividing two becoming
trivial on pullback is at most the size of the kernel. Use the characters of the
kernel from translation of trivializations. The order condition is a convenience
so only elementary descent (of square roots) is needed.
-/


namespace SAV.PV.Line

variable {X Y : PV} {L : X.Line} {s t : X → ℂ}

theorem ratio_const (hs : s ∈ L.Γ) (ht : L.Unit t) (hX : X.Irred) (x y : X) :
    s x / t x = s y / t y := by
  have h := div_mem hs ht.mem ht.ne
  rw [div_self'] at h
  exact eq_of_mem_one h hX x y

variable {φ : Y → X}

/-- Descent of a trivialization, given the line is trivial. -/
theorem unit_of_comp_trivial (hY : Y.Irred) (r : Y.Reg X φ)
    (hsur : Function.Surjective φ) (hs : (Y.pull X φ L).Unit (s ∘ φ)) (h : X.cls L = 1) :
    L.Unit s := by
  obtain ⟨t, ht⟩ := cls_eq_one_iff.mp h
  obtain ⟨y⟩ := hY.toNonempty
  let a := s (φ y) / t (φ y)
  have ha : a ≠ 0 := div_ne_zero (hs.ne y) (ht.ne _)
  have : s = a • t := by
    funext x
    obtain ⟨z, rfl⟩ := hsur x
    exact (div_eq_iff (ht.ne _)).mp (ratio_const hs.mem (ht.comp r) hY z y)
  rw [this]
  exact ht.smul ha

/-- Descent of a trivialization, given the square is trivial. -/
theorem unit_of_comp_sq (hY : Y.Irred) (r : Y.Reg X φ)
    (hsur : Function.Surjective φ) (hs : (Y.pull X φ L).Unit (s ∘ φ))
    (h : X.cls L ^ 2 = 1) : L.Unit s := by
  rw [← map_pow] at h
  have hsq : (L ^ 2).Unit (s ^ 2) :=
    unit_of_comp_trivial hY r hsur ((hs.pow 2).cast (map_pow ..).symm) h
  have hne (x : X) : s x ≠ 0 := (hsur x).elim fun y e ↦ e ▸ hs.ne y
  refine ⟨fun x ↦ ?_, hne⟩
  obtain ⟨u, hu, hux⟩ := L.exists_frame x
  rw [hu.test hux]
  apply regAt_of_sq_of_comp r hsur (div_ne_zero (hne _) hux)
  · rw [div_pow]
    exact ((hu.pow 2).test (pow_ne_zero 2 hux)).mp (hsq.regAt x)
  · rintro y rfl
    exact ((hu.comp r).test hux).mp (hs.regAt y)

end SAV.PV.Line

namespace SAV.AV

open PV

theorem pic_bound {X Y : AV} (φ : Y →+ X) (r : Y.Reg X φ)
    (hsur : Function.Surjective φ) (hk : Finite φ.ker)
    {I : Type*} (L : I → X.Line) (hi : Function.Injective (X.cls ∘ L))
    (hsq : ∀ i, X.cls (L i) ^ 2 = 1) (h : ∀ i, Y.cls (Y.pull X φ (L i)) = 1) :
    Finite I ∧ Nat.card I ≤ Nat.card φ.ker := by
  choose s hs using fun i ↦ cls_eq_one_iff.mp (h i)
  refine card_le_card_ker_of_separated φ hk s (fun i ↦ (hs i).ne) ?_ ?_
  · intro i x y hy
    have hy' : ⇑φ ∘ (· + y) = φ := by
      funext z
      rw [Function.comp_apply, map_add, hy, add_zero]
    have hu := (hs i).comp (Y.reg_add_right y)
    rw [← pull_comp r (Y.reg_add_right y), hy'] at hu
    simpa only [Function.comp_apply, zero_add] using
      Line.ratio_const hu.mem (hs i) Y.irred x 0
  · intro i j t e
    apply hi
    refine cls_eq_iff.mpr ⟨t, Line.unit_of_comp_sq Y.irred r hsur ?_ ?_⟩
    · rw [map_div, e]
      exact (hs i).div (hs j)
    · rw [map_div, div_pow, hsq, hsq, div_one]

end SAV.AV
end
-- === END OAI.NumberTheory.ShaAV.Poincare.PicBound ===

-- === BEGIN OAI.NumberTheory.ShaAV.NoBad ===
section
namespace SAV
open OAI.NumberTheory.ShaFiniteness

class NoBad : Prop where
  ok (X : AV) (F : Amb) [NumberField F] (h : X.Defined F) : ¬ (X.auto h).Unbounded

end SAV
end
-- === END OAI.NumberTheory.ShaAV.NoBad ===

-- === BEGIN OAI.NumberTheory.ShaAV.NoSimpleBad ===
section
/-!
# Simple case of period boundedness

This is a restriction of `NoBad` to simple factors after re-embedding.
-/

namespace SAV
open OAI.NumberTheory.ShaFiniteness

class NoSimpleBad : Prop where
  ok (X : AV) [X.Simple] [X.Standard] (F : Amb) [NumberField F] (h : X.Defined F) :
    ¬ (X.auto h).Unbounded

end SAV
end
-- === END OAI.NumberTheory.ShaAV.NoSimpleBad ===

-- === BEGIN OAI.NumberTheory.ShaAV.Torus.Division ===
section
/-!
# Division preserves algebraicity

Use finiteness of torsion to check finiteness of a Galois orbit.
-/


namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness

variable [TorusKit] (X : AV) [X.Algebraic] {x : X} {n : ℕ}

theorem alg_of_nsmul (hn : 0 < n) (hx : X.Rat alg (n • x)) : X.Rat alg x := by
  obtain ⟨F, _, d⟩ := Algebraic.exists_defined (X := X)
  haveI : NeZero n := ⟨hn.ne'⟩
  apply (X.auto_smooth_iff d).mp
  apply X.auto_modest d
  refine (Set.finite_range (fun y : X.torsion n => y.val + x)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have : (X.auto d).act g x - x ∈ X.torsion n := by
    rw [mem_torsion, smul_sub, ← (X.auto d).act_nsmul, sub_eq_zero]
    exact hx.act hg
  exact ⟨⟨_, this⟩, sub_add_cancel ..⟩

theorem alg_torsion (hn : 0 < n) (hx : n • x = 0) : X.Rat alg x := by
  obtain ⟨F, _, d⟩ := Algebraic.exists_defined (X := X)
  apply X.alg_of_nsmul hn
  rw [hx]
  exact (d.mono (le_alg F)).rat_zero

theorem alg_of_finOrder (hx : IsOfFinAddOrder x) : X.Rat alg x := by
  obtain ⟨_, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact X.alg_torsion hn hx

end SAV.AV
end
-- === END OAI.NumberTheory.ShaAV.Torus.Division ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Unbounded ===
section
/-!
# Transport of unbounded periods

Unboundedness is stable under a fixed finite extension of the base and descends
to one of the factors in a decomposition up to isogeny.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K : Amb} {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable {A : GAction F X} {B : GAction F Y} {C : GAction F Z}

/-- Base change decreases the period by at most the (absolute) degree.
Indeed a suitable multiple of the twist has a point after base change, so use
its orbit. -/
lemma Twist.period_le_rest [NumberField K] (T : Twist A) (h : F ≤ K) :
    T.period ≤ (T.rest h).period * finrank ℚ K := by
  let n := (T.rest h).period
  have hn : 0 < n := (T.rest h).period_pos
  obtain ⟨x, hx⟩ := ((T.rest h).period_dvd_iff (n := n)).mp (dvd_refl _)
  have hd : (T.scale n).Defined K (-x) := by
    intro g hg
    have e : n • T.coc g = A.act g x - x := hx ⟨g.val, hg⟩
    rw [Twist.act_apply, Twist.scale_coc, natCast_zsmul, e, A.act_neg]
    abel
  have hle := T.period_le_scale (n := n) (by positivity)
  rw [Int.natAbs_natCast] at hle
  exact hle.trans (Nat.mul_le_mul_left _ ((T.scale n).period_le_finrank hd))

namespace GAction

lemma not_unbounded_iff :
    ¬ A.Unbounded ↔ ∃ m : ℕ, 0 < m ∧ ∀ T : Twist A, T.period ∣ m := by
  constructor
  · intro h
    unfold Unbounded at h
    push Not at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n.factorial, Nat.factorial_pos _, fun T => Nat.dvd_factorial T.period_pos (hn T).le⟩
  · rintro ⟨m, hm, h⟩ u
    obtain ⟨T, hT⟩ := u (m+1)
    exact (Nat.not_succ_le_self m) (hT.trans (Nat.le_of_dvd hm (h T)))

lemma equivariant_symm (f : X ≃+ Y)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x)) (σ y) :
    f.symm (B.act σ y) = A.act σ (f.symm y) :=
  f.injective (by rw [hf, f.apply_symm_apply, f.apply_symm_apply])

namespace Unbounded

lemma infinite (u : A.Unbounded) : Infinite X := by
  by_contra! h
  obtain ⟨T, hT⟩ := u (Nat.card X + 1)
  have hf := T.smooth_zero.finite_orbit F
  have hle := hT.trans (T.period_le_orbit hf)
  exact (Nat.not_succ_le_self _) (hle.trans (Set.ncard_le_card _))

lemma extend [NumberField K] (u : A.Unbounded) (h : F ≤ K) : (A.rest h).Unbounded := by
  intro n
  obtain ⟨T, hT⟩ := u (n * finrank ℚ K)
  exact ⟨T.rest h, le_of_mul_le_mul_right (hT.trans (T.period_le_rest h)) finrank_pos⟩

/-- Passage to one of two factors using equivariant maps in both directions. -/
lemma via_two (u : A.Unbounded)
    (f : X →+ Y) (f' : Y →+ X) (g : X →+ Z) (g' : Z →+ X)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x))
    (hf' : ∀ σ y, f' (B.act σ y) = A.act σ (f' y))
    (hg : ∀ σ x, g (A.act σ x) = C.act σ (g x))
    (hg' : ∀ σ z, g' (C.act σ z) = A.act σ (g' z))
    (n : ℕ) (pos : 0 < n) (h : ∀ x, f' (f x) + g' (g x) = n • x) :
    B.Unbounded ∨ C.Unbounded := by
  by_contra! hBC
  obtain ⟨b, hb, hB⟩ := not_unbounded_iff.mp hBC.1
  obtain ⟨c, hc, hC⟩ := not_unbounded_iff.mp hBC.2
  apply not_unbounded_iff.mpr _ u
  refine ⟨b*c*n, by positivity, fun T => ?_⟩
  obtain ⟨y, hy⟩ := ((T.map B f hf).period_dvd_iff (n := b*c)).mp (dvd_mul_of_dvd_left (hB _) _)
  obtain ⟨z, hz⟩ := ((T.map C g hg).period_dvd_iff (n := b*c)).mp (dvd_mul_of_dvd_right (hC _) _)
  simp only [Twist.map_coc] at hy hz
  refine T.period_dvd_iff.mpr ⟨f' y + g' z, fun σ => ?_⟩
  rw [mul_smul, ← h, smul_add, ← map_nsmul f', ← map_nsmul g', hy, hz,
    map_sub, map_sub, hf', hg', A.act_add]
  abel

lemma via_iso (u : A.Unbounded) (f : X ≃+ Y)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x)) : B.Unbounded := by
  have hs := equivariant_symm f hf
  exact or_self_iff.mp (u.via_two f f.symm f f.symm hf hs hf hs 2 (by decide)
    (fun x => by simp [two_smul]))

end Unbounded

end GAction
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Unbounded ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.CubeLaw ===
section
/-!
# Seesaw and theorem of the cube: interface

The proof `cubeLaw` is in `ShaAV.Line.Cube`.
-/


namespace SAV.PV

class CubeLaw : Prop where
  /-- Triviality of the restrictions to `X` is a closed condition on `Y`. -/
  isClosed_triv {X Y : PV} (L : (X.prod Y).Line) (hX : X.Irred) :
    Y.IsClosed {y | X.cls (X.pull (X.prod Y) (fun x => (x, y)) L) = 1}
  /-- Seesaw. -/
  seesaw {X Y : PV} (L : (X.prod Y).Line) (hX : X.Irred) (x₀ : X)
      (h : ∀ y, X.cls (X.pull (X.prod Y) (fun x => (x, y)) L) = 1)
      (h₀ : Y.cls (Y.pull (X.prod Y) (fun y => (x₀, y)) L) = 1) :
    (X.prod Y).cls L = 1
  /-- Triviality on three faces implies triviality. -/
  cube {X Y Z : PV} (L : (X.prod (Y.prod Z)).Line)
      (hX : X.Irred) (hY : Y.Irred) (hZ : Z.Irred) (x₀ : X) (y₀ : Y) (z₀ : Z)
      (hx : (Y.prod Z).cls
        ((Y.prod Z).pull (X.prod (Y.prod Z)) (fun q => (x₀, q)) L) = 1)
      (hy : (X.prod Z).cls
        ((X.prod Z).pull (X.prod (Y.prod Z)) (fun q => (q.1, y₀, q.2)) L) = 1)
      (hz : (X.prod Y).cls
        ((X.prod Y).pull (X.prod (Y.prod Z)) (fun q => (q.1, q.2, z₀)) L) = 1) :
    (X.prod (Y.prod Z)).cls L = 1

export CubeLaw (isClosed_triv seesaw cube)

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.Line.CubeLaw ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Family ===
section
/-!
# Rows and columns

Terminology for the seesaw and cube proofs. Given a line on `X × Y`, a 'row' lives
on `X` and a 'column' lives on `Y`.
-/

noncomputable section

namespace SAV.PV.Line

variable (X Y : PV)

/-- Restriction to `X × {y}`. -/
abbrev row (y : Y) : (X.prod Y).Line →* X.Line :=
  X.pull (X.prod Y) (fun x => (x, y))

/-- Restriction to `{x} × Y`. -/
abbrev col (x : X) : (X.prod Y).Line →* Y.Line :=
  Y.pull (X.prod Y) (fun y => (x, y))

/-- Constant family, pulled back along the first projection. -/
abbrev constFam : X.Line →* (X.prod Y).Line :=
  (X.prod Y).pull X Prod.fst

lemma row_reg (y : Y) : X.Reg (X.prod Y) (fun x => (x, y)) :=
  (Reg.id X).pair (Reg.const X Y y)

lemma col_reg (x : X) : Y.Reg (X.prod Y) (fun y => (x, y)) :=
  (Reg.const Y X x).pair (Reg.id Y)

lemma row_constFam (y : Y) (M : X.Line) :
    row X Y y (constFam X Y M) = M := by
  unfold row constFam
  rw [← pull_comp (X.reg_fst Y) (row_reg X Y y)]
  exact X.pull_id _

lemma col_constFam (x : X) (M : X.Line) :
    col X Y x (constFam X Y M) = 1 := by
  unfold col constFam
  rw [← pull_comp (X.reg_fst Y) (col_reg X Y x)]
  exact Y.pull_const _ _ _

variable {X Y} {L : (X.prod Y).Line} {s : X.prod Y → ℂ}

lemma row_mem (hs : s ∈ L.Γ) (y : Y) :
    (fun x => s (x, y)) ∈ (row X Y y L).Γ :=
  comp_mem hs (row_reg X Y y)

lemma RegAt.row {x : X} {y : Y} (hs : L.RegAt (x, y) s) :
    (Line.row X Y y L).RegAt x (fun a => s (a, y)) :=
  RegAt.comp (row_reg X Y y) hs

lemma RegAt.col {x : X} {y : Y} (hs : L.RegAt (x, y) s) :
    (Line.col X Y x L).RegAt y (fun b => s (x, b)) :=
  RegAt.comp (col_reg X Y x) hs

lemma constFam_mem {M : X.Line} {f : X → ℂ} (hf : f ∈ M.Γ) :
    (fun p => f p.1) ∈ (constFam X Y M).Γ :=
  comp_mem hf (X.reg_fst Y)

end SAV.PV.Line
end
end
-- === END OAI.NumberTheory.ShaAV.Line.Family ===

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.Descent ===
section
/-!
# Descent of abelian subvarieties

Every abelian subvariety of an abelian variety over a number field, even when taken over ℂ, is
itself defined over a number field. Use the algebraicity and density of torsion points.
-/


namespace SAV.AV.GoodSubgroup

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {H : AddSubgroup X}

theorem val_act (h : X.GoodSubgroup H) {g : AutC} (hg : h.av.toPV.Stable g)
    (x : h.av) : (h.av.act g x).val = X.act g x.val :=
  (PV.act_eq (X := X) (funext (hg.coord_act x))).symm

theorem descends [TorusKit] (h : X.GoodSubgroup H)
    {F : Amb} [NumberField F] (d : X.Defined F) :
    ∃ K : Amb, NumberField K ∧ F ≤ K ∧ h.av.Defined K := by
  haveI := d.algebraic
  have da : h.av.toPV.Defined alg := by
    letI := h.av.top
    apply PV.defined_of_dense
    apply dense_iff_closure_eq.mpr
    apply h.av.dense_torsion 2 (by decide) _ isClosed_closure
    intro m x hx
    exact subset_closure (X.alg_torsion (x := x.val) (n := 2 ^ m) (by positivity)
      (congrArg Subtype.val hx))
  obtain ⟨L, hL, dL⟩ := da.exists_numberField
  have dK : h.av.toPV.Defined (F ⊔ L) := dL.mono le_sup_right
  refine ⟨F ⊔ L, inferInstance, le_sup_left, dK.up (fun g hg x y ↦ ?_)⟩
  apply Subtype.ext
  change (h.av.act g (x + y)).val = (h.av.act g x).val + (h.av.act g y).val
  rw [h.val_act (dK hg), h.val_act (dK hg), h.val_act (dK hg)]
  exact (d.mono le_sup_left hg).act_add x.val y.val

end SAV.AV.GoodSubgroup
end
-- === END OAI.NumberTheory.ShaAV.Poincare.Descent ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Bilinear ===
section
/-!
# The theorem of the cube for abelian varieties

For any line bundle on A, the deviation from additivity gives a bi-additive
class on S-valued points, with values in Pic(S). This follows immediately
from the geometric cube theorem.
-/

noncomputable section

namespace SAV.AV
open PV

variable (X : AV) (L : X.Line)

/-- The line measuring additivity of L at a pair of S-valued points.
Its class is bi-additive. -/
def poinc (S : PV) (x y : S → X) : S.Line :=
  S.pull X (x + y) L / (S.pull X x L * S.pull X y L)

theorem poinc_comm (S : PV) (x y : S → X) :
    X.poinc L S x y = X.poinc L S y x := by
  rw [poinc, poinc, add_comm, mul_comm]

@[simp]
theorem poinc_zero (S : PV) (x : S → X) : X.poinc L S x 0 = 1 := by
  rw [poinc, add_zero, show S.pull X 0 L = 1 from S.pull_const X 0 L,
      mul_one, div_self']

@[simp]
theorem poinc_zero_left (S : PV) (x : S → X) : X.poinc L S 0 x = 1 :=
  (X.poinc_comm L _ _ _).trans (X.poinc_zero L _ _)

variable {S T : PV} {x y z : S → X} {f : T → S}

theorem pull_poinc (hx : S.Reg X x) (hy : S.Reg X y) (hf : T.Reg S f) :
    T.pull S f (X.poinc L S x y) = X.poinc L T (x ∘ f) (y ∘ f) := by
  rw [poinc, map_div, map_mul, ← pull_comp (hx.add hy) hf,
    ← pull_comp hx hf, ← pull_comp hy hf]
  rfl

private def defect (S : PV) (x y z : S → X) : S.Line :=
  X.poinc L S x (y + z) / (X.poinc L S x y * X.poinc L S x z)

private theorem pull_defect (hx : S.Reg X x) (hy : S.Reg X y) (hz : S.Reg X z)
    (hf : T.Reg S f) :
    T.pull S f (X.defect L S x y z) = X.defect L T (x ∘ f) (y ∘ f) (z ∘ f) := by
  rw [defect, map_div, map_mul, X.pull_poinc L hx (hy.add hz) hf,
    X.pull_poinc L hx hy hf, X.pull_poinc L hx hz hf]
  rfl

private def universalDefect : (X.prod (X.prod X)).Line :=
  X.defect L _ Prod.fst (fun p => p.2.1) (fun p => p.2.2)

private theorem pull_universalDefect (hx : S.Reg X x) (hy : S.Reg X y)
    (hz : S.Reg X z) :
    S.pull (X.prod (X.prod X)) (fun s => (x s, y s, z s)) (X.universalDefect L) =
      X.defect L S x y z :=
  let h := X.reg_snd (X.prod X)
  X.pull_defect L (X.reg_fst _) h.fst h.snd (hx.pair (hy.pair hz))

variable [CubeLaw]

private theorem universalDefect_trivial :
    (X.prod (X.prod X)).cls (X.universalDefect L) = 1 := by
  have h : (X.prod X).Reg X 0 := Reg.const _ _ _
  have p := X.reg_fst X
  have q := X.reg_snd X
  apply cube _ X.irred X.irred X.irred 0 0 0
  · erw [X.pull_universalDefect L h p q]; simp [defect]
  · erw [X.pull_universalDefect L p h q]; simp [defect]
  · erw [X.pull_universalDefect L p q h]; simp [defect]

theorem cls_poinc_add (hx : S.Reg X x) (hy : S.Reg X y) (hz : S.Reg X z) :
    S.cls (X.poinc L S x (y + z)) =
      S.cls (X.poinc L S x y) * S.cls (X.poinc L S x z) := by
  have h := cls_pull_one (X.universalDefect_trivial L) (hx.pair (hy.pair hz))
  rwa [X.pull_universalDefect L hx hy hz, defect, map_div, map_mul, div_eq_one] at h

theorem cls_poinc_neg (hx : S.Reg X x) (hy : S.Reg X y) :
    S.cls (X.poinc L S x (-y)) = (S.cls (X.poinc L S x y))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← X.cls_poinc_add L hx hy.neg hy,
      neg_add_cancel, poinc_zero, map_one]

theorem cls_poinc_nsmul (hx : S.Reg X x) (hy : S.Reg X y) (n : ℕ) :
    S.cls (X.poinc L S x (n • y)) = S.cls (X.poinc L S x y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, X.cls_poinc_add L hx (hy.nsmul n) hy, ih, pow_succ]

end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Line.Bilinear ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.FiberTests ===
section
/-!
# Rigidity of sections by point tests

Consider a line `L` on `X × Y`. Suppose sections on `X` of one fiber line `L_b` are
detected by their values on `a ⊆ X`. Then fiber sections at nearby fibers are detected
by the same points, and vary regularly as soon as their values at these points do.
In particular the locus of `y` such that `L_y` has a nonzero section is closed
(use `a = ∅`).

We first prove the result under a generation hypothesis: for some line `M` with
finite section dimension on `X`, we have enough sections of `M / L` regularly near
the given fiber. This hypothesis is discharged by taking `M` a high twist.
-/


open Filter Module

namespace SAV.PV.Line

open KernelTest

variable {X Y : PV} {ι : Type}

/-- The kernel formulation of detection on a fiber. -/
private lemma detects_iff {L M : X.Line} (a : Set X) (t : ι → X → ℂ)
    (ht : ∀ i, t i ∈ (M / L).Γ) (hb : ∀ x, ∃ i, t i x ≠ 0) :
    Detects a L.Γ ↔ ∀ v : ι → M.Γ, Homogeneous a t v → v = 0 := by
  constructor
  · intro h v hv
    obtain ⟨f, hf⟩ := hv.1.exists_mul hb
    have hreg : f ∈ L.Γ := by
      intro x
      obtain ⟨i, hi⟩ := hb x
      rw [← (ht i x).mul_iff hi, mul_comm f, hf, mul_div_cancel]
      exact (v i).prop x
    have hz : f = 0 := by
      refine h f hreg ?_
      intro x hx
      obtain ⟨i, hi⟩ := hb x
      have := hv.2 i x hx
      rw [← hf, Pi.mul_apply] at this
      exact (mul_eq_zero.mp this).resolve_left hi
    funext i
    exact Subtype.ext ((hf i).symm.trans (by rw [hz, mul_zero]; rfl))
  · intro h f hf he
    let v (i) : M.Γ := ⟨_, by simpa only [div_mul_cancel] using mul_mem (ht i) hf⟩
    have hz : v = 0 := h v ⟨propTo_of_mul f (fun _ => rfl), fun i x hx =>
      show t i x * f x = 0 by rw [he x hx, mul_zero]⟩
    funext x
    obtain ⟨i, hi⟩ := hb x
    have hix : (v i : X → ℂ) x = 0 := by rw [hz]; rfl
    exact (mul_eq_zero.mp hix).resolve_left hi

/-- Joint regularity from regularity in coordinates. -/
private lemma coord_regular [Finite ι] {M : X.Line} [FiniteDimensional ℂ M.Γ]
    {κ : Type} (B : Basis κ ℂ (ι → M.Γ)) (u : Y → ι → M.Γ) {b : Y}
    (hu : ∀ j, Y.RegAt b (fun y => B.repr (u y) j)) (i : ι) (x : X) :
    (constFam X Y M).RegAt (x, b) (fun p => (u p.2 i : X → ℂ) p.1) := by
  letI := FiniteDimensional.fintypeBasisIndex B
  let f (j) (p : X.prod Y) := B.repr (u p.2) j * (B j i : X → ℂ) p.1
  have he : ∑ j, f j = (fun p => (u p.2 i : X → ℂ) p.1) := by
    funext p
    let r : Dual ℂ (ι → M.Γ) := LinearMap.proj p.1 ∘ₗ M.Γ.subtype ∘ₗ LinearMap.proj i
    have hr := congrArg r (B.sum_repr (u p.2))
    simp only [map_sum, map_smul] at hr
    rw [Finset.sum_apply]
    exact hr
  rw [← he]
  refine RegAt.sum fun j _ => ?_
  have hs := (hu j).comp (x := (x, b)) (X.reg_snd Y)
  exact RegAt.scalar_mul hs (constFam_mem (B j i).prop _)

private theorem rigidity_of_generators [Finite ι]
    {L : (X.prod Y).Line} {b : Y} (M : X.Line) [FiniteDimensional ℂ M.Γ]
    (t : ι → X.prod Y → ℂ)
    (ht : ∀ y i, (fun x => t i (x, y)) ∈ (M / row X Y y L).Γ)
    (hb : ∀ y x, ∃ i, t i (x, y) ≠ 0)
    (hr : ∀ i x, (constFam X Y M / L).RegAt (x, b) (t i))
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    (∀ᶠ y in Y.nhds b, Detects a (row X Y y L).Γ) ∧
    ∀ x, L.RegAt (x, b) s := by
  let u (y) (i) : M.Γ :=
    ⟨_, by simpa only [div_mul_cancel] using mul_mem (ht y i) (hs y)⟩
  have hratio (i k : ι) (x : X) (hx : t k (x, b) ≠ 0) :
      Y.RegAt b (fun y => t i (x, y) / t k (x, y)) :=
    ((hr k x).col.test hx).mp (hr i x).col
  have hur (i : ι) (x : X) (hx : x ∈ a) :
      Y.RegAt b (fun y => (u y i : X → ℂ) x) := by
    have hr' := (hr i x).col.mul (ha x hx)
    rw [map_div, div_mul_cancel, col_constFam, regAt_one] at hr'
    exact hr'
  obtain ⟨hop, κ, B, hB⟩ := detect_proportional (fun y i x => t i (x, y))
      (hb b) hratio a ((detects_iff a _ (ht b) (hb b)).mp h)
      u (fun y => propTo_of_mul (fun x => s (x, y)) (fun _ => rfl)) hur
  constructor
  · exact hop.mono fun y hy => (detects_iff a _ (ht y) (hb y)).mpr hy
  · intro x
    obtain ⟨i, hi⟩ := hb b x
    rw [← (hr i x).mul_iff hi, mul_div_cancel, mul_comm s]
    exact coord_regular B u hB i x


set_option maxHeartbeats 800000 in
private theorem rigidity {L : (X.prod Y).Line} {b : Y}
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    (∀ᶠ y in Y.nhds b, Detects a (row X Y y L).Γ) ∧
    ∀ x, L.RegAt (x, b) s := by
  obtain ⟨n, hΓ, κ, hκ, t, ht, hgen⟩ :=
    (X.eventually_Γ_eq.and (L⁻¹).eventually_finite_generators).exists
  haveI : FiniteDimensional ℂ (X.hyper ^ n).Γ := by
    rw [hΓ]
    exact inferInstance
  obtain ⟨u, hu, hne⟩ := (Y.hyper ^ n).exists_nz_frame b
  refine rigidity_of_generators (X.hyper ^ n)
    (fun i p => t i p / u p.2) ?_ ?_ ?_ h s hs ha
  · intro y i
    have hty := row_mem (ht i) y
    unfold row at *
    rw [map_mul, map_inv, map_pow, pull_prod_hyper_left, ← div_eq_mul_inv] at hty
    have he : (fun x => t i (x, y) / u y) = (u y)⁻¹ • (fun x => t i (x, y)) :=
      funext fun x => div_eq_inv_mul ..
    rw [he]
    exact Submodule.smul_mem _ _ hty
  · intro y x
    obtain ⟨i, hi⟩ := hgen (x, y)
    exact ⟨i, div_ne_zero hi (hne y)⟩
  · intro i x
    have hux := hu.comp (x := (x, b)) (X.reg_snd Y)
    have hreg := (ht i (x, b)).div hux (hne b)
    rw [prod_hyper, mul_pow, ← map_pow, ← map_pow,
      mul_right_comm _ _ L⁻¹, mul_div_cancel_right, ← div_eq_mul_inv] at hreg
    exact hreg

/-- Evaluation injectivity is open in the family. -/
theorem isOpen_detects (L : (X.prod Y).Line) (a : Set X) :
    Y.IsOpen {y | Detects a (row X Y y L).Γ} := by
  letI := Y.top
  exact isOpen_iff_mem_nhds.mpr fun b h =>
    (rigidity h (fun _ => 0)
      (fun _ => Submodule.zero_mem _) (fun x _ => SAV.PV.Line.RegAt.zero (col X Y x L) b)).1

/-- Fiberwise sections vary regularly as soon as their test values do. -/
theorem regular_of_detects {L : (X.prod Y).Line} {b : Y}
    {a : Set X} (h : Detects a (row X Y b L).Γ)
    (s : X.prod Y → ℂ)
    (hs : ∀ y, (fun x => s (x, y)) ∈ (row X Y y L).Γ)
    (ha : ∀ x ∈ a, (col X Y x L).RegAt b (fun y => s (x, y))) :
    ∀ x, L.RegAt (x, b) s :=
  (rigidity h s hs ha).2

end SAV.PV.Line
end
-- === END OAI.NumberTheory.ShaAV.Line.FiberTests ===

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.Complement ===
section
/-!
# Poincaré complement

To an abelian subvariety H of X associate the homomorphism `pairPic : X → Pic H` via
the hyperplane bundle. Its kernel K is closed, meeting H in a finite subgroup
(seesaw). The image has 2-torsion subgroup of size at most |H[2]| by `PicBound`.
Counting torsion in the image of H then shows H + K contains the 2-power torsion
of X; hence H + K = X.
-/

noncomputable section

namespace SAV

theorem finite_of_relIndex {A : Type*} [AddGroup A] {B C : AddSubgroup A}
    (hle : B ≤ C) (hi : B.relIndex C ≠ 0) (hb : Finite B) : Finite C := by
  apply Nat.finite_of_card_ne_zero
  rw [← AddSubgroup.relIndex_bot_left,
    ← AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le hle, AddSubgroup.relIndex_bot_left]
  exact mul_ne_zero Nat.card_pos.ne' hi

namespace PV

/-- A morphism from an irreducible variety pulling the hyperplane line back
to a trivial line is constant. -/
theorem const_of_cls_pull_hyper {X Y : PV} (hx : X.Irred) {f : X → Y} (r : X.Reg Y f)
    (h : X.cls (X.pull Y f Y.hyper) = 1) (x y : X) : f x = f y := by
  obtain ⟨t, ht⟩ := cls_eq_one_iff.mp h
  have he (i) : Y.coord (f x) i = Y.coord (f y) i / t y * t x :=
    (div_eq_iff (ht.ne x)).mp (Line.ratio_const (Line.comp_mem (Y.var_mem_Γ i) r) ht hx x y)
  apply Y.ext
  intro i j
  rw [he i, he j]
  ring

end PV

namespace AV.GoodSubgroup

open PV

variable [CubeLaw] {X : AV} {H : AddSubgroup X} (h : X.GoodSubgroup H)

/-- Pair ambient points with subvariety via hyperplane line class. -/
def pairPic : X →+ Additive h.av.Pic where
  toFun x := .ofMul (h.av.cls (X.poinc X.hyper h.av H.subtype (fun _ ↦ x)))
  map_zero' := by
    change h.av.cls (X.poinc X.hyper h.av H.subtype 0) = 1
    rw [poinc_zero, map_one]
  map_add' x y :=
    X.cls_poinc_add X.hyper h.reg (.const _ _ x) (.const _ _ y)

theorem pairPic_closed : X.IsClosed h.pairPic.ker := by
  let P := X.poinc X.hyper (h.av.prod X) (H.subtype ∘ Prod.fst) Prod.snd
  have res (x : X) : h.av.pull (h.av.prod X) (fun y ↦ (y, x)) P =
      X.poinc X.hyper h.av H.subtype (fun _ ↦ x) :=
    X.pull_poinc _ (h.reg.comp (h.av.reg_fst X)) (h.av.reg_snd X)
      ((Reg.id _).pair (.const _ _ x))
  have hc := isClosed_triv P h.av.irred
  simp_rw [res] at hc
  exact hc

/-- Pairing any morphism to H with a morphism whose image lies in the kernel
gives trivial class. -/
theorem pairPic_trivial {S : PV} {x : S → h.av} {y : S → X}
    (rx : S.Reg h.av x) (ry : S.Reg X y) (hy : ∀ s, y s ∈ h.pairPic.ker) :
    S.cls (X.poinc X.hyper S (H.subtype ∘ x) y) = 1 := by
  have rf := h.reg.comp (h.av.reg_fst S)
  have rg := ry.comp (h.av.reg_snd S)
  have trivial : (h.av.prod S).cls
      (X.poinc X.hyper (h.av.prod S) (H.subtype ∘ Prod.fst) (y ∘ Prod.snd)) = 1 := by
    apply seesaw _ h.av.irred 0
    · intro s
      erw [X.pull_poinc _ rf rg ((Reg.id _).pair (.const _ _ s))]
      exact hy s
    · erw [X.pull_poinc _ rf rg ((Reg.const _ _ 0).pair (Reg.id _))]
      change S.cls (X.poinc X.hyper S 0 y) = 1
      rw [poinc_zero_left, map_one]
  have r := rx.pair (Reg.id _)
  have pull := cls_pull_one trivial r
  rw [X.pull_poinc _ rf rg r] at pull
  exact pull

/-- Any irreducible family of points of H lying in the kernel is constant.
Use that pairing x with −x gives the inverse hyperplane class for the map (x,−x). -/
theorem pairPic_const {S : PV} (hs : S.Irred) {x : S → X} (r : S.Reg X x)
    (hx : ∀ s, x s ∈ H ⊓ h.pairPic.ker) (a b : S) : x a = x b := by
  have rx : S.Reg h.av (fun s => (⟨x s, (hx s).1⟩ : h.av)) :=
    r.subtype_mk h.closed (fun s => (hx s).1)
  have ry : S.Reg X (-x) := r.neg
  have hmem : ∀ s, (-x) s ∈ h.pairPic.ker := fun s => h.pairPic.ker.neg_mem (hx s).2
  have hp : S.cls (X.poinc X.hyper S x (-x)) = 1 :=
    @pairPic_trivial _ _ _ h S (fun s => ⟨x s, (hx s).1⟩) (-x) rx ry hmem
  have hz : S.pull X 0 X.hyper = 1 := S.pull_const X 0 X.hyper
  rw [poinc, add_neg_cancel, hz, one_div, map_inv, inv_eq_one, ← pull_prod_hyper r r.neg] at hp
  exact congrArg Prod.fst (const_of_cls_pull_hyper hs (r.pair r.neg) hp a b)

theorem pairPic_finite : Finite ↥(H ⊓ h.pairPic.ker) := by
  letI := X.top
  have hc : X.IsClosed (H ⊓ h.pairPic.ker : AddSubgroup X) :=
    h.closed.inter h.pairPic_closed
  obtain ⟨B, hle, hb, hi⟩ := exists_goodSubgroup hc
  have : Subsingleton B :=
    ⟨fun a b ↦ Subtype.ext
      (h.pairPic_const hb.av.irred hb.reg (fun s ↦ hle s.property) a b)⟩
  exact finite_of_relIndex hle hi (by infer_instance)


private theorem cls_pull_two (x : X) :
    h.av.cls (h.av.pull h.av (fun y ↦ 2 • y)
      (X.poinc X.hyper h.av H.subtype (fun _ ↦ x))) =
      h.av.cls (X.poinc X.hyper h.av H.subtype (fun _ ↦ x)) ^ 2 := by
  have r := Reg.const h.av X x
  rw [poinc_comm, X.pull_poinc _ r h.reg (h.av.reg_nsmul 2)]
  exact X.cls_poinc_nsmul _ r h.reg 2

variable [TorusKit]

theorem pairPic_card :
    Finite (AddMonoidHom.ker (nsmulAddMonoidHom (α := h.pairPic.range) 2)) ∧
    Nat.card (AddMonoidHom.ker (nsmulAddMonoidHom (α := h.pairPic.range) 2)) ≤ Nat.card (h.av.torsion 2) := by
  let I := ↥(AddMonoidHom.ker (nsmulAddMonoidHom (α := h.pairPic.range) 2))
  choose x hx using fun i : I ↦ i.val.property
  let L (i : I) := X.poinc X.hyper h.av H.subtype (fun _ ↦ x i)
  have hL (i : I) : Additive.ofMul (h.av.cls (L i)) = i.val.val := hx i
  have hsq (i : I) : h.av.cls (L i) ^ 2 = 1 := by
    change (2 : ℕ) • Additive.ofMul (h.av.cls (L i)) = 0
    rw [hL]
    exact congrArg Subtype.val (show (2 : ℕ) • i.val = 0 from i.property)
  refine pic_bound (Y := h.av) (X := h.av) (nsmulAddMonoidHom 2)
    (h.av.reg_nsmul 2) (h.av.nsmul_surjective 2 (by decide)) (h.av.torsion_finite 2)
    L ?_ hsq (fun i ↦ (h.cls_pull_two (x i)).trans (hsq i))
  intro i j e
  refine Subtype.ext (Subtype.ext ?_)
  rw [← hL, ← hL]
  exact congrArg Additive.ofMul e

theorem pairPic_sup : H ⊔ h.pairPic.ker = ⊤ :=
  eq_top_of_torsion_le (isClosed_sup h.closed h.pairPic_closed)
    (pow_torsion_le_sup_ker h.pairPic h.pairPic_finite
      (h.av.nsmul_surjective 2 (by decide)) h.pairPic_card.1 h.pairPic_card.2)

include h in
/-- Existence of an isogeny complement to an abelian subvariety. -/
theorem complement : ∃ K : AddSubgroup X, X.GoodSubgroup K ∧ H ⊔ K = ⊤ ∧ Finite ↥(H ⊓ K) := by
  obtain ⟨K, hle, hk, hi⟩ := exists_goodSubgroup h.pairPic_closed
  refine ⟨K, hk, sup_eq_top_of_divisible X.nsmul_surjective h.pairPic_sup hi, ?_⟩
  have := h.pairPic_finite
  exact Finite.of_injective _ (AddSubgroup.inclusion_injective (inf_le_inf_left H hle))

end AV.GoodSubgroup

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Poincare.Complement ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Seesaw ===
section
/-!
# Seesaw and closed loci

On an irreducible fiber, a line is trivial if and only if it and its inverse
have nonzero sections; thus the trivial locus is closed by `isOpen_detects`
with no test points. For a fiberwise-trivial line, a choice of trivialization
along one axis gives a simultaneous trivialization by `regular_of_detects`
with a single test point.
-/


namespace SAV.PV.Line

variable {X Y : PV}

/-- Existence of a nonzero section. -/
def Effective (L : X.Line) : Prop :=
  ∃ f ∈ L.Γ, f ≠ 0

theorem effective_iff (L : X.Line) : L.Effective ↔ ¬Detects ∅ L.Γ := by
  simp [Effective, Detects]

theorem effective_of_trivial {L : X.Line} (h : X.cls L = 1) (x : X) : L.Effective := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  exact ⟨u, hu.mem, fun he => hu.ne x (congrFun he x)⟩

theorem trivial_iff (L : X.Line) (hX : X.Irred) :
    X.cls L = 1 ↔ L.Effective ∧ (L⁻¹).Effective := by
  constructor
  · intro h
    letI := X.top
    haveI : IrreducibleSpace X := hX
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨effective_of_trivial h x, effective_of_trivial (by rw [map_inv, h, inv_one]) x⟩
  · rintro ⟨⟨f, hf, hf'⟩, ⟨g, hg, hg'⟩⟩
    exact (unit_of_inverse hf hg hf' hg' hX).cls_eq_one

theorem isClosed_effective (L : (X.prod Y).Line) :
    Y.IsClosed {y | (row X Y y L).Effective} := by
  letI := Y.top
  simp_rw [effective_iff]
  exact (L.isOpen_detects ∅).isClosed_compl

theorem isClosed_trivial (L : (X.prod Y).Line) (hX : X.Irred) :
    Y.IsClosed {y | X.cls (row X Y y L) = 1} := by
  letI := Y.top
  simp_rw [fun N => trivial_iff N hX, ← map_inv]
  exact L.isClosed_effective.inter (L⁻¹).isClosed_effective

theorem detects_singleton {L : X.Line} (h : X.cls L = 1) (hX : X.Irred) (x : X) :
    Detects {x} L.Γ := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  intro f hf hvan
  have hsum : f + u = u :=
    eq_of_eval (L.Γ.add_mem hf hu.mem) hu hX (x := x)
      (by rw [Pi.add_apply, hvan x rfl, zero_add])
  exact add_right_cancel (hsum.trans (zero_add u).symm)

/-- Seesaw from interpolation at one point in each fiber. -/
theorem trivial_of_rows (L : (X.prod Y).Line) (hX : X.Irred) (x₀ : X)
    (h : ∀ y, X.cls (row X Y y L) = 1)
    (h₀ : Y.cls (col X Y x₀ L) = 1) :
    (X.prod Y).cls L = 1 := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h₀
  have he (y : Y) : ∃ v, (row X Y y L).Unit v ∧ v x₀ = u y := by
    obtain ⟨v, hv, hv₀⟩ := exists_unit (h y) x₀
    exact ⟨_, hv.smul (hu.ne y), by simp [hv₀]⟩
  choose v hv hv₀ using he
  let s (p : X.prod Y) := v p.2 p.1
  have hs₀ : (fun y => s (x₀, y)) = u := funext hv₀
  refine cls_eq_one_iff.mpr ⟨s, ?_, fun p => (hv p.2).ne p.1⟩
  rintro ⟨x, y⟩
  refine regular_of_detects (detects_singleton (h y) hX x₀) s (fun y => (hv y).mem) ?_ x
  rintro _ rfl
  rw [hs₀]
  exact hu.regAt y

end SAV.PV.Line
end
-- === END OAI.NumberTheory.ShaAV.Line.Seesaw ===

-- === BEGIN OAI.NumberTheory.ShaAV.Poincare.Reduction ===
section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {H K : AddSubgroup X}

/-- There are twists of unbounded period over a fixed number field. -/
private def Bad (X : AV) : Prop :=
  ∃ (F : Amb) (d : X.Defined F), NumberField F ∧ (X.auto d).Unbounded

private theorem unbounded_factor {F : Amb} {d : X.Defined F}
    (u : (X.auto d).Unbounded)
    {h : X.GoodSubgroup H} {k : X.GoodSubgroup K}
    (dh : h.av.Defined F) (dk : k.av.Defined F)
    (hsup : H ⊔ K = ⊤) (hinf : Finite ↥(H ⊓ K)) :
    (h.av.auto dh).Unbounded ∨ (k.av.auto dk).Unbounded := by
  obtain ⟨f, g, n, hn, e, equiv⟩ := exists_projections hsup hinf
  have eh (σ : fixer F) := h.val_act (dh.pv σ.property)
  have ek (σ : fixer F) := k.val_act (dk.pv σ.property)
  have ef (σ : fixer F) := equiv ((X.auto d).actHom σ)
    ((h.av.auto dh).actHom σ) ((k.av.auto dk).actHom σ) (eh σ) (ek σ)
  exact u.via_two f H.subtype g K.subtype (fun σ x ↦ (ef σ x).1) eh
    (fun σ x ↦ (ef σ x).2) ek n hn e

variable [TorusKit]

private theorem bad_factor (hx : Bad X)
    (h : X.GoodSubgroup H) (k : X.GoodSubgroup K)
    (hsup : H ⊔ K = ⊤) (hinf : Finite ↥(H ⊓ K)) :
    Bad h.av ∨ Bad k.av := by
  obtain ⟨F, d, hF, u⟩ := hx
  obtain ⟨L, hL, hFL, dh⟩ := h.descends d
  obtain ⟨M, hM, hLM, dk⟩ := k.descends (d.mono hFL)
  have hFM := hFL.trans hLM
  have u' : (X.auto (d.mono hFM)).Unbounded := u.extend hFM
  exact (unbounded_factor u' (dh.mono hLM) dk hsup hinf).imp
    (fun uh ↦ ⟨_, _, hM, uh⟩) (fun uk ↦ ⟨_, _, hM, uk⟩)

variable [PV.CubeLaw]

/-- Minimize 2-torsion. A proper abelian subvariety cannot be bad;
hence its complement is bad, thus not proper. -/
private theorem simple_min (hx : Bad X)
    (ih : ∀ Y : AV, Nat.card (Y.torsion 2) < Nat.card (X.torsion 2) → ¬ Bad Y) :
    X.Simple where
  nontrivial := by
    obtain ⟨_, _, _, u⟩ := hx
    have := u.infinite
    infer_instance
  finite J hc hne := by
    obtain ⟨H, hle, h, hi⟩ := AV.exists_goodSubgroup hc
    have hn : H ≠ ⊤ := ne_top_of_le_ne_top hne hle
    obtain ⟨K, k, hsup, hinf⟩ := h.complement
    have hk : Bad k.av :=
      (bad_factor hx h k hsup hinf).resolve_left (ih _ (h.card_lt hn))
    have he : K = ⊤ := not_not.mp (fun hkn ↦ ih _ (k.card_lt hkn) hk)
    rw [he, inf_top_eq] at hinf
    exact finite_of_relIndex hle hi hinf

instance [ReembedKit] [NoSimpleBad] : NoBad where
  ok X F hF d u := by
    have all : ∀ A : AV, ¬ Bad A := by
      intro A₀
      refine (measure (fun A : AV ↦ Nat.card (A.torsion 2))).wf.induction
        (C := fun A ↦ ¬ Bad A) A₀ ?_
      intro A ih hx
      have := simple_min hx ih
      obtain ⟨L, dA, hL, uA⟩ := hx
      obtain ⟨B, e, r, -, hB, equiv⟩ := reembed A
      letI := A.top
      letI := B.top
      have hs : B.Simple := AV.simple_of_equiv e fun _ hc ↦ hc.preimage r.continuous
      have dB : B.Defined L := fun g hg ↦ (equiv g (dA hg)).1
      exact NoSimpleBad.ok B L dB (uA.via_iso e (fun σ ↦ (equiv _ (dA σ.property)).2))
    exact all X ⟨F, d, hF, u⟩

end SAV
end
-- === END OAI.NumberTheory.ShaAV.Poincare.Reduction ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Interpolation ===
section
/-!
# Interpolation near all trivial fibers

Given a line on `X × Y`, trivialized along `{x₀} × Y`, we extend this section after
twisting high in the `X` direction, over an open of `Y` containing every point where
the restricted line on `X` is trivial.

1. At each trivial fiber, sections of high twists are restrictions of global sections
   (including a twist along `Y` as well). This uses generation by sections and homogeneous
   Nullstellensatz on `X`.
2. We express this liftability condition by interpolation at finitely many test points.
   This also allows deducing a uniform version by openness and monotonicity.
3. Over a common open, we interpolate, prescribing a given section value at `x₀`
   and zero at other test points. The results of FiberTests ensure injectivity of testing
   and regularity of the result.
-/


open Filter

namespace SAV.PV.Line

variable {X Y : PV}

/-- Space of restrictions of global sections. -/
private noncomputable def restrictions (L : (X.prod Y).Line) (y : Y) : Submodule ℂ (X → ℂ) :=
  L.Γ.map (show (X.prod Y → ℂ) →ₗ[ℂ] (X → ℂ) from
    { toFun := fun f x => f (x, y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

private lemma restrictions_le (L : (X.prod Y).Line) (y : Y) :
    restrictions L y ≤ (row X Y y L).Γ := by
  rintro _ ⟨_, hf, rfl⟩
  exact row_mem hf y

private lemma isOpen_interpolates (L : (X.prod Y).Line) {a : Set X} (ha : a.Finite) :
    Y.IsOpen {y | Interpolates a (restrictions L y)} := by
  letI := Y.top
  apply isOpen_iff_mem_nhds.mpr
  intro b h
  choose u hu hne using fun i : a => (col X Y i L).exists_nz_frame b
  refine interpolation_persists ha (restrictions L) h u hne ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨fun y x => f (x, y), fun y => ⟨f, hf, rfl⟩, rfl,
    fun i => ((hu i).test (hne i b)).mp (hf (i, b)).col⟩

private lemma mul_restrictions {L M : (X.prod Y).Line} {y : Y} {f g : X → ℂ}
    (hf : f ∈ restrictions L y) (hg : g ∈ restrictions M y) :
    f * g ∈ restrictions (L * M) y := by
  obtain ⟨_, hf, rfl⟩ := hf
  obtain ⟨_, hg, rfl⟩ := hg
  exact ⟨_, mul_mem hf hg, rfl⟩

private lemma forms_le_restrictions (X Y : PV) (n : ℕ) (y : Y) :
    X.forms n ≤ restrictions ((X.prod Y).hyper ^ n) y := by
  intro f hf
  rw [prod_hyper, mul_pow, ← map_pow, ← map_pow]
  refine ⟨_, mul_mem (comp_mem (X.forms_le_Γ _ hf) (X.reg_fst Y))
    (comp_mem (pow_mem (Y.var_mem_Γ (Y.lead y)) n) (X.reg_snd Y)), ?_⟩
  funext x
  change f x * Y.coord y (Y.lead y) ^ n = _
  rw [coord_lead, one_pow, mul_one]

/-- With a trivialization `v` of the fiber line at `y`, consider restrictions divided
by `v`, so as to compare directly to forms. -/
private noncomputable def reduced (L : (X.prod Y).Line) (y : Y) (v : X → ℂ)
    (n : ℕ) : Submodule ℂ (X → ℂ) :=
  (restrictions ((X.prod Y).hyper ^ n * L) y).comap (LinearMap.mulRight ℂ v)

private lemma reduced_mul (L : (X.prod Y).Line) (y : Y) (v : X → ℂ) (m n : ℕ) :
    reduced L y v m * X.forms n ≤ reduced L y v (m+n) := by
  refine Submodule.mul_le.mpr fun f hf g hg => ?_
  change f * g * v ∈ restrictions ((X.prod Y).hyper ^ (m+n) * L) y
  rw [pow_add, mul_right_comm _ _ L, mul_right_comm f]
  exact mul_restrictions hf (forms_le_restrictions _ _ _ _ hg)

private lemma row_full_twist (L : (X.prod Y).Line) (y : Y) (n : ℕ) :
    row X Y y ((X.prod Y).hyper ^ n * L) = X.hyper ^ n * row X Y y L := by
  unfold row
  rw [map_mul, map_pow, pull_prod_hyper_left]

section reduced
variable {L : (X.prod Y).Line} {y : Y} {v : X → ℂ} (hv : (row X Y y L).Unit v)
include hv

private lemma reduced_le {n : ℕ} :
    reduced L y v n ≤ (X.hyper ^ n).Γ := by
  intro f hf
  rw [← hv.mul_mem_iff, ← row_full_twist L y n]
  exact restrictions_le _ _ hf

private lemma div_reduced {n : ℕ} {f : X → ℂ}
    (hf : f ∈ restrictions ((X.prod Y).hyper ^ n * L) y) :
    f / v ∈ reduced L y v n := by
  change f / v * v ∈ restrictions ((X.prod Y).hyper ^ n * L) y
  rw [show f / v * v = f from funext fun x => div_mul_cancel₀ _ (hv.ne x)]
  exact hf

private lemma eventually_lift :
    ∀ᶠ n : ℕ in atTop, X.forms n ≤ reduced L y v n := by
  refine X.eventually_forms_le _ (reduced_mul L y v) ?_
  obtain ⟨n, hΓ, hg⟩ := (X.eventually_Γ_eq.and L.eventually_generated).exists
  intro x
  obtain ⟨f, hf, hfx⟩ := hg (x, y)
  have hmem := div_reduced hv (n := n) ⟨f, hf, rfl⟩
  exact ⟨n, _, hmem, hΓ.le (reduced_le hv hmem), div_ne_zero hfx (hv.ne x)⟩

private lemma lift_iff {a : Set X} {n : ℕ}
    (hd : Detects a (X.forms n)) (hi : Interpolates a (X.forms n))
    (hΓ : (X.hyper ^ n).Γ = X.forms n) :
    X.forms n ≤ reduced L y v n ↔
    Interpolates a (restrictions ((X.prod Y).hyper ^ n * L) y) := by
  constructor
  · intro h
    exact (hi.mono h).transport hv.ne (fun _ hf => hf)
  · intro h
    refine hd.le ?_ ((reduced_le hv).trans hΓ.le)
    exact h.transport hv.inv.ne fun _ hf => by
      rw [← div_eq_mul_inv]
      exact div_reduced hv hf

omit hv in
private lemma lift_mono {m n : ℕ} (hmn : m ≤ n)
    (h : X.forms m ≤ reduced L y v m) :
    X.forms n ≤ reduced L y v n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [← X.forms_mul]
  exact Submodule.mul_le.mpr fun _ hf _ hg =>
    reduced_mul L y v m k (Submodule.mul_mem_mul (h hf) hg)

end reduced

private lemma test_exists (X : PV) (x₀ : X) (n : ℕ) :
    ∃ a : Set X, a.Finite ∧ x₀ ∈ a ∧
      Detects a (X.forms n) ∧ Interpolates a (X.forms n) := by
  refine exists_tests _ x₀ ⟨X.var (X.lead x₀) ^ n, ?_, pow_ne_zero n (X.var_lead_ne x₀)⟩
  simpa only [one_mul] using X.pow_mem (X.var_mem _) n

private lemma eventually_lift_all (L : (X.prod Y).Line) (x₀ : X) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ {y | X.cls (row X Y y L) = 1},
      ∀ v, (row X Y y L).Unit v → X.forms n ≤ reduced L y v n := by
  letI := Y.top
  haveI := Y.noetherian
  apply uniform_tail (TopologicalSpace.NoetherianSpace.isCompact _)
  intro y hy
  obtain ⟨v, hv⟩ := cls_eq_one_iff.mp hy
  obtain ⟨n, hΓ, hn⟩ := (X.eventually_Γ_eq.and (eventually_lift hv)).exists
  obtain ⟨a, ha, -, hd, hi⟩ := test_exists X x₀ n
  have hopen := isOpen_interpolates ((X.prod Y).hyper ^ n * L) ha
  have hy' := (lift_iff hv hd hi hΓ).mp hn
  refine ⟨n, ?_⟩
  filter_upwards [hopen.mem_nhds hy'] with z hz
  intro _ m hm w hw
  exact lift_mono hm ((lift_iff hw hd hi hΓ).mpr hz)

private lemma common_open (L : (X.prod Y).Line) (x₀ : X) :
    ∃ (M : X.Line) (a : Set X), x₀ ∈ a ∧
      ∃ U : Set Y, Y.IsOpen U ∧ {y | X.cls (row X Y y L) = 1} ⊆ U ∧
        ∀ y ∈ U,
          Detects a (row X Y y (constFam X Y M * L)).Γ ∧
          Interpolates a (row X Y y (constFam X Y M * L)).Γ := by
  letI := Y.top
  obtain ⟨n, hΓ, hn⟩ := (X.eventually_Γ_eq.and (eventually_lift_all L x₀)).exists
  obtain ⟨a, ha, ha₀, hd, hi⟩ := test_exists X x₀ n
  let N := (X.prod Y).hyper ^ n * L
  refine ⟨X.hyper ^ n, a, ha₀, _,
    (N.isOpen_detects a).inter (isOpen_interpolates N ha), ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv⟩ := cls_eq_one_iff.mp hy
    refine ⟨?_, (lift_iff hv hd hi hΓ).mp (hn y hy v hv)⟩
    change Detects a (row X Y y ((X.prod Y).hyper ^ n * L)).Γ
    rw [row_full_twist]
    rw [← hΓ] at hd
    refine hd.transport hv.ne fun _ hf => ?_
    have h := div_mem hf hv.mem hv.ne
    rwa [mul_div_cancel_right] at h
  · rintro y ⟨hd', hi'⟩
    rw [map_mul, row_constFam, ← row_full_twist]
    exact ⟨hd', Interpolates.mono hi' (restrictions_le _ _)⟩

/-- Extend a section from one column, after twisting in the `X` direction and
working over an open neighborhood of the locus of trivial rows. -/
theorem extend_column (L : (X.prod Y).Line) (x₀ : X)
    {u : Y → ℂ} (hu : u ∈ (col X Y x₀ L).Γ) :
    ∃ (M : X.Line) (s : X.prod Y → ℂ) (U : Set Y), Y.IsOpen U ∧
      {y | X.cls (row X Y y L) = 1} ⊆ U ∧
      (∀ y ∈ U, s (x₀, y) = u y) ∧
      ∀ y ∈ U, ∀ x, (constFam X Y M * L).RegAt (x, y) s := by
  classical
  letI := Y.top
  obtain ⟨M, a, ha₀, U, hopen, hsub, hU⟩ := common_open L x₀
  have select (y : Y) : ∃ f ∈ (row X Y y (constFam X Y M * L)).Γ,
      y ∈ U → ∀ x ∈ a, f x = if x = x₀ then u y else 0 := by
    by_cases hy : y ∈ U
    · obtain ⟨f, hf, he⟩ := (hU y hy).2 fun x => if x.val = x₀ then u y else 0
      exact ⟨f, hf, fun _ x hx => he ⟨x, hx⟩⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hy h).elim⟩
  choose f hf he using select
  refine ⟨M, fun p => f p.2 p.1, U, hopen, hsub,
    fun y hy => (he y hy x₀ ha₀).trans (if_pos rfl), ?_⟩
  intro y hy
  refine regular_of_detects (hU y hy).1 _ hf ?_
  intro x hx
  rw [map_mul, col_constFam, one_mul]
  by_cases h : x = x₀
  · subst x
    apply (hu y).congr
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact ((he z hz x₀ hx).trans (if_pos rfl)).symm
  · apply (RegAt.zero _ y).congr
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact ((he z hz x hx).trans (if_neg h)).symm

end SAV.PV.Line
end
-- === END OAI.NumberTheory.ShaAV.Line.Interpolation ===

-- === BEGIN OAI.NumberTheory.ShaAV.Line.Cube ===
section
/-!
# Proof of the theorem of the cube

We give an elementary proof in the classical point-set framework over ℂ. The cube
argument itself is algebraic. The key tool `Line.extend_column` is a normalized
interpolation, regular near all fibers with trivial restriction.

Suppose a line on `X × Y × Z` is trivial on the faces at `x₀`, `y₀`, `z₀`.
We wish to show its restriction to every `Y`-fiber is trivial; this will suffice
by seesaw. That condition is closed on `X × Z`, so it suffices to give a nowhere
vanishing section on an open around the whole fiber at `(x₀, z₀)`, by properness
and irreducibility. To obtain this, start with the section along `{x₀} × Y × Z`.
Extend by interpolation, after twisting in the X direction, over an open in
`Y × Z` containing `Y × {z₀}`. Divide out a local frame of the twist.

This does not require constructing Picard varieties, cohomology of coherent sheaves,
or general base change theorems. In particular, the line-bundle facts used are proved
by the above elementary approach or in the preceding line files.
-/

namespace SAV.PV
namespace Line

variable {X Y Z : PV}

/-- If a frame is valid along one entire row, all row restrictions are trivial. -/
private lemma trivial_of_frame
    (L : (X.prod Y).Line) (hX : X.Irred) (hY : Y.Irred)
    (y₀ : Y) (f : X.prod Y → ℂ)
    (h : ∀ x, L.RegAt (x, y₀) f ∧ f (x, y₀) ≠ 0) :
    ∀ y, X.cls (row X Y y L) = 1 := by
  letI := Y.top
  letI := (X.prod Y).top
  haveI : IrreducibleSpace Y := hY
  let U := {p | L.RegAt p f ∧ f p ≠ 0}
  have ho : (X.prod Y).IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun _ hp => hp.1.eventually.and (hp.1.nz hp.2)
  let V := (Prod.snd '' Uᶜ)ᶜ
  have hv : y₀ ∈ V := by
    rintro ⟨⟨x, y⟩, hn, rfl⟩
    exact hn (h x)
  have hvd : Dense V :=
    (X.isClosedMap_snd Y _ ho.isClosed_compl).isOpen_compl.dense ⟨_, hv⟩
  have inc : V ⊆ {y | X.cls (row X Y y L) = 1} := by
    intro y hy
    have hu (x) : (x, y) ∈ U := by
      by_contra hn
      exact hy ⟨_, hn, rfl⟩
    exact cls_eq_one_iff.mpr ⟨_, fun x => (hu x).1.row, fun x => (hu x).2⟩
  exact fun y => (L.isClosed_trivial hX).closure_subset_iff.mpr inc (hvd y)

private lemma frame_family
    (L : (X.prod Y).Line) (x₀ : X)
    (h : Y.cls (col X Y x₀ L) = 1) :
    ∃ f, ∀ y, X.cls (row X Y y L) = 1 → L.RegAt (x₀, y) f ∧ f (x₀, y) ≠ 0 := by
  obtain ⟨u, hu⟩ := cls_eq_one_iff.mp h
  obtain ⟨M, s, U, -, hU, he, hr⟩ := L.extend_column x₀ hu.mem
  obtain ⟨t, ht, hne⟩ := M.exists_frame x₀
  refine ⟨s / (t ∘ Prod.fst), fun y hy => ?_⟩
  have ht' : (constFam X Y M).RegAt (x₀, y) (t ∘ Prod.fst) :=
    RegAt.comp (X.reg_fst Y) ht
  have hdiv := (hr y (hU hy) x₀).div ht' hne
  rw [mul_div_cancel_left] at hdiv
  exact ⟨hdiv, div_ne_zero (by rw [he y (hU hy)]; exact hu.ne y) hne⟩

private lemma reg_swap (X Y Z : PV) :
    (Y.prod (X.prod Z)).Reg (X.prod (Y.prod Z)) (fun p => (p.2.1, p.1, p.2.2)) :=
  (Y.reg_snd _).fst.pair ((Y.reg_fst _).pair (Y.reg_snd _).snd)

end Line

open Line

/-- The seesaw and cube package. -/
theorem cubeLaw : CubeLaw where
  isClosed_triv := isClosed_trivial
  seesaw := trivial_of_rows
  cube {X Y Z} L hX hY hZ x₀ y₀ z₀ hx hy hz := by
    obtain ⟨f, hf⟩ := frame_family L x₀ hx
    have hz' (y : Y) : X.cls (row X (Y.prod Z) (y, z₀) L) = 1 := by
      have h := cls_pull_one hz (row_reg X Y y)
      rw [← pull_comp
        ((X.reg_fst Y).pair ((X.reg_snd Y).pair (Reg.const _ _ z₀))) (row_reg X Y y)] at h
      exact h
    let L' := (Y.prod (X.prod Z)).pull (X.prod (Y.prod Z))
      (fun p => (p.2.1, p.1, p.2.2)) L
    have htriv : (Y.prod (X.prod Z)).cls L' = 1 := by
      refine L'.trivial_of_rows hY y₀ ?_ ?_
      · refine trivial_of_frame L' hY (X.irred_prod Z hX hZ) (x₀, z₀)
          (f ∘ (fun p => (p.2.1, p.1, p.2.2))) ?_
        intro y
        obtain ⟨hr, hn⟩ := hf (y, z₀) (hz' y)
        exact ⟨Line.RegAt.comp (reg_swap X Y Z) hr, hn⟩
      · unfold col L'
        rw [← pull_comp (reg_swap X Y Z) (col_reg Y (X.prod Z) y₀)]
        exact hy
    have h := cls_pull_one htriv (reg_swap Y X Z)
    unfold L' at h
    rw [← pull_comp (reg_swap X Y Z) (reg_swap Y X Z)] at h
    change (X.prod (Y.prod Z)).cls ((X.prod (Y.prod Z)).pull _ id L) = 1 at h
    rwa [pull_id] at h

end SAV.PV
end
-- === END OAI.NumberTheory.ShaAV.Line.Cube ===

end Conjectures.Bsd.ShaAvCoarsePoincareReduction
