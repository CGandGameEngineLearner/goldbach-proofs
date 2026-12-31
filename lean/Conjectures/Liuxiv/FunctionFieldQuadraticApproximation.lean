import Conjectures.Liuxiv.FunctionFieldAdeleObstruction
import Conjectures.Liuxiv.FunctionFieldRationalDivisors

/-!
# Simultaneous approximation along two conjugate adelic forms

Liu, 2612.0205v1, p. 62. In the square-class argument a hypothetical
adelic square root r of a rational nonsquare gives two linear forms
x + r y and x - r y. Count their simultaneous principal parts, then
use the rational norm to show that both values are ideles.
-/

noncomputable section
namespace Liuxiv.FunctionFieldQuadraticApproximation

open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction FunctionFieldIdeleDivisor
open FunctionFieldRiemannRochBounds FunctionFieldRiemannInequality FunctionFieldIdeleDegree
open FunctionFieldRationalDivisors PrincipalAdeleDiscreteness FunctionFieldPrincipalDegree FunctionFieldPoleGrowth

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
    (h : IsGlobalFunctionField k F)
    (B D E : GlobalFunctionFieldPlace k F →₀ ℤ)
    (r : (FunctionFieldAdeleRing k F)ˣ)

abbrev Jet := boxGroup h B ⧸ (boxGroup h (B-D)).addSubgroupOf (boxGroup h B)

def jet : boxGroup h B →+ Jet h B D :=
  QuotientAddGroup.mk' ((boxGroup h (B-D)).addSubgroupOf (boxGroup h B))

theorem jet_zero (x : boxGroup h B) : jet h B D x = 0 ↔ x.val ∈ box h (B-D) :=
  QuotientAddGroup.eq_zero_iff x

theorem jet_card (hd : 0 ≤ D) : Nat.card (Jet h B D) = Nat.card k ^ (weighted D).toNat := by
  have he := box_index h (B-D) B (sub_le_self _ hd)
  rw [sub_sub_cancel] at he
  change ((boxGroup h (B-D)).addSubgroupOf (boxGroup h B)).index = _ at he
  rwa [AddSubgroup.index_eq_card] at he

theorem jet_finite (hd : 0 ≤ D) : Finite (Jet h B D) := by
  have : Finite k := h.1
  apply Nat.finite_of_card_ne_zero
  rw [jet_card h B D hd]
  exact (pow_pos Nat.card_pos _).ne'

theorem scaled_iff (y : F) :
    r.val * diagonalEmbedding h y ∈ box h B ↔ y ∈ space h (B + divisor h r) := by
  have he : B + divisor h r = divisor h (lift h B * r) := by
    rw [divisor_mul,divisor_lift]
  rw [he,space_divisor,mem_boundedSpace]
  apply forall_congr'
  intro v
  change (lift h B).val v * (r.val v * algebraMap F v.localField y) ∈ v.localIntegers ↔
    (lift h B).val v * r.val v * algebraMap F v.localField y ∈ v.localIntegers
  rw [mul_assoc]

abbrev Variables := space h B × space h (B + divisor h r)

def first : Variables h B r →+ boxGroup h B :=
  AddMonoidHom.mk' (fun p => ⟨diagonalEmbedding h p.1.val,(diagonal_mem_box h B _).mpr p.1.property⟩)
    (fun x y => Subtype.ext (map_add (diagonalEmbedding h) x.1.val y.1.val))

def second : Variables h B r →+ boxGroup h B :=
  AddMonoidHom.mk' (fun p => ⟨r.val * diagonalEmbedding h p.2.val,(scaled_iff h B r _).mpr p.2.property⟩)
    (by
      intro x y
      apply Subtype.ext
      change r.val * diagonalEmbedding h (x.2.val + y.2.val) =
        r.val * diagonalEmbedding h x.2.val + r.val * diagonalEmbedding h y.2.val
      rw [map_add,mul_add])

def conditions : Variables h B r →+ Jet h B D × Jet h B E :=
  ((jet h B D).comp (first h B r + second h B r)).prod
    ((jet h B E).comp (first h B r - second h B r))

theorem conditions_zero (p : Variables h B r) :
    conditions h B D E r p = 0 ↔
      diagonalEmbedding h p.1.val + r.val * diagonalEmbedding h p.2.val ∈ box h (B-D) ∧
      diagonalEmbedding h p.1.val - r.val * diagonalEmbedding h p.2.val ∈ box h (B-E) := by
  rw [Prod.ext_iff]
  exact and_congr (jet_zero h B D _) (jet_zero h B E _)

theorem variables_card : Nat.card (Variables h B r) =
    Nat.card k ^ (ell h B + ell h (B + divisor h r)) := by
  have : Finite k := h.1
  have := space_finiteDimensional h B
  have := space_finiteDimensional h (B + divisor h r)
  rw [Nat.card_prod,pow_add]
  exact congrArg₂ (· * ·) (Module.natCard_eq_pow_finrank (K := k))
    (Module.natCard_eq_pow_finrank (K := k))

theorem kernel_nonzero (hd : 0 ≤ D) (he : 0 ≤ E)
    (hl : weighted D + weighted E < (ell h B : ℤ) + ell h (B + divisor h r)) :
    ∃ p : Variables h B r, p ≠ 0 ∧ conditions h B D E r p = 0 := by
  have : Finite k := h.1
  have := jet_finite h B D hd
  have := jet_finite h B E he
  have hnd := weighted_nonneg D hd
  have hne := weighted_nonneg E he
  by_contra! hno
  have hinj : Function.Injective (conditions h B D E r) := by
    intro p q hq
    by_contra hp
    exact hno (p-q) (sub_ne_zero.mpr hp) (by rw [map_sub,hq,sub_self])
  have hc := Nat.card_le_card_of_injective _ hinj
  rw [variables_card,Nat.card_prod,jet_card h B D hd,jet_card h B E he,← pow_add] at hc
  exact (Nat.pow_lt_pow_right Finite.one_lt_card (by omega)).not_ge hc

theorem simultaneous (hd : 0 ≤ D) (he : 0 ≤ E)
    (hl : weighted D + weighted E < (ell h B : ℤ) + ell h (B + divisor h r)) :
    ∃ x ∈ space h B, ∃ y ∈ space h (B + divisor h r), (x ≠ 0 ∨ y ≠ 0) ∧
      diagonalEmbedding h x + r.val * diagonalEmbedding h y ∈ box h (B-D) ∧
      diagonalEmbedding h x - r.val * diagonalEmbedding h y ∈ box h (B-E) := by
  obtain ⟨p,hp,hk⟩ := kernel_nonzero h B D E r hd he hl
  refine ⟨_,p.1.property,_,p.2.property,?_,(conditions_zero h B D E r p).mp hk⟩
  by_contra! hz
  exact hp (Prod.ext (Subtype.ext hz.1) (Subtype.ext hz.2))

variable (a : Fˣ)

omit [Algebra k F] [Algebra (RatFunc k) F] in
theorem norm_ne (hn : ∀ b : F, a.val ≠ b ^ 2) (x y : F) (hxy : x ≠ 0 ∨ y ≠ 0) :
    x ^ 2 - a.val * y ^ 2 ≠ 0 := by
  by_cases hy : y = 0
  · simpa [hy] using hxy.resolve_right (not_not.mpr hy)
  intro he
  apply hn (x/y)
  rw [div_pow,eq_div_iff (pow_ne_zero 2 hy)]
  exact (sub_eq_zero.mp he).symm

theorem norm_identity (hr : r.val ^ 2 = diagonalEmbedding h a.val) (x y : F) :
    (diagonalEmbedding h x + r.val * diagonalEmbedding h y) *
    (diagonalEmbedding h x - r.val * diagonalEmbedding h y) =
      diagonalEmbedding h (x ^ 2 - a.val * y ^ 2) := by
  rw [← sq_sub_sq,mul_pow,hr,map_sub,map_pow,map_mul,map_pow]

theorem product_degree (u v : (FunctionFieldAdeleRing k F)ˣ) (b : F) (hb : b ≠ 0)
    (he : u.val * v.val = diagonalEmbedding h b) :
    weighted (divisor h u) + weighted (divisor h v) = 0 := by
  have hh : u * v = diagonalUnitsEmbedding h (Units.mk0 b hb) := Units.ext he
  rw [← map_add,← divisor_mul,hh]
  exact degree_principal h _

theorem root_degree (hr : r.val ^ 2 = diagonalEmbedding h a.val) :
    weighted (divisor h r) = 0 := by
  rw [pow_two] at hr
  have := product_degree h r r _ a.ne_zero hr
  omega

theorem factors (hn : ∀ b : F, a.val ≠ b ^ 2) (hr : r.val ^ 2 = diagonalEmbedding h a.val)
    (x y : F) (hxy : x ≠ 0 ∨ y ≠ 0) :
    ∃ u v : (FunctionFieldAdeleRing k F)ˣ,
      u.val = diagonalEmbedding h x + r.val * diagonalEmbedding h y ∧
      v.val = diagonalEmbedding h x - r.val * diagonalEmbedding h y ∧
      weighted (divisor h u) + weighted (divisor h v) = 0 := by
  have hnz := norm_ne a hn x y hxy
  have he := norm_identity h r a hr x y
  have hi : IsUnit (diagonalEmbedding h (x ^ 2 - a.val * y ^ 2)) :=
    (diagonalUnitsEmbedding h (Units.mk0 _ hnz)).isUnit
  rw [← he] at hi
  obtain ⟨hu,hv⟩ := IsUnit.mul_iff.mp hi
  exact ⟨hu.unit,hv.unit,rfl,rfl,product_degree h _ _ _ hnz he⟩

theorem idele_bound (u : (FunctionFieldAdeleRing k F)ˣ) :
    u.val ∈ box h B ↔ 0 ≤ B + divisor h u :=
  forall_congr' fun v => local_bound_iff h B v (ideleGroupEquiv k F u v)

theorem bound_shift (u : (FunctionFieldAdeleRing k F)ˣ) :
    u.val ∈ box h (B-D) ↔ D ≤ B + divisor h u := by
  rw [idele_bound,sub_add_eq_add_sub,sub_nonneg]

theorem approximate (hd : 0 ≤ D) (he : 0 ≤ E)
    (hn : ∀ b : F, a.val ≠ b ^ 2) (hr : r.val ^ 2 = diagonalEmbedding h a.val)
    (hl : weighted D + weighted E < 2 * (1 + weighted B - riemannConstant h)) :
    ∃ x ∈ space h B, ∃ y ∈ space h (B + divisor h r),
    ∃ u v : (FunctionFieldAdeleRing k F)ˣ,
      u.val = diagonalEmbedding h x + r.val * diagonalEmbedding h y ∧
      v.val = diagonalEmbedding h x - r.val * diagonalEmbedding h y ∧
      D ≤ B + divisor h u ∧ E ≤ B + divisor h v ∧
      weighted (divisor h u) + weighted (divisor h v) = 0 := by
  have hx := riemann_inequality h B
  have hy := riemann_inequality h (B + divisor h r)
  rw [map_add,root_degree h r a hr] at hy
  obtain ⟨x,hx',y,hy',hxy,hu,hv⟩ := simultaneous h B D E r hd he (by omega)
  obtain ⟨u,v,h1,h2,h0⟩ := factors h r a hn hr x y hxy
  rw [← h1, bound_shift] at hu
  rw [← h2, bound_shift] at hv
  exact ⟨x,hx',y,hy',u,v,h1,h2,hu,hv,h0⟩

theorem remainder_degree (u v : (FunctionFieldAdeleRing k F)ˣ)
    (hz : weighted (divisor h u) + weighted (divisor h v) = 0) :
    weighted (B + divisor h u - D) + weighted (B + divisor h v - E) =
      2 * weighted B - (weighted D + weighted E) := by
  rw [map_sub,map_sub,map_add,map_add]
  omega

end Liuxiv.FunctionFieldQuadraticApproximation
