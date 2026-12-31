-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Polydiscs
import Mathlib.RingTheory.MvPowerSeries.Inverse

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set

open MvPowerSeries (coeff)

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {f g : P → Cl} {z : P} {F G : MvPowerSeries (Var P) Cl} {ι : Type*}

def expandAt {σ : Type} (x : σ → Cl) : MvPolynomial σ Cl →ₐ[Cl] MvPowerSeries σ Cl := MvPolynomial.aeval fun i => .C (x i) + .X i

open Classical in
@[irreducible] def taylor (z : P) (f : P → Cl) : MvPowerSeries (Var P) Cl :=
  if h : ∃ p : MvPolynomial (Var P) Cl × MvPolynomial (Var P) Cl, p.2.eval (coord z) ≠ 0 ∧ ∀ y, f y * p.2.eval (coord y) = p.1.eval (coord y)
  then expandAt (coord z) h.choose.1 * (expandAt (coord z) h.choose.2)⁻¹ else 0

@[simp] theorem constantCoeff_expandAt {σ : Type} (x : σ → Cl) (p) : (expandAt x p).constantCoeff = p.eval x := by
  unfold expandAt; induction p using MvPolynomial.induction_on <;> simp [MvPowerSeries.algebraMap_apply, *]

def HasTaylor (z : P) (f : P → Cl) (F : MvPowerSeries (Var P) Cl) : Prop :=
  ∃ p q : MvPolynomial (Var P) Cl, q.eval (coord z) ≠ 0 ∧ (∀ y, f y * q.eval (coord y) = p.eval (coord y)) ∧
    F * expandAt (coord z) q = expandAt (coord z) p

theorem hasTaylor_eval (z : P) (p : MvPolynomial (Var P) Cl) : HasTaylor z (fun y => p.eval (coord y)) (expandAt (coord z) p) := ⟨p, 1, by simp⟩
theorem hasTaylor_const (z : P) (c : Cl) : HasTaylor z (fun _ => c) (.C c) := by
  simpa [MvPowerSeries.algebraMap_apply] using hasTaylor_eval z (.C c)

namespace HasTaylor

theorem eq (h : HasTaylor z f F) : taylor z f = F := by
  obtain ⟨p, q, n, e, k⟩ := h
  rw [taylor]; split
  next h =>
    obtain ⟨m, d⟩ := h.choose_spec
    generalize h.choose = u at m d
    have c : u.1 * q = p * u.2 := poly_ext z one_pos fun y _ => by simp only [map_mul, ← e, ← d]; ring
    rw [eq_comm, MvPowerSeries.eq_mul_inv_iff_mul_eq (by simpa)]
    refine ((MvPowerSeries.isUnit_iff_constantCoeff (φ := expandAt (coord z) q)).2 (by simpa)).mul_right_cancel ?_
    rw [mul_right_comm, k, ← map_mul, ← map_mul, c]
  next h => exact (h ⟨(p, q), n, e⟩).elim

theorem constantCoeff (h : HasTaylor z f F) : F.constantCoeff = f z := by
  obtain ⟨p, q, n, e, k⟩ := h
  exact mul_right_cancel₀ n (by simpa [e] using congrArg MvPowerSeries.constantCoeff k)

theorem add (a : HasTaylor z f F) (b : HasTaylor z g G) : HasTaylor z (fun y => f y + g y) (F + G) := by
  obtain ⟨⟨p, q, n, a, c⟩, u, v, m, b, d⟩ := And.intro a b
  refine ⟨p * v + u * q, q * v, by simp [n, m], fun y => ?_, ?_⟩ <;> simp only [map_add, map_mul, ← a, ← b, ← c, ← d] <;> ring

theorem mul (a : HasTaylor z f F) (b : HasTaylor z g G) : HasTaylor z (fun y => f y * g y) (F * G) := by
  obtain ⟨⟨p, q, n, a, c⟩, u, v, m, b, d⟩ := And.intro a b
  refine ⟨p * u, q * v, by simp [n, m], fun y => ?_, ?_⟩ <;> simp only [map_mul, ← a, ← b, ← c, ← d] <;> ring

theorem neg (a : HasTaylor z f F) : HasTaylor z (fun y => -f y) (-F) := by simpa using (hasTaylor_const z (-1)).mul a

theorem sub (a : HasTaylor z f F) (b : HasTaylor z g G) : HasTaylor z (fun y => f y - g y) (F - G) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem smul (a : HasTaylor z f F) (c : Cl) : HasTaylor z (fun y => c * f y) (c • F) :=
  MvPowerSeries.smul_eq_C_mul F c ▸ (hasTaylor_const z c).mul a

theorem pow (a : HasTaylor z f F) : ∀ n : ℕ, HasTaylor z (fun y => f y ^ n) (F ^ n)
  | 0 => by simpa using hasTaylor_const z 1
  | n + 1 => by simpa only [pow_succ] using (a.pow n).mul a

theorem inv (a : HasTaylor z f F) (h : f z ≠ 0) : HasTaylor z (fun y => (f y)⁻¹) F⁻¹ := by
  have i := F.inv_mul_cancel (a.constantCoeff ▸ h)
  obtain ⟨p, q, n, a, c⟩ := a
  refine ⟨p * q, p * p, by simp [← a, h, n], fun y => ?_, ?_⟩ <;> simp only [map_mul, ← a, ← c]
  · obtain e | e := eq_or_ne (f y) 0 <;> [simp [e]; field_simp]
  · linear_combination F * expandAt (coord z) q ^ 2 * i

theorem sum {s : Finset ι} {f : ι → P → Cl} {F : ι → _} (h : ∀ i ∈ s, HasTaylor z (f i) (F i)) :
    HasTaylor z (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasTaylor_const z 0
  | cons i s _ k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (k h.2)

theorem prod {s : Finset ι} {f : ι → P → Cl} {F : ι → _} (h : ∀ i ∈ s, HasTaylor z (f i) (F i)) :
    HasTaylor z (fun y => ∏ i ∈ s, f i y) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasTaylor_const z 1
  | cons i s _ k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons] using h.1.mul (k h.2)

end HasTaylor

theorem taylor_eval (z : P) (p : MvPolynomial (Var P) Cl) : taylor z (fun y => p.eval (coord y)) = expandAt (coord z) p := (hasTaylor_eval z p).eq
@[simp] theorem taylor_const (z : P) (c : Cl) : taylor z (fun _ => c) = .C c := (hasTaylor_const z c).eq
@[simp] theorem taylor_coord (z : P) (i) : taylor z (coord · i) = .C (coord z i) + .X i := by simpa [expandAt] using taylor_eval z (.X i)
@[simp] theorem taylor_zero (z : P) : taylor z 0 = 0 := (taylor_const z 0).trans (map_zero _)
@[simp] theorem taylor_one (z : P) : taylor z 1 = 1 := (taylor_const z 1).trans (map_one _)

def wallProd (s : Multiset (walls (P := P))) (z : P) : Cl := (s.map fun a => a.1 (coord z)).prod

@[simp] theorem wallProd_ne_zero (s) (z : P) : wallProd s z ≠ 0 :=
  Multiset.prod_ne_zero fun m => let ⟨a, _, e⟩ := Multiset.mem_map.1 m; wall_ne_zero a.2 z e

theorem IsWall.exists_poly {σ : Type} [Fintype σ] {a : (σ → Cl) → Cl} (h : IsWall a) : ∃ p : MvPolynomial σ Cl, a = fun x => p.eval x :=
  let ⟨c, _, e⟩ := h
  ⟨.C (algebraMap _ _ c.1) + ∑ i, .C (algebraMap _ _ (c.2 i)) * .X i, by ext; simp [e, Algebra.smul_def]⟩

namespace IsFn

theorem hasTaylor (a : IsFn 𝕜 f) (z) : HasTaylor z f (taylor z f) := by
  have k {f F} (h : HasTaylor z f F) : HasTaylor z f (taylor z f) := h.eq ▸ h
  induction a using IsFn.induction with
  | const c => exact k (hasTaylor_const z c)
  | coord i => simpa only [MvPolynomial.eval_X] using k (hasTaylor_eval z (.X i))
  | wall a h => obtain ⟨p, rfl⟩ := (Leaf.isWall a h).exists_poly; exact k ((hasTaylor_eval z p).inv (wall_ne_zero h z))
  | add f g _ _ a b => exact k (a.add b)
  | mul f g _ _ a b => exact k (a.mul b)

theorem taylor_add (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z (f + g) = taylor z f + taylor z g := ((a.hasTaylor z).add (b.hasTaylor z)).eq
theorem taylor_mul (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (z) : taylor z (f * g) = taylor z f * taylor z g := ((a.hasTaylor z).mul (b.hasTaylor z)).eq
end IsFn

variable (𝕜) in
def taylorHom (z : P) : Fn 𝕜 P →+* MvPowerSeries (Var P) Cl where
  toFun f := taylor z f
  map_one' := (taylor_const z 1).trans (map_one _)
  map_zero' := (taylor_const z 0).trans (map_zero _)
  map_mul' f g := (mem_Fn.1 f.2).taylor_mul (mem_Fn.1 g.2) z
  map_add' f g := (mem_Fn.1 f.2).taylor_add (mem_Fn.1 g.2) z

end SteinbergRankThree.Half
