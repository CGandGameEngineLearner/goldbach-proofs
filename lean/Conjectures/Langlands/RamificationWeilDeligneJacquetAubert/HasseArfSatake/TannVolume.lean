
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannWords
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Determinant

/-!
# Volume tensors, GL and SL

A multilinear form gives a linear arrow out of a parenthesized tensor power.
In particular the volume form is such an arrow precisely for determinant-one
matrices. We prove the comparison on pure tensors and extend by linearity,
including arity zero.
-/


noncomputable section

namespace LanglandsGaloisGeo.HasseArfSatake.Tannaka

universe u v


open scoped TensorProduct
open Word

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

def power : ℕ → Word
  | 0 => unit
  | n + 1 => tens (power n) gen

variable (K) in
/-- Ordered pure tensor in a left-associated power, starting with the unit. -/
def purePower : {n : ℕ} → (Fin n → V) → space K V (power n)
  | 0, _ => (1 : K)
  | n + 1, x => purePower (Fin.init x) ⊗ₜ[K] x (Fin.last n)

theorem act_power (g : V ≃ₗ[K] V) {n : ℕ} (x : Fin n → V) :
    act g (power n) (purePower K x) = purePower K (g ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (act_tmul g (w := power n) (z := gen) (purePower K (Fin.init x)) (x (Fin.last n))).trans
      (congrArg (fun y => y ⊗ₜ[K] g (x (Fin.last n))) (ih (Fin.init x)))

/-- Every multilinear map extends to this iterated tensor product. -/
theorem power_lift {W : Type u} [AddCommGroup W] [Module K W]
    {n : ℕ} (f : MultilinearMap (RingHom.id K) (fun _ : Fin n => V) W) :
    ∃ t : space K V (power n) →ₗ[K] W, ∀ x, t (purePower K x) = f x := by
  induction n generalizing W with
  | zero =>
    refine ⟨LinearMap.toSpanSingleton K W (f 0), fun x => ?_⟩
    change (1 : K) • f 0 = f x
    rw [one_smul, Subsingleton.elim x 0]
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih f.curryRight
    refine ⟨TensorProduct.lift t, fun x => ?_⟩
    change t (purePower K (Fin.init x)) (x (Fin.last n)) = f x
    rw [ht, MultilinearMap.curryRight_apply, Fin.snoc_init_self]

/-- The tensor words are spanned by ordered pure tensors. -/
theorem power_span {n : ℕ} (Q : space K V (power n) → Prop)
    (ha : ∀ x y, Q x → Q y → Q (x + y))
    (hs : ∀ (r : K) x, Q x → Q (r • x))
    (hp : ∀ x, Q (purePower K x)) (z : space K V (power n)) : Q z := by
  induction n with
  | zero =>
    have h : ∀ r : K, Q (r * 1) := fun r => hs r _ (hp 0)
    change K at z
    exact (congrArg (fun r : K => Q r) (mul_one z)).mp (h z)
  | succ n ih =>
    change space K V (power n) ⊗[K] V at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => exact ha x y hx hy
    | tmul x y =>
      refine ih (fun u => Q (u ⊗ₜ[K] y)) ?_ ?_ ?_ x
      · intro a b h j
        erw [TensorProduct.add_tmul]
        exact ha _ _ h j
      · intro r a h
        erw [← TensorProduct.smul_tmul']
        exact hs r _ h
      · intro v
        have h := hp (Fin.snoc (α := fun _ => V) v y)
        rw [purePower, Fin.init_snoc, Fin.snoc_last] at h
        exact h

/-- Automorphisms respect any multilinear tensor invariant under the
prescribed matrices. The proof uses the actual linear arrow to the unit. -/
theorem invariant_form (P : (V ≃ₗ[K] V) → Prop) (a : (mixed P).Aut)
    {n : ℕ} (f : MultilinearMap (RingHom.id K) (fun _ : Fin n => V) K)
    (hf : ∀ g, P g → ∀ x, f (g ∘ x) = f x) (x : Fin n → V) :
    f (eval P a ∘ x) = f x := by
  obtain ⟨t, ht⟩ := power_lift f
  rw [← ht, ← ht, ← act_power]
  apply invariant P a t
  intro g hg
  apply power_span
  · intro y z hy hz
    rw [map_add, map_add, map_add, hy, hz]
  · intro r y hy
    rw [map_smul, map_smul, map_smul, hy]
  · intro v
    rw [act_power, ht, ht, hf g hg]

variable (K) (n : ℕ)

def matrixAction {ι : Type v} [Fintype ι] [DecidableEq ι] :
    Matrix.GeneralLinearGroup ι K ≃* ((ι → K) ≃ₗ[K] (ι → K)) :=
  Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K))

theorem matrixAction_toMatrix {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : Matrix.GeneralLinearGroup ι K) :
    LinearMap.toMatrix' (matrixAction K g).toLinearMap = g.val := by
  exact LinearMap.toMatrix'_toLin' g.val

/-- The mixed-tensor model of the standard GL generator. -/
def glFiber := mixed (fun _ : (Fin n → K) ≃ₗ[K] (Fin n → K) => True)

/-- Evaluation, followed by writing the change of basis in coordinates. -/
def reconstructGL : (glFiber K n).Aut ≃* Matrix.GeneralLinearGroup (Fin n) K :=
  (MulEquiv.ofBijective (eval fun _ : (Fin n → K) ≃ₗ[K] (Fin n → K) => True)
    ⟨eval_injective _, fun g => ⟨extend _ g trivial, rfl⟩⟩).trans (matrixAction K).symm

def reconstructGL₂ : (glFiber K 2).Aut ≃* Matrix.GeneralLinearGroup (Fin 2) K :=
  reconstructGL K 2

def reconstructGL₃ : (glFiber K 3).Aut ≃* Matrix.GeneralLinearGroup (Fin 3) K :=
  reconstructGL K 3

/-- The standard volume form is tested on all ordered frames. -/
def volume (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) : Prop :=
  ∀ x, (Pi.basisFun K (Fin n)).det (g ∘ x) = (Pi.basisFun K (Fin n)).det x

theorem volume_iff (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) :
    volume K n g ↔ (LinearMap.toMatrix' g.toLinearMap).det = 1 := by
  rw [LinearMap.det_toMatrix']
  let b := Pi.basisFun K (Fin n)
  change (∀ x, b.det (g.toLinearMap ∘ x) = b.det x) ↔ _
  constructor
  · intro h
    have e := h b
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one] at e
    exact e
  · intro h x
    rw [Module.Basis.det_comp, h, one_mul]

def slFiber := mixed (volume K n)

theorem eval_volume (a : (slFiber K n).Aut) : volume K n (eval (volume K n) a) :=
  invariant_form (volume K n) a (Pi.basisFun K (Fin n)).det.toMultilinearMap
    (fun _ h => h)

/-- Evaluation is onto SL, since every determinant-one matrix acts compatibly
on the generator, the duals and all tensor words. -/
def reconstructSL : (slFiber K n).Aut ≃* Matrix.SpecialLinearGroup (Fin n) K where
  toFun a := ⟨LinearMap.toMatrix' (eval (volume K n) a).toLinearMap,
    (volume_iff K n _).mp (eval_volume K n a)⟩
  invFun g := extend (volume K n) (matrixAction K (Matrix.SpecialLinearGroup.toGL g)) (by
    rw [volume_iff, matrixAction_toMatrix]
    exact g.property)
  left_inv a := by
    apply eval_injective (volume K n)
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.toMatrix'.injective
    rw [eval_extend, matrixAction_toMatrix]
    rfl
  right_inv g := by
    apply Subtype.ext
    exact matrixAction_toMatrix K (Matrix.SpecialLinearGroup.toGL g)
  map_mul' a b := by
    apply Subtype.ext
    exact LinearMap.toMatrix'_comp (eval (volume K n) a).toLinearMap
      (eval (volume K n) b).toLinearMap

end LanglandsGaloisGeo.HasseArfSatake.Tannaka
