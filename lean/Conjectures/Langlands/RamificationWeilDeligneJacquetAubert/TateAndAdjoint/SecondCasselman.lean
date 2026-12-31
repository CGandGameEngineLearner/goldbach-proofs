
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic

/-!
# Casselman's stable pairing

The two towers stand for the compact-open fixed spaces of a representation and its
smooth dual. The input is stabilization of the compressed translations at each level.
In particular, there is no section of either Jacquet quotient in the data. A matrix
coefficient at one level is compared to a coefficient at another level by prolonging
both to an arbitrarily late common time. Finite dimensionality is used on the
*image* of the fixed space in the quotient.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.Casselman

variable {V W J L : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup J] [Module ℂ J] [AddCommGroup L] [Module ℂ L]

/-- A quotient with stabilized positive translation. For the opposite tower use
the inverse torus element. The operator on each fixed space is extended to V. -/
structure Tower (V J : Type*) [AddCommGroup V] [Module ℂ V] [AddCommGroup J] [Module ℂ J] where
  q : V →ₗ[ℂ] J
  onto : Function.Surjective q
  A : Module.End ℂ V
  S : Module.End ℂ J
  inj : Function.Injective S
  K : ℕ → Submodule ℂ V
  nested : Monotone K
  smooth : ∀ x, ∃ i, x ∈ K i
  admissible : ∀ i, FiniteDimensional ℂ (K i)
  T : ℕ → Module.End ℂ V
  stable : ∀ i x, x ∈ K i → T i x ∈ K i
  intertwine : ∀ i x, x ∈ K i → q (T i x) = S (q x)
  cut : ℕ → ℕ
  nil : ∀ i x, x ∈ K i → q x = 0 → ∀ n ≥ cut i, (T i ^ n) x = 0

namespace Tower

variable (X : Tower V J)

theorem pow_mem (i n : ℕ) {x : V} (hx : x ∈ X.K i) : (X.T i ^ n) x ∈ X.K i := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact X.stable i _ ih

theorem qpow (i n : ℕ) {x : V} (hx : x ∈ X.K i) :
    X.q ((X.T i ^ n) x) = (X.S ^ n) (X.q x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      X.intertwine _ _ (X.pow_mem _ _ hx), ih]

theorem pow_inj (n : ℕ) : Function.Injective ⇑(X.S ^ n) := by
  simpa only [Function.Injective, pow_apply_eq_iterate] using X.inj.iterate n

/-- A positive translate on the finite level of J is onto. -/
theorem rewind (i n : ℕ) {j : J} (hj : j ∈ (X.K i).map X.q) :
    ∃ x ∈ X.K i, (X.S ^ n) (X.q x) = j := by
  let U := (X.K i).map X.q
  let := X.admissible i
  have he : ∀ z ∈ U, (X.S ^ n) z ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, X.pow_mem _ n hx, X.qpow _ n hx⟩
  let f : U →ₗ[ℂ] U := (X.S ^ n).restrict he
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (X.pow_inj n (congrArg Subtype.val h))
  obtain ⟨⟨_, x, hx, rfl⟩, h⟩ := LinearMap.surjective_of_injective hi ⟨j, hj⟩
  exact ⟨x, hx, congrArg Subtype.val h⟩

theorem same (i n : ℕ) (hn : X.cut i ≤ n) {x y : V} (hx : x ∈ X.K i)
    (hy : y ∈ X.K i) (h : X.q x = X.q y) : (X.T i ^ n) x = (X.T i ^ n) y := by
  have e := X.nil i _ ((X.K i).sub_mem hx hy) (by rw [map_sub, h, sub_self]) n hn
  rwa [map_sub, sub_eq_zero] at e

theorem covered (j : J) : ∃ i, j ∈ (X.K i).map X.q := by
  obtain ⟨x, rfl⟩ := X.onto j
  obtain ⟨i, hi⟩ := X.smooth x
  exact ⟨i, x, hi, rfl⟩

end Tower

variable (X : Tower V J) (Y : Tower W L)

/-- Fixed-level matrix coefficient identities and perfectness before descent. -/
structure Compression where
  B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ
  left : ∀ i n x y, x ∈ X.K i → y ∈ Y.K i → B ((X.T i ^ n) x) y = B ((X.A ^ n) x) y
  right : ∀ i n x y, x ∈ X.K i → y ∈ Y.K i → B x ((Y.T i ^ n) y) = B ((X.A ^ n) x) y
  sepL : ∀ i x, x ∈ X.K i → (∀ y ∈ Y.K i, B x y = 0) → x = 0
  sepR : ∀ i y, y ∈ Y.K i → (∀ x ∈ X.K i, B x y = 0) → y = 0

namespace Compression

variable {X Y} (C : Compression X Y)

/-- A representative at one level and time for a value downstairs. -/
def Realizes (j : J) (l : L) (z : ℂ) : Prop :=
  ∃ (i n : ℕ), X.cut i ≤ n ∧ Y.cut i ≤ n ∧ ∃ x ∈ X.K i, ∃ y ∈ Y.K i,
    (X.S ^ n) (X.q x) = j ∧ Y.q y = l ∧ C.B ((X.A ^ n) x) y = z

theorem exists_value (j : J) (l : L) : ∃ z, C.Realizes j l z := by
  obtain ⟨i, hi⟩ := X.covered j
  obtain ⟨k, y, hy, rfl⟩ := Y.covered l
  let N := max i k
  let n := max (X.cut N) (Y.cut N)
  obtain ⟨x, hx, e⟩ := X.rewind N n (Submodule.map_mono (X.nested (le_max_left i k)) hi)
  exact ⟨_, N, n, le_max_left .., le_max_right .., x, hx, y,
    Y.nested (le_max_right i k) hy, e, rfl, rfl⟩

/-- Move a representative arbitrarily far out while preserving the value. -/
theorem prolong {i n : ℕ} (hn : X.cut i ≤ n) {x : V} {y : W} (hx : x ∈ X.K i)
    (hy : y ∈ Y.K i) (d : ℕ) : ∃ v ∈ X.K i,
    (X.S ^ (n + d)) (X.q v) = (X.S ^ n) (X.q x) ∧
    C.B ((X.A ^ (n + d)) v) y = C.B ((X.A ^ n) x) y := by
  obtain ⟨v, hv, e⟩ := X.rewind i d (j := X.q x) ⟨x, hx, rfl⟩
  refine ⟨v, hv, by rw [pow_add, mul_apply_eq_comp, e], ?_⟩
  rw [← C.left _ _ _ _ hv hy, ← C.left _ _ _ _ hx hy, pow_add, mul_apply_eq_comp,
    X.same i n hn (X.pow_mem i d hv) hx ((X.qpow i d hv).trans e)]

theorem unique {j : J} {l : L} {z z' : ℂ} (h : C.Realizes j l z)
    (h' : C.Realizes j l z') : z = z' := by
  obtain ⟨i, n, hn, _, x, hx, y, hy, rfl, rfl, rfl⟩ := h
  obtain ⟨k, m, hm, _, v, hv, w, hw, e, f, rfl⟩ := h'
  let r := max i k
  let d := max (X.cut r) (Y.cut r)
  obtain ⟨a, ha, ea, fa⟩ := C.prolong hn hx hy (m+d)
  obtain ⟨b, hb, eb, fb⟩ := C.prolong hm hv hw (n+d)
  rw [show m+(n+d) = n+(m+d) by omega] at eb fb
  have ha' := X.nested (le_max_left i k) ha
  have hb' := X.nested (le_max_right i k) hb
  have hy' := Y.nested (le_max_left i k) hy
  have hw' := Y.nested (le_max_right i k) hw
  have eq := X.pow_inj _ (ea.trans (eb.trans e).symm)
  have h1 : X.cut r ≤ n+(m+d) := le_trans (le_max_left _ _) (by omega : d ≤ n+(m+d))
  have h2 : Y.cut r ≤ n+(m+d) := le_trans (le_max_right _ _) (by omega : d ≤ n+(m+d))
  rw [← fa, ← fb, ← C.left _ _ _ _ ha' hy', X.same _ _ h1 ha' hb' eq,
    C.left _ _ _ _ hb' hy', ← C.right _ _ _ _ hb' hy', Y.same _ _ h2 hy' hw' f.symm,
    C.right _ _ _ _ hb' hw']

def value (j : J) (l : L) : ℂ := (C.exists_value j l).choose

theorem formula {i n : ℕ} (hn : X.cut i ≤ n) (hm : Y.cut i ≤ n) {x : V} {y : W}
    (hx : x ∈ X.K i) (hy : y ∈ Y.K i) :
    C.value ((X.S ^ n) (X.q x)) (Y.q y) = C.B ((X.A ^ n) x) y :=
  C.unique (C.exists_value _ _).choose_spec ⟨i, n, hn, hm, x, hx, y, hy, rfl, rfl, rfl⟩

theorem joint (j j' : J) (l l' : L) :
    ∃ (i n : ℕ), X.cut i ≤ n ∧ Y.cut i ≤ n ∧
    ∃ x ∈ X.K i, ∃ v ∈ X.K i, ∃ y ∈ Y.K i, ∃ w ∈ Y.K i,
      (X.S ^ n) (X.q x) = j ∧ (X.S ^ n) (X.q v) = j' ∧ Y.q y = l ∧ Y.q w = l' := by
  obtain ⟨a, ha⟩ := X.covered j
  obtain ⟨b, hb⟩ := X.covered j'
  obtain ⟨c, y, hy, rfl⟩ := Y.covered l
  obtain ⟨d, w, hw, rfl⟩ := Y.covered l'
  let i := a+b+c+d
  let n := max (X.cut i) (Y.cut i)
  obtain ⟨x, hx, e⟩ := X.rewind i n (Submodule.map_mono (X.nested (by omega : a ≤ i)) ha)
  obtain ⟨v, hv, f⟩ := X.rewind i n (Submodule.map_mono (X.nested (by omega : b ≤ i)) hb)
  exact ⟨i, n, le_max_left .., le_max_right .., x, hx, v, hv, y, Y.nested (by omega : c ≤ i) hy,
    w, Y.nested (by omega : d ≤ i) hw, e, f, rfl, rfl⟩

/-- Canonical pairing of the two stabilized quotients. -/
def pair : J →ₗ[ℂ] L →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ C.value
  (by
    intro j k l
    obtain ⟨i, n, h, e, x, hx, v, hv, y, hy, _, _, rfl, rfl, rfl, _⟩ := joint j k l l (X := X) (Y := Y)
    rw [← map_add, ← map_add, C.formula h e ((X.K i).add_mem hx hv) hy,
      C.formula h e hx hy, C.formula h e hv hy, map_add, map_add, LinearMap.add_apply])
  (by
    intro c j l
    obtain ⟨i, n, h, e, x, hx, _, _, y, hy, _, _, rfl, _, rfl, _⟩ := joint j j l l (X := X) (Y := Y)
    rw [← map_smul, ← map_smul, C.formula h e ((X.K i).smul_mem c hx) hy,
      C.formula h e hx hy, map_smul, map_smul, LinearMap.smul_apply])
  (by
    intro j l k
    obtain ⟨i, n, h, e, x, hx, _, _, y, hy, w, hw, rfl, _, rfl, rfl⟩ := joint j j l k (X := X) (Y := Y)
    rw [← map_add, C.formula h e hx ((Y.K i).add_mem hy hw), C.formula h e hx hy,
      C.formula h e hx hw, map_add])
  (by
    intro c j l
    obtain ⟨i, n, h, e, x, hx, _, _, y, hy, _, _, rfl, _, rfl, _⟩ := joint j j l l (X := X) (Y := Y)
    rw [← map_smul, C.formula h e hx ((Y.K i).smul_mem c hy), C.formula h e hx hy, map_smul])

theorem asymptotic {i n : ℕ} (hn : X.cut i ≤ n) (hm : Y.cut i ≤ n) {x : V} {y : W}
    (hx : x ∈ X.K i) (hy : y ∈ Y.K i) :
    C.pair ((X.S ^ n) (X.q x)) (Y.q y) = C.B ((X.A ^ n) x) y :=
  C.formula hn hm hx hy

theorem characterized (P : J →ₗ[ℂ] L →ₗ[ℂ] ℂ)
    (h : ∀ i, ∃ d, ∀ n ≥ d, ∀ x ∈ X.K i, ∀ y ∈ Y.K i,
      P ((X.S ^ n) (X.q x)) (Y.q y) = C.B ((X.A ^ n) x) y) : P = C.pair := by
  ext j l
  obtain ⟨a, ha⟩ := X.covered j
  obtain ⟨b, y, hy, rfl⟩ := Y.covered l
  let i := max a b
  obtain ⟨d, hd⟩ := h i
  let n := d + X.cut i + Y.cut i
  obtain ⟨x, hx, rfl⟩ := X.rewind i n (Submodule.map_mono (X.nested (le_max_left a b)) ha)
  have hy' := Y.nested (le_max_right a b) hy
  exact (hd n (by omega) x hx y hy').trans (C.asymptotic (i := i) (n := n)
    (by omega) (by omega) hx hy').symm

theorem separateLeft (j : J) (h : ∀ l, C.pair j l = 0) : j = 0 := by
  obtain ⟨i, hi⟩ := X.covered j
  let n := max (X.cut i) (Y.cut i)
  obtain ⟨x, hx, rfl⟩ := X.rewind i n hi
  have e := C.sepL i _ (X.pow_mem _ n hx) (fun y hy => by
    rw [C.left _ _ _ _ hx hy, ← C.asymptotic (le_max_left ..) (le_max_right ..) hx hy, h])
  rw [← X.qpow _ _ hx, e, map_zero]

theorem separateRight (l : L) (h : ∀ j, C.pair j l = 0) : l = 0 := by
  obtain ⟨i, y, hy, rfl⟩ := Y.covered l
  let n := max (X.cut i) (Y.cut i)
  have e := C.sepR i _ (Y.pow_mem _ n hy) (fun x hx => by
    rw [C.right _ _ _ _ hx hy, ← C.asymptotic (le_max_left ..) (le_max_right ..) hx hy, h])
  apply Y.pow_inj n
  rw [← Y.qpow _ _ hy, e, map_zero, map_zero]

/-- Covariance for a pair of Levi operators commuting with the central translation.
Simultaneous inverse scalar twists are allowed. -/
theorem invariant (f : Module.End ℂ V) (g : Module.End ℂ W)
    (u : Module.End ℂ J) (v : Module.End ℂ L)
    (hf : ∀ x, X.q (f x) = u (X.q x)) (hg : ∀ y, Y.q (g y) = v (Y.q y))
    (cf : Commute X.A f) (cu : Commute X.S u) (inv : ∀ x y, C.B (f x) (g y) = C.B x y)
    (bounded : ∀ i, ∃ k, (∀ x ∈ X.K i, f x ∈ X.K k) ∧ (∀ y ∈ Y.K i, g y ∈ Y.K k))
    (j : J) (l : L) : C.pair (u j) (v l) = C.pair j l := by
  let P := ((C.pair.comp u).flip.comp v).flip
  have ep : P = C.pair := by
    apply C.characterized
    intro i
    obtain ⟨k, hk, hk'⟩ := bounded i
    refine ⟨max (X.cut k) (Y.cut k), ?_⟩
    intro n hn x hx y hy
    change C.pair (u ((X.S ^ n) (X.q x))) (v (Y.q y)) = _
    rw [← mul_apply_eq_comp, ← (cu.pow_left n).eq, mul_apply_eq_comp, ← hf, ← hg,
      C.asymptotic (le_trans (le_max_left ..) hn) (le_trans (le_max_right ..) hn)
        (hk x hx) (hk' y hy), ← mul_apply_eq_comp, (cf.pow_left n).eq, mul_apply_eq_comp, inv]
  exact congrArg (fun p : J →ₗ[ℂ] L →ₗ[ℂ] ℂ => p j l) ep

end Compression
end LanglandsAutomorphic.TateAndAdjoint.Casselman
