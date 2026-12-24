import Mathlib
import Conjectures.Bsd.ClosureExportRadcomP10P12Sig
import Conjectures.Cuts.Refutefc65dbc3f58eb0efb64122fe.UpTheory

/- Counterexample to the frozen BSD P10 GridRichService signature.

The rank on our matrix category is half the dimension. It has an object
of rank one half. On passing to the ultraproduct the interval (0, 1/2)
still has no ranks. We recover every arrow from its kernel relation and
use the gap in lengths to transport both the tensor and the scalar action.
Taking rank one quarter contradicts the asserted service.

This concerns the site's signature. The original C11/WordGrid/Rich.lean
in OpenAI's openai/math has additional hypotheses including ProductLength.
We make no claim against that theorem.

Credits and dependencies
* OpenAI contributors, openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
  lean/OAI/NumberTheory/BSD/RADCOM (Apache-2.0), for the original framework.
* Goldbach BSD desk, ClosureExportRadcomP10P12Sig and its verified imports,
  for the frozen interface and the elementary Sheet lemmas.
* @yanshaokai, ClosureP01SheetUpTheory, for the general ultraproduct existence
  result, the raw sheet builder and the charge construction. We use the
  compatible version by @mathjiajia from the verified P11b submission
  Conjectures.Cuts.Refutefc65dbc3f58eb0efb64122fe.UpTheory.
  Repository https://github.com/CGandGameEngineLearner/goldbach-proofs
  Revision 00163429f099ba31ef6fad5f95f3a76049047d85.
-/

/-!
A strict tensor and symmetry for finite rectangular matrices.
The index convention is that of Mathlib's finProdFinEquiv. The proof uses
Mathlib's Matrix.mul_kronecker_mul for compatibility with composition.
The target Sheet.Tensor is defined in BsdClosureExportRadcomC03V2, adapted
from OpenAI contributors, openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/BSD/RADCOM/Cat/Tensor/Defs.lean (Apache-2.0).
-/
noncomputable section
namespace Conjectures.Bsd.GridCounter.GridMatrix
open scoped Kronecker
variable {K : Type*} [CommSemiring K]
variable {a b c d e f : ℕ}

abbrev Mat (m n : ℕ) (K : Type*) := Matrix (Fin m) (Fin n) K

def flat (i : Fin a) (j : Fin b) : Fin (a*b) := finProdFinEquiv (i,j)

theorem flat_surj (p : Fin (a*b)) : ∃ i j, flat i j = p := by
  obtain ⟨⟨i,j⟩, h⟩ := finProdFinEquiv.surjective p
  exact ⟨i,j,h⟩

theorem flat_inj {i i' : Fin a} {j j' : Fin b} :
    flat i j = flat i' j' ↔ i = i' ∧ j = j' := by
  simp only [flat, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

theorem flat_assoc (i : Fin a) (j : Fin b) (k : Fin c) :
    Fin.cast (Nat.mul_assoc a b c) (flat (flat i j) k) = flat i (flat j k) := by
  apply Fin.ext
  change k.val + c*(j.val + b*i.val) = k.val + c*j.val + b*c*i.val
  ring

def kron (A : Mat a b K) (B : Mat c d K) : Mat (a*c) (b*d) K :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

theorem kron_apply (A : Mat a b K) (B : Mat c d K)
    (i : Fin a) (j : Fin c) (k : Fin b) (l : Fin d) :
    kron A B (flat i j) (flat k l) = A i k * B j l := by
  simp only [kron, flat, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]

theorem kron_mul (A : Mat a b K) (B : Mat b c K) (C : Mat d e K) (D : Mat e f K) :
    kron (A * B) (C * D) = kron A C * kron B D := by
  unfold kron
  rw [Matrix.mul_kronecker_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm _).symm

theorem kron_id (a b : ℕ) :
    kron (1 : Mat a a K) (1 : Mat b b K) = 1 := by
  unfold kron
  rw [Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem kron_add (A B : Mat a b K) (C : Mat c d K) :
    kron (A+B) C = kron A C + kron B C := by
  ext i j
  obtain ⟨i, k, rfl⟩ := flat_surj i
  obtain ⟨j, l, rfl⟩ := flat_surj j
  simp only [Matrix.add_apply, kron_apply, add_mul]

def cross (a b : ℕ) : Mat (b*a) (a*b) K :=
  Matrix.of fun i j =>
    if finProdFinEquiv.symm i = (finProdFinEquiv.symm j).swap then 1 else 0

theorem cross_apply (i : Fin b) (j : Fin a) (k : Fin a) (l : Fin b) :
    cross a b (K := K) (flat i j) (flat k l) =
      if i = l ∧ j = k then 1 else 0 := by
  simp only [cross, Matrix.of_apply, flat, Equiv.symm_apply_apply, Prod.swap_prod_mk, Prod.mk.injEq]

theorem cross_mul (A : Mat (a*b) c K) (i : Fin b) (j : Fin a) (k : Fin c) :
    (cross (K := K) a b * A) (flat i j) k = A (flat j i) k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flat j i)]
  · simp [cross_apply]
  · intro p _ hp
    obtain ⟨u,v,rfl⟩ := flat_surj p
    rw [cross_apply, ite_eq_right, zero_mul]
    exact fun e => hp (flat_inj.mpr ⟨e.2.symm, e.1.symm⟩)
  · simp

theorem mul_cross (A : Mat c (b*a) K) (i : Fin c) (j : Fin a) (k : Fin b) :
    (A * cross (K := K) a b) i (flat j k) = A i (flat k j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flat k j)]
  · simp [cross_apply]
  · intro p _ hp
    obtain ⟨u,v,rfl⟩ := flat_surj p
    rw [cross_apply, ite_eq_right, mul_zero]
    exact fun e => hp (flat_inj.mpr e)
  · simp

theorem cross_cross (a b : ℕ) : (cross a b : Mat _ _ K) * cross (K := K) b a = 1 := by
  ext i j
  obtain ⟨i,k,rfl⟩ := flat_surj i
  obtain ⟨j,l,rfl⟩ := flat_surj j
  simp only [cross_mul, cross_apply, Matrix.one_apply, flat_inj, and_comm]

theorem cross_nat (A : Mat a b K) (B : Mat c d K) :
    cross (K := K) a c * kron A B = kron B A * cross (K := K) b d := by
  ext i j
  obtain ⟨i,k,rfl⟩ := flat_surj i
  obtain ⟨j,l,rfl⟩ := flat_surj j
  rw [cross_mul, mul_cross, kron_apply, kron_apply, mul_comm]


/-- Keeping the dimensions with the matrix turns the tensor associator into an equality. -/
structure Rect (K : Type*) where
  src : ℕ
  tgt : ℕ
  arr : Mat tgt src K

namespace Rect

omit [CommSemiring K] in
theorem mk_ext {A : Mat a b K} {B : Mat c d K} (hs : b = d) (ht : a = c)
    (h : ∀ i j, A i j = B (Fin.cast ht i) (Fin.cast hs j)) :
    mk b a A = mk d c B := by
  subst c d
  have e : A = B := Matrix.ext h
  rw [e]

instance : Mul (Rect K) := ⟨fun x y => mk (x.src*y.src) (x.tgt*y.tgt) (kron x.arr y.arr)⟩
instance : One (Rect K) := ⟨mk 1 1 1⟩

theorem unit_left (A : Rect K) : 1 * A = A := by
  obtain ⟨b,a,A⟩ := A
  apply mk_ext (Nat.one_mul b) (Nat.one_mul a)
  intro i j
  obtain ⟨x, i, rfl⟩ := flat_surj i
  obtain ⟨y, j, rfl⟩ := flat_surj j
  have u {m : ℕ} (t : Fin 1) (p : Fin m) : Fin.cast (Nat.one_mul m) (flat t p) = p := by
    apply Fin.ext
    change p.val + m*t.val = p.val
    rw [Subsingleton.elim t 0]
    simp
  change kron (1 : Mat 1 1 K) A _ _ = _
  rw [kron_apply, u, u, Matrix.one_apply, ite_eq_left (Subsingleton.elim x y), one_mul]

theorem unit_right (A : Rect K) : A * 1 = A := by
  obtain ⟨b,a,A⟩ := A
  apply mk_ext (Nat.mul_one b) (Nat.mul_one a)
  intro i j
  obtain ⟨i, x, rfl⟩ := flat_surj i
  obtain ⟨j, y, rfl⟩ := flat_surj j
  have u {m : ℕ} (t : Fin 1) (p : Fin m) : Fin.cast (Nat.mul_one m) (flat p t) = p := by
    apply Fin.ext
    change t.val + 1*p.val = p.val
    rw [Subsingleton.elim t 0]
    simp
  change kron A (1 : Mat 1 1 K) _ _ = _
  rw [kron_apply, u, u, Matrix.one_apply, ite_eq_left (Subsingleton.elim x y), mul_one]

theorem assoc (A B D : Rect K) : A * B * D = A * (B * D) := by
  obtain ⟨b,a,A⟩ := A
  obtain ⟨d,c,B⟩ := B
  obtain ⟨f,e,D⟩ := D
  apply mk_ext (Nat.mul_assoc b d f) (Nat.mul_assoc a c e)
  intro i j
  obtain ⟨i,z,rfl⟩ := flat_surj i
  obtain ⟨x,y,rfl⟩ := flat_surj i
  obtain ⟨j,r,rfl⟩ := flat_surj j
  obtain ⟨p,q,rfl⟩ := flat_surj j
  change kron (kron A B) D _ _ = kron A (kron B D) _ _
  rw [flat_assoc, flat_assoc, kron_apply, kron_apply, kron_apply, kron_apply, mul_assoc]

instance : Monoid (Rect K) where
  one_mul := unit_left
  mul_one := unit_right
  mul_assoc := assoc

end Rect

/-- Swap the first and third labels after the last two have been exchanged. -/
def leftCross (a b c : ℕ) : Mat ((c*a)*b) (a*(c*b)) K :=
  (kron (cross (K := K) a c) (1 : Mat b b K)).submatrix id (Fin.cast (Nat.mul_assoc a c b).symm)

theorem leftCross_eq (a b c : ℕ) :
    Rect.mk _ _ (kron (cross (K := K) a c) (1 : Mat b b K)) =
      Rect.mk _ _ (leftCross (K := K) a b c) := by
  apply Rect.mk_ext (Nat.mul_assoc a c b) rfl
  intro i j
  simp [leftCross]

theorem hexagon (a b c : ℕ) :
    Rect.mk _ _ (cross (K := K) (a*b) c) =
    Rect.mk _ _ (leftCross (K := K) a b c * kron (1 : Mat a a K) (cross (K := K) b c)) := by
  apply Rect.mk_ext (Nat.mul_assoc a b c) (Nat.mul_assoc c a b).symm
  intro i j
  obtain ⟨z,u,rfl⟩ := flat_surj i
  obtain ⟨x,y,rfl⟩ := flat_surj u
  obtain ⟨v,r,rfl⟩ := flat_surj j
  obtain ⟨p,q,rfl⟩ := flat_surj v
  have fc {l m n : ℕ} (x : Fin l) (y : Fin m) (z : Fin n) :
      Fin.cast (Nat.mul_assoc l m n).symm (flat x (flat y z)) = flat (flat x y) z := by
    rw [← flat_assoc]
    rfl
  rw [fc, flat_assoc, Matrix.mul_apply, Finset.sum_eq_single (flat x (flat z y))]
  · rw [cross_apply, leftCross, Matrix.submatrix_apply, id_eq, fc, kron_apply,
        cross_apply, Matrix.one_apply, kron_apply, Matrix.one_apply, cross_apply]
    simp only [flat_inj, and_self, ite_true, one_mul]
    split_ifs <;> grind
  · intro i _ h
    obtain ⟨u,v,rfl⟩ := flat_surj i
    obtain ⟨s,t,rfl⟩ := flat_surj v
    rw [leftCross, Matrix.submatrix_apply, id_eq, fc, kron_apply, cross_apply, Matrix.one_apply]
    by_cases hz : z = s ∧ x = u
    · rw [ite_eq_right (show y ≠ t from fun ht => h (by rw [← hz.2, ← hz.1, ← ht])), mul_zero, zero_mul]
    · rw [ite_eq_right hz, zero_mul, zero_mul]
  · simp


open Conjectures.Bsd.SeedC03

/-- A faithful matrix presentation closed under sums and composition. -/
structure Realization (C : Sheet) (K : Type 1) [Field K] where
  obj : ℕ ≃ C.Ob
  pack : ∀ {m n : ℕ}, Mat m n K → C.Arr
  src {m n} (A : Mat m n K) : (pack A).src = obj n
  tgt {m n} (A : Mat m n K) : (pack A).tgt = obj m
  inj {m n} : Function.Injective (pack (m := m) (n := n))
  surj (f : C.Arr) : ∃ (m n : ℕ) (A : Mat m n K), pack A = f
  ident (m) : pack (1 : Mat m m K) = (obj m).id
  comp {m n k} (A : Mat k m K) (B : Mat m n K) :
    pack (A*B) = (pack A).comp (pack B)
  add {m n} (A B : Mat m n K) : pack (A+B) = pack A + pack B

namespace Realization
variable {C : Sheet} {L : Type 1} [Field L] (R : Realization C L)

def fromRect (x : Rect L) : C.Arr := R.pack x.arr

theorem fromRect_bijective : Function.Bijective R.fromRect := by
  constructor
  · rintro ⟨n,m,A⟩ ⟨n',m',B⟩ h
    change R.pack A = R.pack B at h
    have hs := congrArg Sheet.Arr.src h
    have ht := congrArg Sheet.Arr.tgt h
    rw [R.src, R.src] at hs
    rw [R.tgt, R.tgt] at ht
    obtain rfl := R.obj.injective hs
    obtain rfl := R.obj.injective ht
    rw [R.inj h]
  · intro f
    obtain ⟨m,n,A,h⟩ := R.surj f
    exact ⟨⟨n,m,A⟩,h⟩

def eqv : Rect L ≃ C.Arr := Equiv.ofBijective R.fromRect R.fromRect_bijective

def braid (X Y : C.Ob) : C.Arr :=
  R.pack (cross (K := L) (R.obj.symm X) (R.obj.symm Y))

theorem braid_obj (a b : ℕ) :
    R.braid (R.obj a) (R.obj b) = R.pack (cross (K := L) a b) := by
  exact congrArg₂ (fun u v => R.pack (cross (K := L) u v))
    (R.obj.symm_apply_apply a) (R.obj.symm_apply_apply b)

theorem hex (a b c : ℕ) :
    R.pack (cross (K := L) (a*b) c) =
      (R.pack (kron (cross (K := L) a c) (1 : Mat b b L))).comp
        (R.pack (kron (1 : Mat a a L) (cross (K := L) b c))) := by
  have hl := congrArg R.fromRect (leftCross_eq (K := L) a b c)
  have he := congrArg R.fromRect (hexagon (K := L) a b c)
  simp only [fromRect] at hl he
  rw [hl, ← R.comp, he]

set_option maxHeartbeats 800000 in
theorem tensor (R : Realization C L) : Nonempty C.Tensor := by
  let _ : Monoid C.Ob := R.obj.symm.monoid
  let _ : Monoid C.Arr := R.eqv.symm.monoid
  have om (a b : ℕ) : R.obj a * R.obj b = R.obj (a*b) := by
    change R.obj (R.obj.symm (R.obj a) * R.obj.symm (R.obj b)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have am {i j k l : ℕ} (A : Mat i j L) (B : Mat k l L) :
      R.pack A * R.pack B = R.pack (kron A B) := by
    change R.eqv (R.eqv.symm (R.eqv ⟨j,i,A⟩) * R.eqv.symm (R.eqv ⟨l,k,B⟩)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨{ obMonoid := inferInstance
            arrMonoid := inferInstance
            braid := R.braid
            src_mul := ?_
            tgt_mul := ?_
            id_one := ?_
            id_mul := ?_
            comp_mul_comp := ?_
            addMul := ?_
            braid_on := ?_
            braid_braid := ?_
            braid_nat := ?_
            braid_mul := ?_ }⟩
  · intro f g
    obtain ⟨_,_,A,rfl⟩ := R.surj f
    obtain ⟨_,_,B,rfl⟩ := R.surj g
    rw [am, R.src, R.src, R.src, om]
  · intro f g
    obtain ⟨_,_,A,rfl⟩ := R.surj f
    obtain ⟨_,_,B,rfl⟩ := R.surj g
    rw [am, R.tgt, R.tgt, R.tgt, om]
  · exact (R.ident 1).symm
  · intro X Y
    obtain ⟨m,rfl⟩ := R.obj.surjective X
    obtain ⟨n,rfl⟩ := R.obj.surjective Y
    rw [om, ← R.ident m, ← R.ident n, am, kron_id, R.ident]
  · intro f g h k hf hk
    obtain ⟨_,_,A,rfl⟩ := R.surj f
    obtain ⟨_,_,B,rfl⟩ := R.surj g
    obtain ⟨_,_,D,rfl⟩ := R.surj h
    obtain ⟨_,_,E,rfl⟩ := R.surj k
    rw [R.tgt, R.src] at hf hk
    obtain rfl := R.obj.injective hf
    obtain rfl := R.obj.injective hk
    rw [← R.comp, ← R.comp, am, am, am, ← R.comp, kron_mul]
  · intro f g h u
    obtain ⟨_,_,A,rfl⟩ := R.surj f
    obtain ⟨_,_,B,rfl⟩ := R.surj g
    obtain ⟨_,_,D,rfl⟩ := R.surj u
    obtain ⟨s,t⟩ := h
    rw [R.src, R.src] at s
    rw [R.tgt, R.tgt] at t
    obtain rfl := R.obj.injective s
    obtain rfl := R.obj.injective t
    rw [← R.add, am, am, am, ← R.add, kron_add]
  · intro X Y
    obtain ⟨m,rfl⟩ := R.obj.surjective X
    obtain ⟨n,rfl⟩ := R.obj.surjective Y
    rw [R.braid_obj, om, om]
    exact ⟨R.src _, R.tgt _⟩
  · intro X Y
    obtain ⟨m,rfl⟩ := R.obj.surjective X
    obtain ⟨n,rfl⟩ := R.obj.surjective Y
    rw [R.braid_obj, R.braid_obj, om, ← R.comp, cross_cross, R.ident]
  · intro f g
    obtain ⟨_,_,A,rfl⟩ := R.surj f
    obtain ⟨_,_,B,rfl⟩ := R.surj g
    rw [R.tgt, R.tgt, R.src, R.src, R.braid_obj, R.braid_obj, am, am,
      ← R.comp, ← R.comp, cross_nat]
  · intro X Y Z
    obtain ⟨m,rfl⟩ := R.obj.surjective X
    obtain ⟨n,rfl⟩ := R.obj.surjective Y
    obtain ⟨k,rfl⟩ := R.obj.surjective Z
    rw [om, R.braid_obj, R.braid_obj, R.braid_obj, ← R.ident n, ← R.ident m, am, am]
    exact R.hex m n k

end Realization
end Conjectures.Bsd.GridCounter.GridMatrix
end

/-!
The base of the counterexample to the frozen GridRichService signature.

The objects are natural numbers.  Their fibers are finite-dimensional vector spaces, the
arrows are linear maps, and the cut charge is half the sum of the dimensions.
This scalar normalization is allowed independently of the tensor structure.

The verified modules UpBuilder and UpTheory by @mathjiajia provide the
P10-compatible version of @yanshaokai's ClosureP01SheetUpTheory and Builder.
We use Builder.Raw to pass from fibers to sheets and Charge.ofFiber and
Charge.strict_of_fiber to assemble the length.  ClosureExportRadcomC06Ext10
provides the sheet API.  These modules draw on OpenAI contributors,
openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM/Cat,
Apache-2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

noncomputable section
namespace Conjectures.Bsd.GridCounter
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

namespace Base

abbrev Label := ULift.{1} ℕ
abbrev Vec (K : Type 1) (A : Label) := Fin A.down → K
def sumLabel (A B : Label) : Label := ⟨A.down + B.down⟩

variable (K : Type 1) [Field K]

theorem dim_vec (A : Label) : Module.finrank K (Vec K A) = A.down :=
  Module.finrank_fin_fun K

def pair (A B : Label) : (Vec K A × Vec K B) ≃ₗ[K] Vec K (sumLabel A B) :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, dim_vec, dim_vec, dim_vec]; rfl)

def wires (A B : Label) : AddSubgroup (Vec K A →+ Vec K B) := by
  refine ⟨⟨⟨{f | ∀ (c : K) x, f (c • x) = c • f x}, ?_⟩, ?_⟩, ?_⟩
  ·
    intro f g hf hg c x
    rw [AddMonoidHom.add_apply, hf, hg, AddMonoidHom.add_apply, smul_add]
  · intro c x; simp
  · intro f hf c x
    rw [AddMonoidHom.neg_apply, hf, AddMonoidHom.neg_apply, smul_neg]

def good {A : Label} (U : AddSubgroup (Vec K A)) : Prop :=
  ∀ (c : K) x, x ∈ U → c • x ∈ U

def raw : Builder.Raw Label (Vec K) where
  zero := ⟨0⟩
  plus := sumLabel
  pair A B := (pair K A B).toAddEquiv
  wire := wires K
  good := good K
  zero_subsingleton := by
    change Subsingleton (Fin 0 → K)
    infer_instance
  wire_id _ _ _ := rfl
  wire_comp := by
    intro A B C f g hf hg c x
    change f (g (c • x)) = c • f (g x)
    rw [hg c x, hf c (g x)]
  wire_inl := by
    intro A B c x
    change pair K A B (c • x, 0) = c • pair K A B (x, 0)
    rw [← map_smul, Prod.smul_mk, smul_zero]
  wire_inr := by
    intro A B c x
    change pair K A B (0, c • x) = c • pair K A B (0, x)
    rw [← map_smul, Prod.smul_mk, smul_zero]
  wire_fst := by
    intro A B c x
    change ((pair K A B).symm (c • x)).1 = c • ((pair K A B).symm x).1
    rw [map_smul]
    rfl
  wire_snd := by
    intro A B c x
    change ((pair K A B).symm (c • x)).2 = c • ((pair K A B).symm x).2
    rw [map_smul]
    rfl
  good_top _ _ _ _ := trivial
  good_bot := by
    intro A c x hx
    change x = 0 at hx
    change c • x = 0
    rw [hx, smul_zero]
  good_inf hu hv c x hx := ⟨hu c x hx.1, hv c x hx.2⟩
  good_map := by
    rintro A B f U hf hu c _ ⟨x,hx,rfl⟩
    exact ⟨c • x, hu c x hx, hf c x⟩
  good_comap := by
    intro A B f V hf hv c x hx
    change f (c • x) ∈ V
    rw [hf c x]
    exact hv c (f x) hx

variable {K} {A B : Label}

theorem linear_of_admits {f : Vec K A →+ Vec K B} (hf : (raw K).Admits f)
    (c : K) (x : Vec K A) : f (c • x) = c • f x := by
  have hx := ((raw K).pair_mem_graph f x (f x)).mpr rfl
  have hs : c • pair K A B (x, f x) ∈ (raw K).graph f := hf c _ hx
  rw [← map_smul] at hs
  exact ((raw K).pair_mem_graph f _ _).mp hs

def arr (f : Vec K A →ₗ[K] Vec K B) : (raw K).sheet.Arr :=
  (raw K).wireArr f.toAddMonoidHom (fun c x => f.map_smul c x)

def toLinear (f : (raw K).sheet.Arr) (A B : Label) : Vec K A →ₗ[K] Vec K B where
  toFun := (raw K).hom A B f
  map_add' := map_add ((raw K).hom A B f)
  map_smul' := linear_of_admits ((raw K).admits_hom A B f)

theorem on_arr (f : Vec K A →ₗ[K] Vec K B) :
    (arr f).On ((raw K).obj A) ((raw K).obj B) := ⟨rfl, rfl⟩

theorem arr_comp {C : Label} (f : Vec K B →ₗ[K] Vec K C) (g : Vec K A →ₗ[K] Vec K B) :
    arr (f.comp g) = (arr f).comp (arr g) :=
  (raw K).arrow_comp f.toAddMonoidHom ((raw K).admits_wire (fun c x => f.map_smul c x))
    g.toAddMonoidHom ((raw K).admits_wire (fun c x => g.map_smul c x))

theorem arr_add (f g : Vec K A →ₗ[K] Vec K B) : arr (f + g) = arr f + arr g :=
  (raw K).arrow_add f.toAddMonoidHom ((raw K).admits_wire (fun c x => f.map_smul c x))
    g.toAddMonoidHom ((raw K).admits_wire (fun c x => g.map_smul c x))

theorem arr_toLinear (f : (raw K).sheet.Arr) :
    arr (toLinear f ((raw K).lab f.src) ((raw K).lab f.tgt)) = f :=
  (raw K).arrow_hom_of_on ⟨rfl,rfl⟩

variable (K)

/-- The part of a cut in a single coordinate is a vector subspace. -/
def space (A : Label) (U : (raw K).sheet.Cut) : Submodule K (Vec K A) where
  toAddSubmonoid := ((raw K).piece A U).toAddSubmonoid
  smul_mem' c x hx := (raw K).piece_good A U c x hx

variable {K}

theorem space_inf (A : Label) (U V : (raw K).sheet.Cut) :
    space K A (U ⊓ V) = space K A U ⊓ space K A V := by
  apply Submodule.toAddSubgroup_injective
  exact (raw K).piece_inf A U V

theorem space_sup (A : Label) (U V : (raw K).sheet.Cut) :
    space K A (U ⊔ V) = space K A U ⊔ space K A V := by
  ext x
  change x ∈ (raw K).piece A (U ⊔ V) ↔ _
  rw [(raw K).piece_sup A U V, AddSubgroup.mem_sup, Submodule.mem_sup]
  rfl

theorem space_full (K : Type 1) [Field K] (A : Label) :
    space K A ((raw K).obj A).full = ⊤ := by
  apply Submodule.toAddSubgroup_injective
  exact (raw K).piece_full A

theorem space_map (f : (raw K).sheet.Arr) (U : (raw K).sheet.Cut) :
    space K ((raw K).lab f.tgt) (f.map U) =
    (space K ((raw K).lab f.src) U).map
      (toLinear f ((raw K).lab f.src) ((raw K).lab f.tgt)) := by
  apply Submodule.toAddSubgroup_injective
  exact (raw K).piece_map (A := (raw K).lab f.src) (B := (raw K).lab f.tgt)
    (a := f) ⟨rfl, rfl⟩ U

theorem space_ker (f : (raw K).sheet.Arr) :
    space K ((raw K).lab f.src) f.ker =
    LinearMap.ker (toLinear f ((raw K).lab f.src) ((raw K).lab f.tgt)) := by
  apply Submodule.toAddSubgroup_injective
  have h := (raw K).piece_comap (A := (raw K).lab f.src) (B := (raw K).lab f.tgt)
    (a := f) ⟨rfl, rfl⟩ ⊥
  rw [(raw K).piece_bot] at h
  exact h

theorem rank_nullity (f : Vec K A →ₗ[K] Vec K B) (V : Submodule K (Vec K A)) :
    Module.finrank K (V.map f) + Module.finrank K (V ⊓ f.ker : Submodule K (Vec K A)) =
      Module.finrank K V := by
  have h := (f.comp V.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
      ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq,
      Submodule.range_subtype] at h
  exact h

variable (K)

def dim (X : (raw K).sheet.Ob) (U : (raw K).sheet.Cut) : ℕ :=
  Module.finrank K (space K ((raw K).lab X) U)

def eval (X : (raw K).sheet.Ob) (U : (raw K).sheet.Cut) : ℝ :=
  (dim K X U : ℝ) / 2

theorem modular (X : (raw K).sheet.Ob) (U V : (raw K).sheet.Cut)
    (_hu : U ≤ X.full) (_hv : V ≤ X.full) :
    eval K X (U ⊓ V) + eval K X (U ⊔ V) = eval K X U + eval K X V := by
  unfold eval dim
  rw [space_inf, space_sup, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add,
    Nat.add_comm, Submodule.finrank_sup_add_finrank_inf_eq]

theorem nullity (f : (raw K).sheet.Arr) (U : (raw K).sheet.Cut)
    (_hu : U ≤ f.src.full) :
    eval K f.tgt (f.map U) + eval K f.src (U ⊓ f.ker) = eval K f.src U := by
  unfold eval dim
  rw [space_map, space_inf, space_ker, ← add_div, ← Nat.cast_add, rank_nullity]

def charge : (raw K).sheet.Charge :=
  Charge.ofFiber (eval K) (modular K) (nullity K)

theorem strict_charge : StrictMono (charge K) := by
  apply (charge K).strict_of_fiber
  intro X U V huv hv
  have hu := huv.le.trans hv
  have hne : space K ((raw K).lab X) U ≠ space K ((raw K).lab X) V := by
    intro h
    apply huv.ne
    have e : (raw K).piece ((raw K).lab X) U = (raw K).piece ((raw K).lab X) V :=
      congrArg Submodule.toAddSubgroup h
    exact ((raw K).cut_piece_of_le (A := (raw K).lab X) hu).symm.trans
      (((raw K).cut_congr e).trans ((raw K).cut_piece_of_le (A := (raw K).lab X) hv))
  have lt : space K ((raw K).lab X) U < space K ((raw K).lab X) V :=
    lt_of_le_of_ne ((raw K).piece_mono _ huv.le) hne
  unfold charge
  rw [Charge.ofFiber_eval hu, Charge.ofFiber_eval hv]
  exact div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt lt)) (by norm_num)

instance length : (raw K).sheet.Length := (charge K).toLength (strict_charge K).monotone

instance ranked : (raw K).sheet.Ranked := ⟨strict_charge K⟩

theorem length_form (X : (raw K).sheet.Ob) :
    X.rk = ((raw K).lab X).down / (2 : ℝ) := by
  change (charge K).obj X = _
  rw [charge, Charge.ofFiber_obj, eval, dim]
  rw [show space K ((raw K).lab X) X.full = ⊤ from space_full K ((raw K).lab X)]
  rw [finrank_top, dim_vec]

theorem bounded_finite (x : ℝ) : Set.Finite {A : (raw K).sheet.Ob | A.rk ≤ x} := by
  let d : (raw K).sheet.Ob → ℕ := fun A => ((raw K).lab A).down
  have hd : Function.Injective d := fun _ _ e => ULift.down_injective e
  apply ((Set.finite_Iic ⌈2*x⌉₊).preimage hd.injOn).subset
  intro X hx
  change X.rk ≤ x at hx
  rw [length_form] at hx
  change d X ≤ ⌈2*x⌉₊
  have h : (d X : ℝ) ≤ 2*x := by
    change (((raw K).lab X).down : ℝ) ≤ 2*x
    linarith
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

theorem half_integer (U : (raw K).sheet.Cut) :
    ∃ n : ℕ, len U = (n : ℝ) / 2 := by
  refine ⟨∑ X ∈ U.support_up, dim K X (U ⊓ X.full), ?_⟩
  change (charge K) U = _
  rw [Charge.eq_sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun X _ => ?_
  exact Charge.ofFiber_eval (e := eval K) (hv := modular K) (hm := nullity K)
    (X := X) inf_le_right

theorem separated (U V : (raw K).sheet.Cut) (h : U < V) :
    len U + 1/2 ≤ len V := by
  have hlt : len U < len V := strict_charge K h
  obtain ⟨u,hu⟩ := half_integer K U
  obtain ⟨v,hv⟩ := half_integer K V
  rw [hu,hv] at hlt ⊢
  have hUV : u < v := Nat.cast_lt (α := ℝ) |>.mp (by linarith)
  have e : (u : ℝ) + 1 ≤ v := by exact_mod_cast hUV
  linarith

theorem gap (U : (raw K).sheet.Cut) : U = ⊥ ∨ 1/2 ≤ len U := by
  rcases eq_or_ne U ⊥ with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa using separated K ⊥ U (bot_lt_iff_ne_bot.mpr h))

variable {K}

theorem arr_surj (f : (raw K).sheet.Arr) :
    ∃ (A B : Label) (g : Vec K A →ₗ[K] Vec K B), arr g = f :=
  ⟨_, _, _, arr_toLinear f⟩

theorem arr_inj : Function.Injective
    (arr (K := K) (A := A) (B := B)) := by
  intro f g h
  have h' : f.toAddMonoidHom = g.toAddMonoidHom :=
    ((raw K).arrow_inj f.toAddMonoidHom ((raw K).admits_wire (fun c x => f.map_smul c x))
      g.toAddMonoidHom ((raw K).admits_wire (fun c x => g.map_smul c x))).mp h
  exact LinearMap.ext (fun x => DFunLike.congr_fun h' x)

def scale (c : K) (A : Label) : Vec K A →ₗ[K] Vec K A :=
  c • (LinearMap.id : Vec K A →ₗ[K] Vec K A)

def center (c : K) : (raw K).sheet.Center where
  app X := arr (scale c ((raw K).lab X))
  on _ := ⟨rfl,rfl⟩
  natural f := by
    obtain ⟨A, B, g, rfl⟩ := arr_surj f
    change (arr g).comp (arr (scale c A)) = (arr (scale c B)).comp (arr g)
    rw [← arr_comp, ← arr_comp]
    exact congrArg arr (LinearMap.ext (fun x => g.map_smul c x))
  stable X U _ := by
    apply Arr.map_le_iff.mpr
    intro x hx
    let A := (raw K).lab X
    exact ((raw K).mem_piece A U _).mp
      ((raw K).piece_good A U c _ ((raw K).eval_mem_piece A hx))

abbrev linear (φ : KB →+* K) : (raw K).sheet.Linear KB where
  scalar a := center (φ a)
  add X a b := by
    let A := (raw K).lab X
    change arr (scale (φ (a+b)) A) = arr (scale (φ a) A) + arr (scale (φ b) A)
    rw [← arr_add, map_add]
    exact congrArg arr (LinearMap.ext (fun x => add_smul (φ a) (φ b) x))
  mul X a b := by
    let A := (raw K).lab X
    change arr (scale (φ (a*b)) A) = (arr (scale (φ a) A)).comp (arr (scale (φ b) A))
    rw [← arr_comp, map_mul]
    exact congrArg arr (LinearMap.ext (fun x => mul_smul (φ a) (φ b) x))
  one X := by
    let A := (raw K).lab X
    change arr (scale (φ 1) A) = arr (LinearMap.id : Vec K A →ₗ[K] Vec K A)
    rw [map_one]
    exact congrArg arr (LinearMap.ext (fun x => one_smul K x))

variable (K)

def coordinates : ℕ ≃ (raw K).sheet.Ob where
  toFun n := (raw K).obj ⟨n⟩
  invFun X := ((raw K).lab X).down
  left_inv _ := rfl
  right_inv _ := rfl

def pack {m n : ℕ} (M : GridMatrix.Mat m n K) : (raw K).sheet.Arr :=
  arr (A := ⟨n⟩) (B := ⟨m⟩) M.toLin'

theorem tensor : Nonempty (raw K).sheet.Tensor := by
  apply GridMatrix.Realization.tensor (L := K)
  refine { obj := coordinates K, pack := @pack K _,
           src := fun _ => rfl, tgt := fun _ => rfl,
           inj := ?_, surj := ?_, ident := ?_, comp := ?_, add := ?_ }
  · intro m n A B h
    exact Matrix.toLin'.injective (arr_inj (A := ⟨n⟩) (B := ⟨m⟩) h)
  · intro f
    obtain ⟨A, B, g, rfl⟩ := arr_surj f
    refine ⟨B.down, A.down, LinearMap.toMatrix' g, ?_⟩
    unfold pack
    rw [Matrix.toLin'_toMatrix']
  · intro m
    unfold pack
    rw [Matrix.toLin'_one]
    rfl
  · intro m n k A B
    unfold pack
    rw [Matrix.toLin'_mul]
    exact arr_comp (A := ⟨n⟩) (B := ⟨m⟩) (C := ⟨k⟩) A.toLin' B.toLin'
  · intro m n A B
    unfold pack
    rw [map_add]
    exact arr_add (A := ⟨n⟩) (B := ⟨m⟩) A.toLin' B.toLin'

end Base

theorem exists_grid_base :
    ∃ (N : Sheet) (_ : N.Length) (_ : N.Tensor) (_ : N.Linear KB) (_ : N.Ranked),
      (∃ X : N.Ob, 0 < X.rk ∧ X.rk < 1) ∧
      (∀ A : N.Cut, A = ⊥ ∨ 1/2 ≤ len A) ∧
      (∀ x : ℝ, Set.Finite {A : N.Ob | A.rk ≤ x}) ∧
      (∀ A B : N.Cut, A < B → len A + 1/2 ≤ len B) := by
  let K := ULift.{1} KB
  obtain ⟨t⟩ := Base.tensor K
  refine ⟨(Base.raw K).sheet, Base.length K, t,
    Base.linear (ULift.ringEquiv.symm.toRingHom : KB →+* K), Base.ranked K,
    ⟨(Base.raw K).obj ⟨1⟩, ?_⟩, Base.gap K, Base.bounded_finite K, Base.separated K⟩
  rw [Base.length_form]
  change 0 < ((1 : ℕ) : ℝ) / 2 ∧ ((1 : ℕ) : ℝ) / 2 < 1
  norm_num

end Conjectures.Bsd.GridCounter
end

/-!
A tensor product and a scalar action on a discrete-rank ultraproduct.
The bounded object families are eventually constant. For arrows, discreteness
makes equality of the lifted maps equivalent to eventual equality.
-/

noncomputable section

namespace Conjectures.Bsd.GridCounter

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Filter
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology

namespace Transfer

variable {ι : Type 1} {U : Ultrafilter ι} {N : Sheet} [N.Length]

abbrev Bounded (U : Ultrafilter ι) {N : Sheet} [N.Length] (X : ι → N.Ob) :=
  UP.Fits U (C := fun _ => N) X

abbrev BoundedArr (U : Ultrafilter ι) {N : Sheet} [N.Length] (f : ι → N.Arr) :=
  UP.FitsArr U (C := fun _ => N) f

variable {M : UP.Model U (fun _ => N)}

structure Context (M : UP.Model U (fun _ => N)) : Prop where
  small : ∀ x : ℝ, Set.Finite {a : N.Ob | a.rk ≤ x}
  onto : ∀ f : M.D.Arr, ∃ g : ι → N.Arr, BoundedArr U g ∧ M.data.arr g = f
  gap : ∀ A : N.Cut, A = ⊥ ∨ 1 / 2 ≤ len A

theorem bconst (X : N.Ob) : Bounded U (fun _ => X) :=
  ⟨X.rk, Eventually.of_forall fun _ => le_rfl⟩

theorem plusNeg {C : Sheet} {f g : C.Arr} (p : f.Par g) (x : C.El) :
    (f + -g) x = f x - g x := by
  change f.run x + C.pr f.tgt ((-g.run) (C.pr f.src x)) = _
  rw [p.tgt, p.src, AddMonoidHom.neg_apply, C.src_rule g.good, map_neg,
    C.pr_self _ (C.tgt_rule g.good x), sub_eq_add_neg]

omit [N.Length] in
theorem minusSelf (f : N.Arr) : (f + -f).im = ⊥ := by
  apply bot_unique
  intro x hx
  change x ∈ f.src.full.sg.map (f + -f).run at hx
  obtain ⟨y, _, hy⟩ := hx
  change (f + -f) y = x at hy
  rw [plusNeg ⟨rfl, rfl⟩, sub_self] at hy
  exact AddSubgroup.mem_bot.mpr hy.symm

omit [N.Length] in
theorem minusBot {f g : N.Arr} (p : f.Par g) (h : (f + -g).im = ⊥) : f = g := by
  have r : f.run = g.run := by
    refine AddMonoidHom.ext fun x => ?_
    have hh : (f + -g) x ∈ (f + -g).im := by
      refine ⟨N.pr f.src x, N.pr_mem f.src x, ?_⟩
      exact N.src_rule (f + -g).good x
    rw [h] at hh
    have e : (f + -g) x = 0 := AddSubgroup.mem_bot.mp hh
    rw [plusNeg p] at e
    exact sub_eq_zero.mp e
  obtain ⟨hs, ht⟩ := p
  cases f
  cases g
  cases hs
  cases ht
  cases r
  rfl

theorem image {f : ι → N.Arr} (M : UP.Model U (fun _ => N)) (hf : BoundedArr U f) :
    M.data.cut (fun i => (f i).im) = (M.data.arr f).im := by
  unfold Arr.im
  rw [M.data.cut_map hf (.full hf.src), M.data.cut_full hf.src, M.data.src_arr]

theorem inj (E : Context M) {f g : ι → N.Arr} (hf : BoundedArr U f) (hg : BoundedArr U g)
    (h : M.data.arr f = M.data.arr g) : ∀ᶠ i in (U : Filter ι), f i = g i := by
  have hs := M.data.ob_reflect hf.src hg.src
    ((M.data.src_arr f).symm.trans ((congrArg Arr.src h).trans (M.data.src_arr g)))
  have ht := M.data.ob_reflect hf.tgt hg.tgt
    ((M.data.tgt_arr f).symm.trans ((congrArg Arr.tgt h).trans (M.data.tgt_arr g)))
  have hng : BoundedArr U (fun i => -g i) := ⟨hg.src, hg.tgt⟩
  have hf' : BoundedArr U (fun i => f i + -g i) := ⟨hf.src, hf.tgt⟩
  have hg' : BoundedArr U (fun i => g i + -g i) := ⟨hg.src, hg.tgt⟩
  have hz : M.data.cut (fun i => (f i + -g i).im) = ⊥ := by
    have eq : M.data.arr (fun i => f i + -g i) = M.data.arr (fun i => g i + -g i) := by
      rw [M.data.arr_add hf hng, M.data.arr_add hg hng, h]
    rw [image M hf', eq, ← image M hg']
    exact (M.data.cut_congr (A := fun i => (g i + -g i).im) (B := fun _ => ⊥)
      (Eventually.of_forall fun i => minusSelf (g i))).trans M.data.cut_bot
  have hm : UP.FitsCut U (C := fun _ => N) (fun i => (f i + -g i).im) := by
    refine .mono (.full hf.tgt) (Eventually.of_forall fun i => ?_)
    intro y hy
    obtain ⟨x, _, rfl⟩ := hy
    exact N.tgt_rule (f i + -g i).good x
  have hl := M.data.cut_len hm
  rw [hz, Cut.len_bot] at hl
  have hsml := hl.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
  filter_upwards [hs, ht, hsml] with i h₁ h₂ h₃
  exact minusBot ⟨h₁, h₂⟩ ((E.gap _).resolve_right (not_le.mpr h₃))

theorem eventual (E : Context M) {X : ι → N.Ob} (h : Bounded U X) :
    ∃ x, ∀ᶠ i in (U : Filter ι), X i = x := by
  obtain ⟨b, hb⟩ := h
  by_contra! hn
  have hne : ∀ᶠ i in (U : Filter ι), ∀ x ∈ {a : N.Ob | a.rk ≤ b}, X i ≠ x := by
    rw [eventually_all_finite (E.small b)]
    intro x _
    exact hn x
  obtain ⟨i, hi, hx⟩ := (hb.and hne).exists
  exact hx (X i) hi rfl

variable [N.Tensor] {X Y : ι → N.Ob} {f g : ι → N.Arr}

theorem bmul (E : Context M) (hX : Bounded U X) (hY : Bounded U Y) :
    Bounded U (fun i => X i * Y i) := by
  obtain ⟨x, hx⟩ := eventual E hX
  obtain ⟨y, hy⟩ := eventual E hY
  refine ⟨(x * y).rk, ?_⟩
  filter_upwards [hx, hy] with i hi hj
  simp only [hi, hj, le_refl]

theorem amul (E : Context M) (hf : BoundedArr U f) (hg : BoundedArr U g) :
    BoundedArr U (fun i => f i * g i) := by
  constructor
  · simp only [Tensor.src_mul]
    exact bmul E hf.src hg.src
  · simp only [Tensor.tgt_mul]
    exact bmul E hf.tgt hg.tgt

theorem bbraid (E : Context M) (hX : Bounded U X) (hY : Bounded U Y) :
    BoundedArr U (fun i => Tensor.braid (X i) (Y i)) := by
  constructor
  · simp only [(Tensor.braid_on _ _).src]
    exact bmul E hX hY
  · simp only [(Tensor.braid_on _ _).tgt]
    exact bmul E hY hX

def repO (M : UP.Model U (fun _ => N)) (x : M.D.Ob) := (M.data.ob_lift x).choose

omit [N.Tensor] in
theorem obRep (M : UP.Model U (fun _ => N)) (hX : Bounded U X) :
    ∀ᶠ i in (U : Filter ι), repO M (M.data.ob X) i = X i :=
  M.data.ob_reflect (M.data.ob_lift _).choose_spec.1 hX (M.data.ob_lift _).choose_spec.2

def repA (E : Context M) (a : M.D.Arr) := (E.onto a).choose

omit [N.Tensor] in
theorem arrRep (E : Context M) (hf : BoundedArr U f) :
    ∀ᶠ i in (U : Filter ι), repA E (M.data.arr f) i = f i :=
  inj E (E.onto _).choose_spec.1 hf (E.onto _).choose_spec.2

def objMul (M : UP.Model U (fun _ => N)) (x y : M.D.Ob) : M.D.Ob :=
  M.data.ob (fun i => repO M x i * repO M y i)

theorem objMulMk (M : UP.Model U (fun _ => N)) (hX : Bounded U X) (hY : Bounded U Y) :
    objMul M (M.data.ob X) (M.data.ob Y) = M.data.ob (fun i => X i * Y i) := by
  apply M.data.ob_congr
  filter_upwards [obRep M hX, obRep M hY] with i hi hj
  rw [hi, hj]

def arrMul (E : Context M) (a b : M.D.Arr) : M.D.Arr :=
  M.data.arr (fun i => repA E a i * repA E b i)

theorem arrMulMk (E : Context M) (hf : BoundedArr U f) (hg : BoundedArr U g) :
    arrMul E (M.data.arr f) (M.data.arr g) = M.data.arr (fun i => f i * g i) := by
  apply M.data.arr_congr
  filter_upwards [arrRep E hf, arrRep E hg] with i hi hj
  rw [hi, hj]

def braid (M : UP.Model U (fun _ => N)) (x y : M.D.Ob) : M.D.Arr :=
  M.data.arr (fun i => Tensor.braid (repO M x i) (repO M y i))

theorem braidMk (M : UP.Model U (fun _ => N)) (hX : Bounded U X) (hY : Bounded U Y) :
    braid M (M.data.ob X) (M.data.ob Y) =
      M.data.arr (fun i => Tensor.braid (X i) (Y i)) := by
  apply M.data.arr_congr
  filter_upwards [obRep M hX, obRep M hY] with i hi hj
  rw [hi, hj]

abbrev omon (E : Context M) : Monoid M.D.Ob where
  mul := objMul M
  one := M.data.ob (fun _ => 1)
  one_mul x := by
    obtain ⟨a, ha, rfl⟩ := M.data.ob_lift x
    change objMul M (M.data.ob (fun _ => 1)) (M.data.ob a) = M.data.ob a
    rw [objMulMk M (bconst 1) ha]
    exact M.data.ob_congr (Eventually.of_forall fun _ => one_mul _)
  mul_one x := by
    obtain ⟨a, ha, rfl⟩ := M.data.ob_lift x
    change objMul M (M.data.ob a) (M.data.ob (fun _ => 1)) = M.data.ob a
    rw [objMulMk M ha (bconst 1)]
    exact M.data.ob_congr (Eventually.of_forall fun _ => mul_one _)
  mul_assoc x y z := by
    obtain ⟨a, ha, rfl⟩ := M.data.ob_lift x
    obtain ⟨b, hb, rfl⟩ := M.data.ob_lift y
    obtain ⟨c, hc, rfl⟩ := M.data.ob_lift z
    change objMul M (objMul M _ _) _ = objMul M _ (objMul M _ _)
    rw [objMulMk M ha hb, objMulMk M hb hc, objMulMk M (bmul E ha hb) hc,
      objMulMk M ha (bmul E hb hc)]
    exact M.data.ob_congr (Eventually.of_forall fun _ => mul_assoc _ _ _)

omit [N.Tensor] in
theorem aconst (a : N.Arr) : BoundedArr U (fun _ => a) :=
  ⟨bconst a.src, bconst a.tgt⟩

abbrev amon (E : Context M) : Monoid M.D.Arr where
  mul := arrMul E
  one := M.data.arr (fun _ => 1)
  one_mul x := by
    obtain ⟨a, ha, rfl⟩ := E.onto x
    change arrMul E (M.data.arr (fun _ => 1)) (M.data.arr a) = M.data.arr a
    rw [arrMulMk E (aconst 1) ha]
    exact M.data.arr_congr (Eventually.of_forall fun _ => one_mul _)
  mul_one x := by
    obtain ⟨a, ha, rfl⟩ := E.onto x
    change arrMul E (M.data.arr a) (M.data.arr (fun _ => 1)) = M.data.arr a
    rw [arrMulMk E ha (aconst 1)]
    exact M.data.arr_congr (Eventually.of_forall fun _ => mul_one _)
  mul_assoc x y z := by
    obtain ⟨a, ha, rfl⟩ := E.onto x
    obtain ⟨b, hb, rfl⟩ := E.onto y
    obtain ⟨c, hc, rfl⟩ := E.onto z
    change arrMul E (arrMul E _ _) _ = arrMul E _ (arrMul E _ _)
    rw [arrMulMk E ha hb, arrMulMk E hb hc, arrMulMk E (amul E ha hb) hc,
      arrMulMk E ha (amul E hb hc)]
    exact M.data.arr_congr (Eventually.of_forall fun _ => mul_assoc _ _ _)

omit [N.Tensor] in
theorem bid (hX : Bounded U X) : BoundedArr U (fun i => (X i).id) :=
  ⟨hX, hX⟩

omit [N.Tensor] in
theorem composable (M : UP.Model U (fun _ => N)) (hf : BoundedArr U f)
    (hg : BoundedArr U g) (h : (M.data.arr g).tgt = (M.data.arr f).src) :
    ∀ᶠ i in (U : Filter ι), (g i).tgt = (f i).src := by
  rw [M.data.tgt_arr, M.data.src_arr] at h
  exact M.data.ob_reflect hg.tgt hf.src h

abbrev tensor (E : Context M) : M.D.Tensor := by
  letI : Monoid M.D.Ob := omon E
  letI : Monoid M.D.Arr := amon E
  have om {X Y : ι → N.Ob} (hX : Bounded U X) (hY : Bounded U Y) :
      M.data.ob X * M.data.ob Y = M.data.ob (fun i => X i * Y i) :=
    objMulMk M hX hY
  have am {f g : ι → N.Arr} (hf : BoundedArr U f) (hg : BoundedArr U g) :
      M.data.arr f * M.data.arr g = M.data.arr (fun i => f i * g i) :=
    arrMulMk E hf hg
  refine {
    obMonoid := omon E
    arrMonoid := amon E
    braid := braid M
    src_mul := ?_
    tgt_mul := ?_
    id_one := ?_
    id_mul := ?_
    comp_mul_comp := ?_
    addMul := ?_
    braid_on := ?_
    braid_braid := ?_
    braid_nat := ?_
    braid_mul := ?_
  }
  · intro f g
    obtain ⟨a, ha, rfl⟩ := E.onto f
    obtain ⟨b, hb, rfl⟩ := E.onto g
    rw [am ha hb, M.data.src_arr, M.data.src_arr, M.data.src_arr, om ha.src hb.src]
    exact M.data.ob_congr (Eventually.of_forall fun i => Tensor.src_mul (a i) (b i))
  · intro f g
    obtain ⟨a, ha, rfl⟩ := E.onto f
    obtain ⟨b, hb, rfl⟩ := E.onto g
    rw [am ha hb, M.data.tgt_arr, M.data.tgt_arr, M.data.tgt_arr, om ha.tgt hb.tgt]
    exact M.data.ob_congr (Eventually.of_forall fun i => Tensor.tgt_mul (a i) (b i))
  · change (M.data.ob (fun _ => 1)).id = M.data.arr (fun _ => 1)
    rw [← M.data.arr_id (bconst (1 : N.Ob))]
    exact M.data.arr_congr (Eventually.of_forall fun _ => Tensor.id_one)
  · intro x y
    obtain ⟨a, ha, rfl⟩ := M.data.ob_lift x
    obtain ⟨b, hb, rfl⟩ := M.data.ob_lift y
    rw [om ha hb, ← M.data.arr_id (bmul E ha hb), ← M.data.arr_id ha,
      ← M.data.arr_id hb, am (bid ha) (bid hb)]
    exact M.data.arr_congr (Eventually.of_forall fun i => Tensor.id_mul (a i) (b i))
  · intro f g h k hfg hhk
    obtain ⟨a, ha, rfl⟩ := E.onto f
    obtain ⟨b, hb, rfl⟩ := E.onto g
    obtain ⟨c, hc, rfl⟩ := E.onto h
    obtain ⟨d, hd, rfl⟩ := E.onto k
    have hab : BoundedArr U (fun i => (a i).comp (b i)) := ⟨hb.src, ha.tgt⟩
    have hcd : BoundedArr U (fun i => (c i).comp (d i)) := ⟨hd.src, hc.tgt⟩
    rw [← M.data.arr_comp ha hb, ← M.data.arr_comp hc hd, am hab hcd,
      am ha hc, am hb hd, ← M.data.arr_comp (amul E ha hc) (amul E hb hd)]
    apply M.data.arr_congr
    filter_upwards [composable M ha hb hfg, composable M hc hd hhk] with i hi hj
    exact Tensor.comp_mul_comp hi hj
  · intro f g hp h
    obtain ⟨a, ha, rfl⟩ := E.onto f
    obtain ⟨b, hb, rfl⟩ := E.onto g
    obtain ⟨c, hc, rfl⟩ := E.onto h
    obtain ⟨hs, ht⟩ := hp
    rw [M.data.src_arr, M.data.src_arr] at hs
    rw [M.data.tgt_arr, M.data.tgt_arr] at ht
    have hab : BoundedArr U (fun i => a i + b i) := ⟨ha.src, ha.tgt⟩
    rw [← M.data.arr_add ha hb, am hab hc, am ha hc, am hb hc,
      ← M.data.arr_add (amul E ha hc) (amul E hb hc)]
    apply M.data.arr_congr
    filter_upwards [M.data.ob_reflect ha.src hb.src hs, M.data.ob_reflect ha.tgt hb.tgt ht]
      with i hi hj
    exact Tensor.add_mul ⟨hi, hj⟩ _
  · intro x y
    obtain ⟨a, ha, rfl⟩ := M.data.ob_lift x
    obtain ⟨b, hb, rfl⟩ := M.data.ob_lift y
    rw [braidMk M ha hb, om ha hb, om hb ha]
    constructor
    · rw [M.data.src_arr]
      exact M.data.ob_congr (Eventually.of_forall fun i => (Tensor.braid_on (a i) (b i)).src)
    · rw [M.data.tgt_arr]
      exact M.data.ob_congr (Eventually.of_forall fun i => (Tensor.braid_on (a i) (b i)).tgt)
  · intro x y
    obtain ⟨a, ha, rfl⟩ := M.data.ob_lift x
    obtain ⟨b, hb, rfl⟩ := M.data.ob_lift y
    rw [braidMk M ha hb, braidMk M hb ha, om hb ha, ← M.data.arr_id (bmul E hb ha),
      ← M.data.arr_comp (bbraid E ha hb) (bbraid E hb ha)]
    exact M.data.arr_congr (Eventually.of_forall fun i => Tensor.braid_braid (a i) (b i))
  · intro f g
    obtain ⟨a, ha, rfl⟩ := E.onto f
    obtain ⟨b, hb, rfl⟩ := E.onto g
    rw [M.data.tgt_arr, M.data.tgt_arr, M.data.src_arr, M.data.src_arr,
      braidMk M ha.tgt hb.tgt, braidMk M ha.src hb.src, am ha hb, am hb ha,
      ← M.data.arr_comp (bbraid E ha.tgt hb.tgt) (amul E ha hb),
      ← M.data.arr_comp (amul E hb ha) (bbraid E ha.src hb.src)]
    exact M.data.arr_congr (Eventually.of_forall fun i => Tensor.braid_nat (a i) (b i))
  · intro x y z
    obtain ⟨a, ha, rfl⟩ := M.data.ob_lift x
    obtain ⟨b, hb, rfl⟩ := M.data.ob_lift y
    obtain ⟨c, hc, rfl⟩ := M.data.ob_lift z
    rw [om ha hb, braidMk M (bmul E ha hb) hc, braidMk M ha hc, braidMk M hb hc,
      ← M.data.arr_id ha, ← M.data.arr_id hb, am (bbraid E ha hc) (bid hb),
      am (bid ha) (bbraid E hb hc), ← M.data.arr_comp
        (amul E (bbraid E ha hc) (bid hb)) (amul E (bid ha) (bbraid E hb hc))]
    exact M.data.arr_congr (Eventually.of_forall fun i => Tensor.braid_mul (a i) (b i) (c i))

variable [N.Linear KB]

def sc (M : UP.Model U (fun _ => N)) (a : KB) (x : M.D.Ob) : M.D.Arr :=
  M.data.arr (fun i => (Linear.scalar (C := N) a).app (repO M x i))

omit [N.Tensor] in
theorem scMk (M : UP.Model U (fun _ => N)) (a : KB) (hX : Bounded U X) :
    sc M a (M.data.ob X) = M.data.arr (fun i => (Linear.scalar (C := N) a).app (X i)) := by
  apply M.data.arr_congr
  filter_upwards [obRep M hX] with i hi
  rw [hi]

omit [N.Tensor] in
theorem bsc (a : KB) (hX : Bounded U X) :
    BoundedArr U (fun i => (Linear.scalar (C := N) a).app (X i)) := by
  constructor
  · simp only [((Linear.scalar (C := N) a).on _).src]
    exact hX
  · simp only [((Linear.scalar (C := N) a).on _).tgt]
    exact hX

omit [N.Tensor] [N.Linear KB] in
theorem cutMono (M : UP.Model U (fun _ => N)) {A B : ι → N.Cut}
    (ha : UP.FitsCut U (C := fun _ => N) A) (hb : UP.FitsCut U (C := fun _ => N) B)
    (h : ∀ i, A i ≤ B i) : M.data.cut A ≤ M.data.cut B := by
  apply inf_eq_left.mp
  rw [← M.data.cut_inf ha hb]
  exact M.data.cut_congr (Eventually.of_forall fun i => inf_eq_left.mpr (h i))

def center (E : Context M) (a : KB) : M.D.Center where
  app := sc M a
  on x := by
    obtain ⟨y, hy, rfl⟩ := M.data.ob_lift x
    rw [scMk M a hy]
    constructor
    · rw [M.data.src_arr]
      exact M.data.ob_congr (Eventually.of_forall fun i => ((Linear.scalar a).on (y i)).src)
    · rw [M.data.tgt_arr]
      exact M.data.ob_congr (Eventually.of_forall fun i => ((Linear.scalar a).on (y i)).tgt)
  natural f := by
    obtain ⟨g, hg, rfl⟩ := E.onto f
    rw [M.data.src_arr, M.data.tgt_arr, scMk M a hg.src, scMk M a hg.tgt,
      ← M.data.arr_comp hg (bsc a hg.src), ← M.data.arr_comp (bsc a hg.tgt) hg]
    exact M.data.arr_congr (Eventually.of_forall fun i => (Linear.scalar a).natural (g i))
  stable x V h := by
    obtain ⟨y, hy, rfl⟩ := M.data.ob_lift x
    obtain ⟨B, hB, rfl⟩ := M.data.cut_lift V
    let A := fun i => B i ⊓ (y i).full
    have hA : UP.FitsCut U (C := fun _ => N) A :=
      .mono hB (Eventually.of_forall fun _ => inf_le_left)
    have e : M.data.cut A = M.data.cut B := by
      unfold A
      rw [M.data.cut_inf hB (.full hy), M.data.cut_full hy, inf_eq_left.mpr h]
    rw [scMk M a hy, ← e, ← M.data.cut_map (bsc a hy) hA]
    have hle : ∀ i, ((Linear.scalar (C := N) a).app (y i)).map (A i) ≤ A i :=
      fun i => (Linear.scalar a).stable (y i) (A i) inf_le_right
    exact cutMono M (.mono hA (Eventually.of_forall hle)) hA hle

abbrev linear (E : Context M) : M.D.Linear KB where
  scalar := center E
  add x a b := by
    obtain ⟨y, hy, rfl⟩ := M.data.ob_lift x
    change sc M (a+b) _ = sc M a _ + sc M b _
    rw [scMk M (a+b) hy, scMk M a hy, scMk M b hy, ← M.data.arr_add (bsc a hy) (bsc b hy)]
    exact M.data.arr_congr (Eventually.of_forall fun i => Linear.add (y i) a b)
  mul x a b := by
    obtain ⟨y, hy, rfl⟩ := M.data.ob_lift x
    change sc M (a*b) _ = (sc M a _).comp (sc M b _)
    rw [scMk M (a*b) hy, scMk M a hy, scMk M b hy, ← M.data.arr_comp (bsc a hy) (bsc b hy)]
    exact M.data.arr_congr (Eventually.of_forall fun i => Linear.mul (y i) a b)
  one x := by
    obtain ⟨y, hy, rfl⟩ := M.data.ob_lift x
    change sc M 1 _ = _
    rw [scMk M 1 hy, ← M.data.arr_id hy]
    exact M.data.arr_congr (Eventually.of_forall fun i => Linear.one (K := KB) (y i))

end Transfer

theorem tensor_linear_transfer {ι : Type 1} (U : Ultrafilter ι) (N : Sheet)
    [N.Tensor] [N.Length] [N.Linear KB]
    (finite : ∀ x : ℝ, Set.Finite {A : N.Ob | A.rk ≤ x})
    (M : UP.Model U (fun _ => N))
    (surj : ∀ f : M.D.Arr, ∃ g : ι → N.Arr, UP.FitsArr U (C := fun _ => N) g ∧ M.data.arr g = f)
    (gap : ∀ A : N.Cut, A = ⊥ ∨ 1/2 ≤ len A) :
    Nonempty M.D.Tensor ∧ Nonempty (M.D.Linear KB) := by
  let E : Transfer.Context M := ⟨finite, surj, gap⟩
  exact ⟨⟨Transfer.tensor E⟩, ⟨Transfer.linear E⟩⟩

end Conjectures.Bsd.GridCounter
end

/- The ambient Sheet and its elementary calculus are provided by the BSD desk
   (ClosureExportRadcomC03ext and ClosureExportRadcomC06Ext10). The argument
   below recovers an arrow from the kernel of its two-coordinate equation. -/
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
namespace Conjectures.Bsd.GridCounter
noncomputable section
variable {C : Sheet} {X Y : C.Ob} {f : C.Arr}

private def eqn (X Y : C.Ob) (f : C.Arr) : C.Arr :=
  X.snd Y + f.comp (X.fst Y)

private theorem equation_apply (hf : f.On X Y) (z : C.El) :
    eqn X Y f z = X.snd Y z + f (X.fst Y z) :=
  Arr.add_apply (f := X.snd Y) (g := f.comp (X.fst Y)) ⟨rfl, hf.tgt.symm⟩ z

private def IsRelation (X Y : C.Ob) (K : C.Cut) : Prop :=
  K ≤ (X.fst Y).src.full ∧ (X.fst Y).map K = X.full ∧
    K ⊓ (X.fst Y).ker = ⊥

private theorem eqn_isRelation (hf : f.On X Y) : IsRelation X Y (eqn X Y f).ker := by
  have hz (x : C.El) (hx : x ∈ X.full) :
      X.zip Y x (-(f x)) ∈ (eqn X Y f).ker := by
    apply Arr.mem_ker.mpr
    refine ⟨Ob.zip_mem (X := X) (Y := Y) x (-(f x)), ?_⟩
    rw [equation_apply hf, Ob.fst_zip, Ob.snd_zip, Ob.id_apply hx,
        Ob.id_apply (show -(f x) ∈ Y.full from Y.full.sg.neg_mem (hf.apply_mem x)),
        neg_add_cancel]
  refine ⟨fun _ h => (Arr.mem_ker.mp h).1, le_antisymm ?_ ?_, eq_bot_iff.mpr ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Arr.mem_map.mp hx
    exact (X.fst Y).apply_mem z
  · intro x hx
    exact Arr.mem_map.mpr ⟨_, hz x hx, (Ob.fst_zip (X := X) (Y := Y) x (-(f x))).trans (Ob.id_apply hx)⟩
  · intro z h
    obtain ⟨a,b⟩ := Cut.mem_inf.mp h
    obtain ⟨hm, hzero⟩ := Arr.mem_ker.mp a
    have hfst := (Arr.mem_ker.mp b).2
    rw [equation_apply hf, hfst, map_zero, add_zero] at hzero
    apply Cut.mem_bot.mpr
    have t := C.pair_fst_snd X Y z
    change C.inl X Y (X.fst Y z) + C.inr X Y (X.snd Y z) = _ at t
    rw [hfst,hzero,map_zero,map_zero,zero_add,C.pr_self (C.plus X Y) hm] at t
    exact t.symm

private theorem rel_to_arrow {K : C.Cut} (h : IsRelation X Y K) :
    ∃ g : C.Arr, g.On X Y ∧ K ≤ (eqn X Y g).ker := by
  have ex (x : C.El) : ∃ z ∈ K, X.fst Y z = X.id x :=
    Arr.mem_map.mp (h.2.1.symm ▸ X.id_mem x : X.id x ∈ (X.fst Y).map K)
  choose t ht he using ex
  have uniq (x z : C.El) (hz : z ∈ K) (e : X.fst Y z = X.id x) : t x = z := by
    apply sub_eq_zero.mp
    apply Cut.mem_bot.mp
    rw [← h.2.2]
    apply Cut.mem_inf.mpr
    have hm : t x - z ∈ K := K.sg.sub_mem (ht x) hz
    exact ⟨hm, Arr.mem_ker.mpr ⟨h.1 hm, by rw [map_sub, he, e, sub_self]⟩⟩
  let lift : C.El →+ C.El := {
    toFun := t
    map_zero' := uniq 0 0 (Cut.zero_mem K) (by rw [map_zero, map_zero])
    map_add' := fun x y => uniq _ _ (K.sg.add_mem (ht x) (ht y))
      (by rw [map_add, he, he, map_add])
  }
  let a := (X.snd Y).run.comp lift
  have good : a ∈ C.arrows X Y := by
    apply C.graph_rule
    · intro x
      change X.snd Y (t (X.id x)) = X.snd Y (t x)
      rw [uniq _ _ (ht x) ((he x).trans (Ob.id_apply (X.id_mem x)).symm)]
    · intro x
      exact (X.snd Y).apply_mem _
    · have hgraph : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp a) = K.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip Y x (X.snd Y (t x)) = z) ↔ z ∈ K
        constructor
        · rintro ⟨x,hx,rfl⟩
          have hpair : X.zip Y (X.fst Y (t x)) (X.snd Y (t x)) = t x :=
            (C.pair_fst_snd X Y _).trans (C.pr_self _ (h.1 (ht x)))
          rw [he, Ob.id_apply hx] at hpair
          rw [hpair]
          exact ht x
        · intro hz
          have hx : X.fst Y z ∈ X.full := (X.fst Y).apply_mem z
          refine ⟨_,hx,?_⟩
          rw [uniq _ _ hz (Ob.id_apply hx).symm]
          exact (C.pair_fst_snd X Y _).trans (C.pr_self _ (h.1 hz))
      rw [hgraph]
      exact K.adm
  let g : C.Arr := ⟨X,Y,a,good⟩
  have hg : (-g).On X Y := ⟨rfl,rfl⟩
  refine ⟨-g,hg,?_⟩
  intro z hz
  refine Arr.mem_ker.mpr ⟨h.1 hz, ?_⟩
  rw [equation_apply hg]
  change X.snd Y z + -(X.snd Y (t (X.fst Y z))) = 0
  have hx : X.fst Y z ∈ X.full := (X.fst Y).apply_mem z
  rw [uniq _ _ hz (Ob.id_apply hx).symm, add_neg_cancel]

private theorem rel_unique (hf : f.On X Y) {g : C.Arr} (hg : g.On X Y)
    (h : (eqn X Y f).ker ≤ (eqn X Y g).ker) : g = f := by
  apply hg.ext hf
  intro x hx
  have hm : x ∈ (X.fst Y).map (eqn X Y f).ker := by
    rw [(eqn_isRelation hf).2.1]
    exact hx
  obtain ⟨z,hz,rfl⟩ := Arr.mem_map.mp hm
  have a := (Arr.mem_ker.mp hz).2
  have b := (Arr.mem_ker.mp (h hz)).2
  rw [equation_apply hf] at a
  rw [equation_apply hg] at b
  exact add_left_cancel (b.trans a.symm)

section
variable {ι : Type 1} {U : Ultrafilter ι} {N : Sheet} [N.Length]
    (M : UP.Model U (fun _ => N))

private abbrev FC (U : Ultrafilter ι) {N : Sheet} [N.Length] (A : ι → N.Cut) :=
  UP.FitsCut U (C := fun _ => N) A
private abbrev FA (U : Ultrafilter ι) {N : Sheet} [N.Length] (a : ι → N.Arr) :=
  UP.FitsArr U (C := fun _ => N) a

private theorem fixedObj (x : N.Ob) : UP.Fits U (C := fun _ => N) (fun _ => x) :=
  ⟨x.rk, Eventually.of_forall fun _ => le_rfl⟩

private theorem fixedArr (g : N.Arr) : FA U (fun _ => g) :=
  ⟨fixedObj g.src, fixedObj g.tgt⟩

private theorem fitZero : FC U (fun _ => (⊥ : N.Cut)) :=
  .mono (.full (fixedObj (0 : N.Ob))) (Eventually.of_forall fun _ => bot_le)

private theorem fitKer {a : ι → N.Arr} (ha : FA U a) : FC U (fun i => (a i).ker) :=
  .mono (.full ha.src) (Eventually.of_forall fun i => (a i).ker_le_full)

private theorem liftKer {a : ι → N.Arr} (ha : FA U a) :
    M.data.cut (fun i => (a i).ker) = (M.data.arr a).ker := by
  have hh := M.data.cut_comap ha (fitZero (N := N))
  rw [M.data.cut_bot] at hh
  exact hh

private theorem liftLe {A B : ι → N.Cut} (ha : FC U A) (hb : FC U B)
    (h : ∀ᶠ i in (U : Filter ι), A i ≤ B i) :
    M.data.cut A ≤ M.data.cut B := by
  apply inf_eq_left.mp
  rw [← M.data.cut_inf ha hb]
  exact M.data.cut_congr (h.mono fun _ e => inf_eq_left.mpr e)

private theorem reflectLe (gap : ∀ A B : N.Cut, A < B → len A + 1/2 ≤ len B)
    {A B : ι → N.Cut} (ha : FC U A) (hb : FC U B)
    (h : M.data.cut A ≤ M.data.cut B) :
    ∀ᶠ i in (U : Filter ι), A i ≤ B i := by
  have hi : FC U (fun i => A i ⊓ B i) :=
    .mono ha (Eventually.of_forall fun _ => inf_le_left)
  have t := M.data.cut_len hi
  rw [M.data.cut_inf ha hb, inf_eq_left.mpr h] at t
  have d := (M.data.cut_len ha).sub t
  rw [sub_self] at d
  filter_upwards [d.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i e
  change len (A i) - len (A i ⊓ B i) < 1 / 2 at e
  by_contra hh
  have hl := gap _ _ (lt_of_le_of_ne (inf_le_left (a := A i) (b := B i))
    (fun he => hh (inf_eq_left.mp he)))
  linarith

private theorem reflectEq (gap : ∀ A B : N.Cut, A < B → len A + 1/2 ≤ len B)
    {A B : ι → N.Cut} (ha : FC U A) (hb : FC U B)
    (h : M.data.cut A = M.data.cut B) :
    ∀ᶠ i in (U : Filter ι), A i = B i := by
  filter_upwards [reflectLe M gap ha hb h.le, reflectLe M gap hb ha h.ge] with i l r
  exact le_antisymm l r

private theorem constLift (finite : ∀ x : ℝ, Set.Finite {A : N.Ob | A.rk ≤ x}) (X : M.D.Ob) :
    ∃ x : N.Ob, M.data.ob (fun _ => x) = X := by
  obtain ⟨Y, ⟨b,hb⟩,rfl⟩ := M.data.ob_lift X
  obtain ⟨x,_,hx⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
    (P := fun x i => x = Y i) (finite b)).mp (hb.mono fun i h => ⟨Y i, h, rfl⟩)
  exact ⟨x, M.data.ob_congr hx⟩

private theorem reflectRelation (gap : ∀ A B : N.Cut, A < B → len A + 1/2 ≤ len B)
    {K : ι → N.Cut} (hk : FC U K) (x y : N.Ob)
    (h : IsRelation (M.data.ob (fun _ => x)) (M.data.ob (fun _ => y)) (M.data.cut K)) :
    ∀ᶠ i in (U : Filter ι), IsRelation x y (K i) := by
  have hf := M.data.arr_fst (fixedObj x) (fixedObj y)
  have ha : FA U (fun _ => x.fst y) := fixedArr _
  have hs : M.data.cut (fun _ => (x.fst y).src.full) =
      (M.data.arr (fun _ => x.fst y)).src.full :=
    (M.data.cut_full ha.src).trans (congrArg Ob.full (M.data.src_arr _).symm)
  rw [hf] at hs
  have hm : FC U (fun i => (x.fst y).map (K i)) :=
    .mono (.full (fixedObj x)) (Eventually.of_forall fun i => by
      intro z hz
      obtain ⟨w,_,rfl⟩ := Arr.mem_map.mp hz
      exact (x.fst y).apply_mem w)
  have hi : FC U (fun i => K i ⊓ (x.fst y).ker) :=
    .mono hk (Eventually.of_forall fun _ => inf_le_left)
  have hm' := M.data.cut_map ha hk
  rw [hf, h.2.1] at hm'
  have hi' := M.data.cut_inf hk (fitKer ha)
  rw [liftKer M ha, hf, h.2.2] at hi'
  filter_upwards [reflectLe M gap hk (.full ha.src) (h.1.trans_eq hs.symm),
    reflectEq M gap hm (.full (fixedObj x)) (hm'.trans (M.data.cut_full (fixedObj x)).symm),
    reflectEq M gap hi fitZero (hi'.trans M.data.cut_bot.symm)] with i l a b
  exact ⟨l,a,b⟩

private theorem liftAux (gap : ∀ A B : N.Cut, A < B → len A + 1/2 ≤ len B)
    (x y : N.Ob) (f : M.D.Arr)
    (hf : f.On (M.data.ob (fun _ => x)) (M.data.ob (fun _ => y))) :
    ∃ g : ι → N.Arr, FA U g ∧ M.data.arr g = f := by
  obtain ⟨K,hK,hk⟩ := M.data.cut_lift
    (eqn (M.data.ob (fun _ => x)) (M.data.ob (fun _ => y)) f).ker
  have good := reflectRelation M gap hK x y (hk.symm ▸ eqn_isRelation hf)
  have ex (i : ι) : ∃ g : N.Arr, g.On x y ∧
      (IsRelation x y (K i) → K i ≤ (eqn x y g).ker) := by
    by_cases h : IsRelation x y (K i)
    · obtain ⟨g,hg,ht⟩ := rel_to_arrow h
      exact ⟨g,hg,fun _ => ht⟩
    · exact ⟨x.zero y,⟨rfl,rfl⟩,fun h' => (h h').elim⟩
  choose g hg he using ex
  have hsrc (i) := (hg i).src
  have htgt (i) := (hg i).tgt
  have hgs : UP.Fits U (C := fun _ => N) (fun i => (g i).src) :=
    ⟨x.rk, Eventually.of_forall fun i => le_of_eq (congrArg Ob.rk (hsrc i))⟩
  have hgt : UP.Fits U (C := fun _ => N) (fun i => (g i).tgt) :=
    ⟨y.rk, Eventually.of_forall fun i => le_of_eq (congrArg Ob.rk (htgt i))⟩
  have ha : FA U g := ⟨hgs,hgt⟩
  have hr : FA U (fun i => (g i).comp (x.fst y)) := ⟨fixedObj _,hgt⟩
  have hl : FA U (fun i => eqn x y (g i)) := ⟨fixedObj _,fixedObj _⟩
  have hu : (M.data.arr g).On (M.data.ob (fun _ => x)) (M.data.ob (fun _ => y)) :=
    ⟨(M.data.src_arr g).trans (M.data.ob_congr (Eventually.of_forall hsrc)),
     (M.data.tgt_arr g).trans (M.data.ob_congr (Eventually.of_forall htgt))⟩
  refine ⟨g,ha,rel_unique hf hu ?_⟩
  have hle := liftLe M hK (fitKer hl) (good.mono fun i h => he i h)
  rw [hk, liftKer M hl] at hle
  have hsum := M.data.arr_add (fixedArr (x.snd y)) hr
  rw [M.data.arr_comp ha (fixedArr (x.fst y)),
      M.data.arr_fst (fixedObj x) (fixedObj y), M.data.arr_snd (fixedObj x) (fixedObj y)] at hsum
  unfold eqn at hle
  rw [hsum] at hle
  exact hle

theorem lift_all_arrows (finite : ∀ x : ℝ, Set.Finite {A : N.Ob | A.rk ≤ x})
    (gap : ∀ A B : N.Cut, A < B → len A + 1/2 ≤ len B) (f : M.D.Arr) :
    ∃ g : ι → N.Arr, UP.FitsArr U (C := fun _ => N) g ∧ M.data.arr g = f := by
  obtain ⟨x,hx⟩ := constLift M finite f.src
  obtain ⟨y,hy⟩ := constLift M finite f.tgt
  exact liftAux M gap x y f ⟨hx.symm,hy.symm⟩

end

end
end Conjectures.Bsd.GridCounter

namespace Conjectures.Bsd.GridCounter

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.P10P12Sig Filter
open scoped Topology

private theorem noQuarter {ι : Type 1} {U : Ultrafilter ι} {N : Sheet} [N.Length]
    (gap : ∀ A : N.Cut, A = ⊥ ∨ 1/2 ≤ len A)
    (M : UP.Model U (fun _ => N)) (W : M.D.Ob) : W.rk ≠ 1/4 := by
  intro h
  obtain ⟨A,ha,he⟩ := M.data.cut_lift W.full
  have ht := M.data.cut_len ha
  change len W.full = 1/4 at h
  rw [he, h] at ht
  obtain ⟨i, hi⟩ := (ht.eventually (Ioo_mem_nhds
    (show (0:ℝ) < 1/4 by norm_num) (show (1:ℝ)/4 < 1/2 by norm_num))).exists
  change len (A i) ∈ Set.Ioo (0 : ℝ) (1/2) at hi
  rcases gap (A i) with e | e
  · have a := hi.1
    rw [e,Cut.len_bot] at a
    exact lt_irrefl _ a
  · exact (not_lt_of_ge e) hi.2

theorem discreteObstruction (up : UPTheory) (H : @GridRichService up) : False := by
  let U : Ultrafilter (ULift.{1} ℕ) :=
    Ultrafilter.of (Filter.map ULift.up (atTop : Filter ℕ))
  have hu : FreeUl U := by
    refine ⟨ULift.down, ?_⟩
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    rw [Filter.tendsto_map'_iff]
    exact tendsto_id
  obtain ⟨N,l,t,k,r,hN,gap,finite,sep⟩ := exists_grid_base
  let _ : N.Length := l
  let _ : N.Tensor := t
  let _ : N.Linear KB := k
  obtain ⟨M⟩ := up.exists_model U (fun _ => N)
  obtain ⟨⟨t'⟩,⟨k'⟩⟩ := tensor_linear_transfer U N finite M (lift_all_arrows M finite sep) gap
  let _ : M.D.Tensor := t'
  let _ : M.D.Linear KB := k'
  obtain ⟨W, _, hw, _⟩ := H.rich U N hN M ℤ Unit (1/4) (by norm_num)
  exact noQuarter gap M W hw

end Conjectures.Bsd.GridCounter


theorem Conjectures.Cuts.Refute9d745c0d445916c0d61dbb73 : ¬ (∀ [Conjectures.Bsd.SeedC03.Sheet.UPTheory], Conjectures.Bsd.P10P12Sig.GridRichService) := by
  intro H
  have up := Conjectures.Cuts.Refutefc65dbc3f58eb0efb64122fe.upTheory
  exact Conjectures.Bsd.GridCounter.discreteObstruction up (@H up)
