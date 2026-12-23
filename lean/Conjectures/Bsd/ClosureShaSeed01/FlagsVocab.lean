import Mathlib.Logic.Function.DependsOn
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Empty
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/- Ported signature-only from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Upstream unheld modules: Flags/Gate.lean, Flags/Bits.lean, Flags/Reg.lean.
   Modified: signature definitions and group/register constructors only; deep lemmas omitted for crowdsourcing. -/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

abbrev TapeBits := ℕ → Bool

/-- Agreement on a set of bit addresses. -/
def Agree (I : Set ℕ) (x y : TapeBits) : Prop := ∀ i ∈ I, x i = y i

/-- A map supported on I and acting as the identity outside I. -/
structure Based (f : TapeBits → TapeBits) (I : Set ℕ) : Prop where
  out (w : TapeBits) {i : ℕ} : i ∉ I → f w i = w i
  agree ⦃x y : TapeBits⦄ : Agree I x y → Agree I (f x) (f y)

private lemma based_mono {I J : Set ℕ} {f : TapeBits → TapeBits}
    (h : Based f I) (hij : I ⊆ J) : Based f J where
  out w _ hi := h.out w (fun hi' => hi (hij hi'))
  agree _ _ e i hi := by
    by_cases hm : i ∈ I
    · exact h.agree (fun _ hj => e _ (hij hj)) _ hm
    · rw [h.out _ hm, h.out _ hm]; exact e i hi

private lemma based_id (I : Set ℕ) : Based id I where
  out _ _ _ := rfl
  agree _ _ h := h

private lemma based_comp {I : Set ℕ} {f g : TapeBits → TapeBits}
    (h : Based f I) (k : Based g I) : Based (f ∘ g) I where
  out w _ hi := (h.out _ hi).trans (k.out w hi)
  agree _ _ e := h.agree (k.agree e)

private lemma based_symm {I : Set ℕ} {f : Equiv.Perm TapeBits}
    (h : Based f I) : Based f.symm I where
  out w i hi := by simpa using (h.out (f.symm w) hi).symm
  agree x y e := by
    classical
    let z : TapeBits := fun i => if i ∈ I then f.symm x i else y i
    have zx : Agree I z (f.symm x) := fun _ hi => ite_eq_left hi
    have fy : f z = y := by
      funext i
      by_cases hi : i ∈ I
      · rw [h.agree zx i hi, f.apply_symm_apply, e i hi]
      · rw [h.out z hi]
        exact ite_eq_right hi
    rw [← fy, f.symm_apply_apply]
    exact fun _ hi => (zx _ hi).symm

/-- Permutation of TapeBits supported on some finite set of addresses. -/
structure Gate where
  perm : Equiv.Perm TapeBits
  finite : ∃ I : Finset ℕ, Based perm I

private lemma gate_ext {g h : Gate} (e : ∀ w, g.perm w = h.perm w) : g = h := by
  cases g; cases h; congr; exact Equiv.ext e

namespace Gate

instance : CoeFun Gate (fun _ => TapeBits → TapeBits) := ⟨fun g => g.perm⟩

abbrev On (g : Gate) (I : Set ℕ) : Prop := Based g I

instance : One Gate := ⟨⟨1, ∅, based_id _⟩⟩

instance : Mul Gate where
  mul g h := ⟨g.perm * h.perm, by
    obtain ⟨A, ha⟩ := g.finite
    obtain ⟨B, hb⟩ := h.finite
    refine ⟨A ∪ B, ?_⟩
    rw [Finset.coe_union]
    change Based (⇑g.perm ∘ ⇑h.perm) _
    exact based_comp (based_mono ha Set.subset_union_left)
      (based_mono hb Set.subset_union_right)⟩

instance : Inv Gate where
  inv g := ⟨g.perm⁻¹, by obtain ⟨I, h⟩ := g.finite; exact ⟨I, based_symm h⟩⟩

instance : Group Gate where
  one_mul _ := gate_ext fun _ => rfl
  mul_one _ := gate_ext fun _ => rfl
  mul_assoc _ _ _ := gate_ext fun _ => rfl
  inv_mul_cancel g := gate_ext fun w => g.perm.symm_apply_apply w

end Gate

/-- Register with alphabet α supported on a finite set of bit addresses. -/
structure Reg (α : Type*) where
  bits : Finset ℕ
  code : (bits → Bool) ≃ α

def Reg.apply {α : Type*} (r : Reg α) (w : TapeBits) : α := r.code (fun i => w i)

instance {α : Type*} : CoeFun (Reg α) (fun _ => TapeBits → α) :=
  ⟨Reg.apply⟩

/-- Truncation to specified bits, extended by false. -/
def truncBits {I : Finset ℕ} (x : I → Bool) : TapeBits :=
  fun i => if h : i ∈ I then x ⟨i, h⟩ else false

/-- Fraction satisfying P on a type. -/
def frac {α : Type*} (P : α → Prop) : ℝ := (Nat.card {a // P a} : ℝ) / Nat.card α

open Filter in
/-- Ultrafilter probability on TapeBits. -/
def prob (P : TapeBits → Prop) : ℝ :=
  limUnder ((Ultrafilter.of atTop).toFilter) fun I : Finset ℕ =>
    frac (fun x : I → Bool => P (truncBits x))

/-- Predicate or observable depending on finitely many bits. -/
def Local {α : Type*} (f : TapeBits → α) : Prop := ∃ I : Finset ℕ, DependsOn f I

/-- Uniform output on a finite alphabet α. -/
structure Balanced {α : Type*} (r : TapeBits → α) : Prop where
  isLocal : Local r
  finite : Finite α
  prob_eq (a : α) : prob (fun w => r w = a) = (Nat.card α : ℝ)⁻¹

namespace Reg

variable {α β : Type*} (r : Reg α)

/-- Write a value into register r. -/
def put (w : TapeBits) (a : α) : TapeBits :=
  fun i => if h : i ∈ r.bits then r.code.symm a ⟨i, h⟩ else w i

private lemma put_apply_aux (w : TapeBits) (a : α) : r (r.put w a) = a := by
  apply r.code.eq_symm_apply.mp
  funext i
  exact dite_eq_left i.property

private lemma put_out_aux (w : TapeBits) (a : α) {i : ℕ} (hi : i ∉ r.bits) :
    r.put w a i = w i :=
  dite_eq_right hi

private lemma eq_iff_aux {x y : TapeBits} : r x = r y ↔ Agree r.bits x y :=
  ⟨fun e i hi => congrFun (r.code.injective e) ⟨i, hi⟩,
   fun h => congrArg r.code (funext fun i => h i i.prop)⟩

private lemma eq_of_eq_and_out_aux {x y : TapeBits} (e : r x = r y)
    (out : ∀ i ∉ r.bits, x i = y i) : x = y := by
  funext i
  by_cases hi : i ∈ r.bits
  · exact (eq_iff_aux r).mp e i hi
  · exact out i hi

private lemma put_self_aux (w : TapeBits) : r.put w (r w) = w :=
  eq_of_eq_and_out_aux r (put_apply_aux r w (r w)) (fun _ h => put_out_aux r w (r w) h)

private lemma put_put_aux (w : TapeBits) (a b : α) :
    r.put (r.put w a) b = r.put w b := by
  apply eq_of_eq_and_out_aux r
  · rw [put_apply_aux, put_apply_aux]
  · intro i hi
    rw [put_out_aux r _ _ hi, put_out_aux r _ _ hi, put_out_aux r _ _ hi]

private lemma based_aux (f : α → α) : Based (fun w => r.put w (f (r w))) r.bits where
  out w _ hi := put_out_aux r w _ hi
  agree x y h := (eq_iff_aux r).mp (by
    rw [put_apply_aux, put_apply_aux, (eq_iff_aux r).mpr h])

/-- Apply a permutation of α in situ on register r. -/
def gate : Equiv.Perm α →* Gate where
  toFun g :=
    { perm :=
        { toFun := fun w => r.put w (g (r w))
          invFun := fun w => r.put w (g.symm (r w))
          left_inv := fun w => by
            dsimp only
            rw [put_apply_aux, g.symm_apply_apply, put_put_aux, put_self_aux]
          right_inv := fun w => by
            dsimp only
            rw [put_apply_aux, g.apply_symm_apply, put_put_aux, put_self_aux] }
      finite := ⟨_, based_aux r g⟩ }
  map_one' := gate_ext fun w => put_self_aux r w
  map_mul' g h := gate_ext fun w => by
    change r.put w (g (h (r w))) =
      r.put (r.put w (h (r w))) (g (r (r.put w (h (r w)))))
    rw [put_put_aux, put_apply_aux]

/-- Direct readout register on a finite set of bit addresses. -/
def raw (I : Finset ℕ) : Reg (I → Bool) := ⟨I, Equiv.refl _⟩

/-- Relabel the alphabet of a register. -/
def relabel (e : α ≃ β) : Reg β := ⟨r.bits, r.code.trans e⟩

/-- Single-bit register at address i. -/
def bit (i : ℕ) : Reg Bool := (raw {i}).relabel (Equiv.funUnique _ _)

/-- Rename bit addresses of a register along an embedding. -/
def rename (e : ℕ ↪ ℕ) : Reg α :=
  let f : r.bits ≃ (r.bits.map e : Finset ℕ) :=
    (Equiv.Set.image _ _ e.injective).trans (Set.equivOfEq (Finset.coe_map ..).symm)
  ⟨_, (Equiv.arrowCongr f.symm (Equiv.refl Bool)).trans r.code⟩

/-- Product of two registers on disjoint bit sets. -/
def prod (s : Reg β) (h : Disjoint r.bits s.bits) : Reg (α × β) :=
  let f : (r.bits ∪ s.bits : Finset ℕ) ≃ (r.bits ⊕ s.bits) :=
    (Set.equivOfEq (Finset.coe_union ..)).trans (Equiv.Set.union (Finset.disjoint_coe.mpr h))
  ⟨_, (Equiv.arrowCongr f (Equiv.refl Bool)).trans <|
      (Equiv.sumArrowEquivProdArrow ..).trans <|
      Equiv.prodCongr r.code s.code⟩

end Reg

end OAI.NumberTheory.ShaFiniteness
