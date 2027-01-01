import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Twist
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.GroupTheory.OrderOfElement

namespace LanglandsBCKit.LocalInterfaces

/-! Geometric Frobenius has degree one. The Weil action is on the whole
group, with open kernel, and no cyclicity restriction on inertia. -/

noncomputable section
namespace LanglandsBCLocal.Weil

universe u v
variable {W : Type u} [Group W] [TopologicalSpace W]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

structure Conditions (d : W →* Multiplicative ℤ) (φ : W) (q : ℕ)
    (ρ : Representation ℂ W V) (N : Module.End ℂ V) : Prop where
  size : 1 < q
  degree : (d φ).toAdd = 1
  kernel : ∃ U : OpenSubgroup W, ∀ w ∈ U, ρ w = 1
  semisimple : Module.End.IsSemisimple (ρ φ)
  nilpotent : IsNilpotent N
  geometric : ∀ w v, ρ w (N v) = (q : ℂ) ^ (-(d w).toAdd) • N (ρ w v)

abbrev Parameter (d : W →* Multiplicative ℤ) (φ : W) (q : ℕ)
    (V : Type v) [AddCommGroup V] [Module ℂ V] :=
  {p : Representation ℂ W V × Module.End ℂ V // Conditions d φ q p.1 p.2}

variable {d : W →* Multiplicative ℤ} {φ : W} {q : ℕ}

namespace Parameter

variable (D E : Parameter d φ q V)

abbrev rep := D.val.1
abbrev monodromy := D.val.2

theorem smooth : Smooth D.rep := by
  obtain ⟨U, h⟩ := D.property.kernel
  exact fun v => ⟨U, fun g hg => by rw [rep, h g hg]; rfl⟩

theorem atFrobenius (v : V) :
    D.rep φ (D.monodromy v) = (q : ℂ)⁻¹ • D.monodromy (D.rep φ v) := by
  simpa only [D.property.degree, zpow_neg, zpow_one] using D.property.geometric φ v

theorem atInertia (i : d.ker) (v : V) :
    D.rep i (D.monodromy v) = D.monodromy (D.rep i v) := by
  have h : (d i).toAdd = 0 := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp i.property)
  simpa only [h, neg_zero, zpow_zero, one_smul] using D.property.geometric i v

abbrev inertiaHom := D.rep.asGroupHom.comp d.ker.subtype

theorem finiteInertia [IsTopologicalGroup W] (hc : IsCompact (d.ker : Set W)) :
    Finite D.inertiaHom.range := by
  let _ : CompactSpace d.ker := isCompact_iff_compactSpace.mp hc
  obtain ⟨U, hu⟩ := D.property.kernel
  have le : U.toSubgroup.comap d.ker.subtype ≤ D.inertiaHom.ker := by
    intro i hi
    exact MonoidHom.mem_ker.mpr (Units.ext (hu i.val hi))
  have ho := Subgroup.isOpen_mono le (U.isOpen.preimage continuous_subtype_val)
  let _ := Subgroup.quotient_finite_of_isOpen _ ho
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange D.inertiaHom).toEquiv

def Same : Prop :=
  ∃ e : D.rep.Equiv E.rep, ∀ v, e (D.monodromy v) = E.monodromy (e v)

theorem sameRefl : D.Same D := ⟨.refl _, fun _ => rfl⟩

theorem sameSymm (h : D.Same E) : E.Same D := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun v => EquivLike.injective e ?_⟩
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

theorem sameTrans {P : Parameter d φ q V} (h : D.Same E) (h' : E.Same P) : D.Same P := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, fun v => by rw [e.trans_apply, he, hf, e.trans_apply]⟩

def twist (χ : characters W) : Parameter d φ q V :=
  ⟨(twistRep χ D.rep, D.monodromy), D.property.size, D.property.degree, by
    obtain ⟨U, hu⟩ := D.property.kernel
    obtain ⟨J, hj⟩ := χ.property
    refine ⟨U ⊓ J, fun g hg => ?_⟩
    change (χ.val g : ℂ) • D.rep g = 1
    rw [hj g hg.2, Units.val_one, one_smul]
    exact hu g hg.1,
    Module.End.IsSemisimple_smul _ D.property.semisimple, D.property.nilpotent, by
      intro w v
      change twistRep χ D.rep w (D.monodromy v) = _ • D.monodromy (twistRep χ D.rep w v)
      rw [twistApply, twistApply, map_smul, rep, monodromy, D.property.geometric]
      exact smul_comm _ _ _⟩

theorem sameTwist (h : D.Same E) (χ : characters W) : (D.twist χ).Same (E.twist χ) := by
  obtain ⟨e, he⟩ := h
  exact ⟨twistEquiv χ e, he⟩

theorem twistOne : D.twist 1 = D :=
  Subtype.ext (Prod.ext (LanglandsBCLocal.twistOne D.rep) rfl)

theorem twistMul (χ ψ : characters W) : D.twist (χ * ψ) = (D.twist ψ).twist χ :=
  Subtype.ext (Prod.ext (LanglandsBCLocal.twistMul χ ψ D.rep) rfl)

theorem inertiaOrder (h : D.Same E) (i : d.ker) :
    orderOf (D.rep i) = orderOf (E.rep i) := by
  obtain ⟨e, _⟩ := h
  apply orderOf_eq_orderOf_iff.mpr
  intro n
  rw [← map_pow, ← map_pow]
  have he (v : V) : e (D.rep (i.val ^ n) v) = E.rep (i.val ^ n) (e v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' _) v
  constructor
  · intro eq
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := EquivLike.surjective e v
    rw [← he, eq]
    rfl
  · intro eq
    apply LinearMap.ext
    intro v
    apply EquivLike.injective e
    rw [he, eq]
    rfl

end Parameter

def simultaneous (d : W →* Multiplicative ℤ) (φ : W) (q : ℕ)
    (V : Type v) [AddCommGroup V] [Module ℂ V] : Setoid (Parameter d φ q V) where
  r := Parameter.Same
  iseqv := ⟨Parameter.sameRefl, fun h => Parameter.sameSymm _ _ h,
    fun h k => Parameter.sameTrans _ _ h k⟩

abbrev Classes (d : W →* Multiplicative ℤ) (φ : W) (q : ℕ)
    (V : Type v) [AddCommGroup V] [Module ℂ V] := Quotient (simultaneous d φ q V)

def twist (χ : characters W) : Classes d φ q V → Classes d φ q V :=
  Quotient.lift (fun D : Parameter d φ q V => Quotient.mk _ (D.twist χ))
    (fun D E h => Quotient.sound (D.sameTwist E h χ))

theorem twistOne (X : Classes d φ q V) : twist 1 X = X := by
  induction X using Quotient.inductionOn with
  | _ D => exact congrArg (Quotient.mk _) D.twistOne

theorem twistMul (χ ψ : characters W) (X : Classes d φ q V) :
    twist (χ*ψ) X = twist χ (twist ψ X) := by
  induction X using Quotient.inductionOn with
  | _ D => exact congrArg (Quotient.mk _) (D.twistMul χ ψ)

def twistAction (d : W →* Multiplicative ℤ) (φ : W) (q : ℕ)
    (V : Type v) [AddCommGroup V] [Module ℂ V] :
    characters W →* Equiv.Perm (Classes d φ q V) where
  toFun χ :=
    { toFun := twist χ
      invFun := twist χ⁻¹
      left_inv := fun X => by rw [← twistMul, inv_mul_cancel, twistOne]
      right_inv := fun X => by rw [← twistMul, mul_inv_cancel, twistOne] }
  map_one' := Equiv.ext twistOne
  map_mul' χ ψ := Equiv.ext (twistMul χ ψ)

def inertiaOrders : Classes d φ q V → d.ker → ℕ :=
  Quotient.lift (fun D : Parameter d φ q V => fun i : d.ker => orderOf (D.rep i))
    (fun D E h => funext (D.inertiaOrder E h))

def Tame (X : Classes d φ q V) : Prop := ∀ i : d.ker, Nat.Coprime q (inertiaOrders X i)

theorem wildDyadic {n : ℕ} (hn : 0 < n) (X : Classes d φ (2^n) V) :
    ¬ Tame X ↔ ∃ i : d.ker, Even (inertiaOrders X i) := by
  simp only [Tame, not_forall, Nat.coprime_pow_left_iff hn, Nat.coprime_two_left,
    Nat.not_odd_iff_even]

end LanglandsBCLocal.Weil
end

end LanglandsBCKit.LocalInterfaces
