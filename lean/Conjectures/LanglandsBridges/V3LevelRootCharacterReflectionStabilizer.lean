import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.LanglandsBridges.V2IntegralWeylWitness
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.FreeModule.PID

namespace RootCharProof

open RootPairing Finset

variable {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    {P : RootPairing ι ℝ M N}

private theorem inv_s (P : RootPairing ι ℝ M N) (i : ι) :
    (weylGroup.ofIdx P i)⁻¹ = weylGroup.ofIdx P i :=
  Subtype.ext (RootPairing.Equiv.reflection_inv P i)

private theorem sq_s (P : RootPairing ι ℝ M N) (i : ι) :
    weylGroup.ofIdx P i * weylGroup.ofIdx P i = 1 :=
  mul_eq_one_iff_inv_eq.mpr (inv_s P i)

private theorem move_s (g : P.weylGroup) (i : ι) :
    g * weylGroup.ofIdx P i = weylGroup.ofIdx P (P.weylGroupToPerm g i) * g := by
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  apply LinearEquiv.ext
  intro x
  exact g.val.weightEquiv_reflection i x

private inductive Word (b : P.Base) : ℕ → P.weylGroup → Prop where
  | one : Word b 0 1
  | step {m : ℕ} {w : P.weylGroup} (i : ι) (hi : i ∈ b.support) (hw : Word b m w) :
      Word b (m+1) (weylGroup.ofIdx P i * w)

variable {b : P.Base}

private theorem single_s {i : ι} (hi : i ∈ b.support) : Word b 1 (weylGroup.ofIdx P i) := by
  simpa only [mul_one] using (Word.step i hi Word.one)

private theorem append_word {m n : ℕ} {g h : P.weylGroup} (hg : Word b m g)
    (hh : Word b n h) : Word b (n+m) (g*h) := by
  induction hg with
  | one => simpa only [one_mul, Nat.add_zero] using hh
  | step i hi _ ih =>
    rw [mul_assoc, Nat.add_succ]
    exact Word.step i hi ih

private theorem reverse_word {m : ℕ} {g : P.weylGroup} (hg : Word b m g) :
    Word b m g⁻¹ := by
  induction hg with
  | one => rw [inv_one]; exact Word.one
  | step i hi _ ih =>
    rw [mul_inv_rev, inv_s, Nat.add_comm]
    exact append_word ih (single_s hi)

variable [Fintype ι] [P.IsReduced] [P.IsCrystallographic]

private theorem has_word (b : P.Base) (g : P.weylGroup) : ∃ m, Word b m g := by
  have simple (i : ι) : ∃ m, Word b m (weylGroup.ofIdx P i) := by
    refine b.induction_reflect i (p := fun j => ∃ m, Word b m (weylGroup.ofIdx P j)) ?_ ?_ ?_
    · intro j hj
      have e : weylGroup.ofIdx P (P.reflectionPerm j j) = weylGroup.ofIdx P j :=
        mul_right_cancel (move_s (weylGroup.ofIdx P j) j).symm
      rw [e]
      exact hj
    · exact fun _ hi => ⟨1, single_s hi⟩
    · rintro a j ⟨m, hm⟩ hj
      have h := append_word (Word.step j hj hm) (single_s hj)
      rw [move_s (weylGroup.ofIdx P j) a, mul_assoc, sq_s, mul_one] at h
      exact ⟨_, h⟩
  exact RootPairing.weylGroup.induction P
    (pred := fun w hw => ∃ m, Word b m ⟨w, hw⟩)
    simple ⟨0, Word.one⟩
    (by
      rintro x y hx hy ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨n+m, append_word hm hn⟩) g.property

-- A positive root which has crossed to the negative side allows a deletion.
private theorem exchange_word {m : ℕ} {g : P.weylGroup} (hw : Word b m g)
    {i : ι} (hi : b.IsPos i) (hn : ¬ b.IsPos (P.weylGroupToPerm g i)) :
    ∃ k < m, Word b k (g * weylGroup.ofIdx P i) := by
  induction hw with
  | one =>
    rw [map_one, Equiv.Perm.one_apply] at hn
    exact False.elim (hn hi)
  | @step m w j hj hw ih =>
    rw [map_mul, Equiv.Perm.mul_apply] at hn
    by_cases h : b.IsPos (P.weylGroupToPerm w i)
    · have e : P.weylGroupToPerm w i = j := by
        by_contra ne
        exact hn (h.reflectionPerm hj ne)
      rw [mul_assoc, move_s w i, e, ← mul_assoc, sq_s, one_mul]
      exact ⟨m, Nat.lt_succ_self m, hw⟩
    · obtain ⟨k, hk, hkw⟩ := ih h
      rw [mul_assoc]
      exact ⟨k+1, Nat.succ_lt_succ hk, Word.step j hj hkw⟩

private theorem dominant (b : P.Base) (y : P.rootSpan ℤ →+ ℤ) :
    ∃ d : P.Base, ∀ i, d.IsPos i → 0 ≤ y (P.rootSpanMem ℤ i) := by
  classical
  let pos := univ.filter b.IsPos
  let f (i : ι) := y (P.rootSpanMem ℤ i)
  let score (p : Equiv.Perm ι) := ∑ i ∈ pos, f (p i)
  let perms := univ.filter (fun p => p ∈ Set.range P.weylGroupToPerm)
  have hnon : perms.Nonempty :=
    ⟨P.weylGroupToPerm 1, mem_filter.mpr ⟨mem_univ _, 1, rfl⟩⟩
  obtain ⟨p, hp, hmax⟩ := exists_max_image perms score hnon
  obtain ⟨g, rfl⟩ := (mem_filter.mp hp).2
  have simple (j : ι) (hj : j ∈ b.support) : 0 ≤ f (P.weylGroupToPerm g j) := by
    have jp : b.IsPos j := RootPairing.Base.isPos_of_mem_support hj
    have jmem : j ∈ pos := mem_filter.mpr ⟨mem_univ _, jp⟩
    have keep (i : ι) (hi : i ∈ pos.erase j) : P.reflectionPerm j i ∈ pos.erase j := by
      obtain ⟨ne, h⟩ := mem_erase.mp hi
      have hpos : b.IsPos i := (mem_filter.mp h).2
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, hpos.reflectionPerm hj ne⟩⟩
      intro e
      have he : P.reflectionPerm j j = i := by
        exact (congrArg (P.reflectionPerm j) e).symm.trans (P.reflectionPerm_self j i)
      have hp' : b.IsPos (P.reflectionPerm j j) := he.symm ▸ hpos
      exact (RootPairing.Base.IsPos.neg_iff_not b j).mp hp' jp
    have hsum : (∑ i ∈ pos.erase j, f (P.weylGroupToPerm g (P.reflectionPerm j i))) =
        ∑ i ∈ pos.erase j, f (P.weylGroupToPerm g i) :=
      sum_bij' (fun i _ => P.reflectionPerm j i) (fun i _ => P.reflectionPerm j i)
        keep keep (fun i _ => P.reflectionPerm_self j i)
        (fun i _ => P.reflectionPerm_self j i) (fun _ _ => rfl)
    have hneg : f (P.weylGroupToPerm g (P.reflectionPerm j j)) = -f (P.weylGroupToPerm g j) := by
      have he : P.rootSpanMem ℤ (P.weylGroupToPerm g (P.reflectionPerm j j)) =
          - P.rootSpanMem ℤ (P.weylGroupToPerm g j) := by
        apply Subtype.ext
        change P.root (P.weylGroupToPerm g (P.reflectionPerm j j)) =
          - P.root (P.weylGroupToPerm g j)
        rw [← P.weylGroup_apply_root, ← P.weylGroup_apply_root, P.root_reflectionPerm,
          P.reflection_apply_self, smul_neg]
      exact (congrArg y he).trans (map_neg y _)
    have h := hmax (P.weylGroupToPerm (g * weylGroup.ofIdx P j))
      (mem_filter.mpr ⟨mem_univ _, _, rfl⟩)
    change (∑ i ∈ pos, f (P.weylGroupToPerm g (P.reflectionPerm j i))) ≤
        ∑ i ∈ pos, f (P.weylGroupToPerm g i) at h
    rw [← sum_erase_add _ _ jmem, ← sum_erase_add pos (fun i => f (P.weylGroupToPerm g i)) jmem,
      hsum, hneg] at h
    omega
  refine ⟨b.map g.val, ?_⟩
  intro i hi
  refine hi.induction_on_add (p := fun j => 0 ≤ y (P.rootSpanMem ℤ j)) ?_ ?_
  · intro j hj
    rw [RootPairing.Base.support_map_eq] at hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    exact simple l hl
  · intro a j c he ha hj
    have hh : P.rootSpanMem ℤ c = P.rootSpanMem ℤ a + P.rootSpanMem ℤ j :=
      Subtype.ext he
    rw [hh, map_add]
    rw [RootPairing.Base.support_map_eq] at hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    exact add_nonneg ha (simple l hl)

private theorem generates (b : P.Base) (Y : ι → ℤ) (H : Subgroup P.weylGroup)
    (hpos : ∀ i, b.IsPos i → 0 ≤ Y i)
    (hneg : ∀ i, Y (P.reflectionPerm i i) = -Y i)
    (hz : ∀ i, Y i = 0 → weylGroup.ofIdx P i ∈ H ∧
      ∀ j, Y (P.weylGroupToPerm (weylGroup.ofIdx P i) j) = Y j)
    (g : P.weylGroup) (hf : ∀ j, Y (P.weylGroupToPerm g j) = Y j) : g ∈ H := by
  obtain ⟨n, hw⟩ := has_word b g
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    cases hw with
    | one => exact H.one_mem
    | @step m w i hi hword =>
      by_cases h : Y i = 0
      · apply H.mul_mem (hz i h).1
        apply ih m (Nat.lt_succ_self m) w _ hword
        intro j
        have eq := hf j
        rw [map_mul, Equiv.Perm.mul_apply, (hz i h).2] at eq
        exact eq
      have hp : b.IsPos i := RootPairing.Base.isPos_of_mem_support hi
      have hn : ¬ b.IsPos (P.weylGroupToPerm w⁻¹ i) := by
        intro hpos'
        have hv := hpos i hp
        have hu := hpos _ hpos'
        have eq := hf (P.weylGroupToPerm w⁻¹ i)
        have he : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ i) = i := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Equiv.Perm.one_apply]
        rw [map_mul, Equiv.Perm.mul_apply, he] at eq
        change Y (P.reflectionPerm i i) = _ at eq
        rw [hneg] at eq
        omega
      obtain ⟨k, hk, hkw⟩ := exchange_word (reverse_word hword) hp hn
      have hw' := reverse_word hkw
      rw [mul_inv_rev, inv_s, inv_inv] at hw'
      exact ih k (Nat.lt_succ_of_lt hk) _ hf hw'

private theorem integral {L E : Type} [AddCommGroup L] [Module.Finite ℤ L] [Field E]
    (β : ι → L) (t : Multiplicative L →* Eˣ)
    (ht : ∀ a ∈ t.range, ∀ n : ℕ, 0 < n → a ^ n = 1 → a = 1) :
    ∃ y : L →+ ℤ, (∀ i, y (β i) = 0 ↔ t (Multiplicative.ofAdd (β i)) = 1) ∧
      ∀ i j, y (β i) = y (β j) ↔
        t (Multiplicative.ofAdd (β i)) = t (Multiplicative.ofAdd (β j)) := by
  classical
  let u : L →+ Additive t.range := MonoidHom.toAdditiveRight t.rangeRestrict
  have : HasUniqueDiv (Additive t.range) := by
    constructor
    intro n hn a b hab
    apply Additive.toMul.injective
    apply Subtype.ext
    apply div_eq_one.mp
    apply ht _ (t.range.div_mem a.toMul.property b.toMul.property) n (Nat.pos_of_ne_zero hn)
    rw [div_pow]
    apply div_eq_one.mpr
    exact congrArg (fun x : Additive t.range => (x.toMul : Eˣ)) hab
  have : Module.Finite ℤ (Additive t.range) := by
    apply Module.Finite.of_surjective u.toIntLinearMap
    intro y
    obtain ⟨x, hx⟩ := t.rangeRestrict_surjective y.toMul
    exact ⟨x.toAdd, congrArg Additive.ofMul hx⟩
  let e := (Module.finBasis ℤ (Additive t.range)).equivFun
  let m := Module.finrank ℤ (Additive t.range)
  let r : L →+ (Fin m → ℤ) := e.toLinearMap.toAddMonoidHom.comp u
  obtain ⟨a, _, hz, he⟩ := Conjectures.LanglandsBridges.V2IntegralWeylWitness
    L (Equiv.Perm (Fin 1)) ι 1 β m r
  let y : L →+ ℤ :=
    { toFun := fun x => ∑ j, a j * r x j
      map_zero' := by simp
      map_add' := by intro x z; simp [mul_add, sum_add_distrib] }
  have eq (x z : L) : r x = r z ↔ t (Multiplicative.ofAdd x) = t (Multiplicative.ofAdd z) := by
    change e (u x) = e (u z) ↔ _
    rw [e.injective.eq_iff]
    exact ⟨fun h => congrArg (fun v : Additive t.range => (v.toMul : Eˣ)) h,
      fun h => Additive.toMul.injective (Subtype.ext h)⟩
  refine ⟨y, fun i => (hz i).trans ?_, fun i j => (he i j).trans (eq _ _)⟩
  simpa only [map_zero, show Multiplicative.ofAdd (0 : L) = 1 from rfl, map_one] using eq (β i) 0

end RootCharProof

open RootCharProof

theorem Conjectures.LanglandsBridges.V3LevelRootCharacterReflectionStabilizer : (by
  classical
  exact
    ∀ (ι M N E : Type) [Fintype ι] [AddCommGroup M] [Module ℝ M]
      [AddCommGroup N] [Module ℝ N] [Field E]
      (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
      (_b : P.Base) (t : Multiplicative (P.rootSpan ℤ) →* Eˣ),
    let val := fun i : ι => t (Multiplicative.ofAdd (P.rootSpanMem ℤ i))
    let fixes := fun w : P.weylGroup => ∀ j, val (P.weylGroupToPerm w j) = val j
    let refl := RootPairing.weylGroup.ofIdx P
    (∀ a ∈ t.range, ∀ n : ℕ, 0 < n → a ^ n = 1 → a = 1) →
    (∀ i, fixes (refl i) ↔ val i = 1) ∧
    (∀ w : P.weylGroup, fixes w ↔
      w ∈ Subgroup.closure {s : P.weylGroup | ∃ i : ι, val i = 1 ∧ s = refl i})) := by
  classical
  intro ι M N E _ _ _ _ _ _ P _ _ _ b t val fixes refl ht
  obtain ⟨y, hzero, hpair⟩ := integral (P.rootSpanMem ℤ) t ht
  let Y (i : ι) := y (P.rootSpanMem ℤ i)
  have neg (i : ι) : Y (P.reflectionPerm i i) = -Y i := by
    unfold Y
    rw [P.rootSpanMem_reflectionPerm_self, map_neg]
  have fixed (g : P.weylGroup) : fixes g ↔ ∀ j, Y (P.weylGroupToPerm g j) = Y j :=
    forall_congr' (fun j => (hpair _ j).symm)
  have one (i : ι) : fixes (refl i) ↔ val i = 1 := by
    rw [fixed]
    refine Iff.trans ?_ (hzero i)
    constructor
    · intro h
      have e : Y (P.reflectionPerm i i) = Y i := h i
      rw [neg] at e
      change Y i = 0
      omega
    · intro h j
      have he : P.rootSpanMem ℤ (P.reflectionPerm i j) =
          P.rootSpanMem ℤ j - P.pairingIn ℤ j i • P.rootSpanMem ℤ i := by
        apply Subtype.ext
        change P.root (P.reflectionPerm i j) = P.root j - P.pairingIn ℤ j i • P.root i
        rw [P.root_reflectionPerm, RootPairing.reflection_apply_root' ℤ]
      change y (P.rootSpanMem ℤ (P.reflectionPerm i j)) = y (P.rootSpanMem ℤ j)
      rw [he, map_sub, map_zsmul, h, smul_zero, sub_zero]
  refine ⟨one, ?_⟩
  let X : Set P.weylGroup := {s | ∃ i : ι, val i = 1 ∧ s = refl i}
  obtain ⟨d, hd⟩ := dominant b y
  intro w
  constructor
  · intro hw
    apply generates d Y (Subgroup.closure X) hd neg _ w ((fixed w).mp hw)
    intro i hi
    have hv := (hzero i).mp hi
    exact ⟨Subgroup.subset_closure ⟨i, hv, rfl⟩, (fixed _).mp ((one i).mpr hv)⟩
  · let H : Subgroup P.weylGroup :=
      { carrier := {g | fixes g}
        one_mem' := by
          intro i
          rw [map_one, Equiv.Perm.one_apply]
        mul_mem' := by
          intro u v hu hv j
          change fixes u at hu
          change fixes v at hv
          rw [map_mul, Equiv.Perm.mul_apply]
          exact (hu _).trans (hv _)
        inv_mem' := by
          intro u hu j
          change fixes u at hu
          have h := hu (P.weylGroupToPerm u⁻¹ j)
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Equiv.Perm.one_apply] at h
          exact h.symm }
    have sub : X ⊆ (H : Set P.weylGroup) := by
      rintro _ ⟨i, hi, rfl⟩
      exact (one i).mpr hi
    exact fun hw => (Subgroup.closure_le H).mpr sub hw
