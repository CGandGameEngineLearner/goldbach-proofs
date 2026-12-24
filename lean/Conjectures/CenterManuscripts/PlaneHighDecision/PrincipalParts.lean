import Conjectures.CenterManuscripts.PlaneHighDecision.ThreeParts
import Mathlib.FieldTheory.AlgebraicClosure

namespace Conjectures.CenterManuscripts.PlaneHighAux

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

set_option maxHeartbeats 900000 in
theorem constant_of_regular [IsAlgClosed K] {t z : F}
    (ha : regular K t z) (hb : regular K t⁻¹ z) :
    ∃ c : K, algebraMap K F c = z := by
  let f := algebraMap K F
  have he : chart K (0 : F) = f.range := by
    unfold chart
    rw [Set.insert_eq_of_mem (show (0 : F) ∈ Set.range (algebraMap K F) from ⟨0, map_zero _⟩)]
    exact Subring.closure_eq f.range
  have hi : IsIntegral f.range z := by
    rw [← he, ← regular_iff]
    intro V hK _
    exact (V.mem_or_inv_mem t).elim (ha V hK) (hb V hK)
  let e := RingEquiv.ofBijective f.rangeRestrict
    (show Function.Bijective f.rangeRestrict from
      ⟨fun _ _ h => f.injective (congrArg Subtype.val h), fun a => by
        obtain ⟨b, hb'⟩ := a.prop
        exact ⟨b, Subtype.ext hb'⟩⟩)
  have hmap : (algebraMap K F).comp e.symm.toRingHom =
      (RingHom.id F).comp (algebraMap f.range F) := by
    apply RingHom.ext
    intro a
    exact congrArg Subtype.val (e.apply_symm_apply a)
  have hal : IsIntegral K z := IsIntegral.map_of_comp_eq _ _ hmap hi
  have hm := mem_algebraicClosure_iff.mpr hal.isAlgebraic
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hm
  exact IntermediateField.mem_bot.mp hm

def chartAlgebra (K : Type*) [Field K] [Algebra K F] (t : F) : Subalgebra K F :=
  { add_mem' := fun {a b} ha hb V hK ht => V.add_mem a b (ha V hK ht) (hb V hK ht)
    carrier := {z | regular K t z}
    algebraMap_mem' c := fun _ hK _ => hK c
    zero_mem' := fun V _ _ => V.zero_mem
    one_mem' := fun V _ _ => V.one_mem
    mul_mem' := fun {a b} ha hb V hK ht => V.mul_mem a b (ha V hK ht) (hb V hK ht) }

structure SimplePole (K F : Type*) [Field K] [Field F] [Algebra K F] where
  t : F
  h : F
  tr : Transcendental K t
  singular : ¬regular K t h
  bound : overlap K t h
  residue : ∀ a ∈ chartAlgebra K t, ∃ c : K, (a - algebraMap K F c) * h ∈ chartAlgebra K t

namespace SimplePole

variable (P : SimplePole K F)

abbrev R := chartAlgebra K P.t
abbrev S := chartAlgebra K P.t⁻¹

def limit : ℕ → F → Prop
  | 0, z => z ∈ P.R
  | n + 1, z => ∃ w : F, limit n w ∧ z - w * P.h ∈ P.R

theorem zero (n : ℕ) : P.limit n 0 := by
  induction n with
  | zero => exact P.R.zero_mem
  | succ n ih => exact ⟨0, ih, by simp⟩

theorem base {a : F} (ha : a ∈ P.R) (n : ℕ) : P.limit n a := by
  cases n with
  | zero => exact ha
  | succ n => exact ⟨0, P.zero n, by simpa using ha⟩

theorem plus {n : ℕ} {a b : F} (ha : P.limit n a) (hb : P.limit n b) : P.limit n (a + b) := by
  induction n generalizing a b with
  | zero => exact P.R.add_mem ha hb
  | succ n ih =>
    obtain ⟨c, hc, hd⟩ := ha
    obtain ⟨e, he, hf⟩ := hb
    exact ⟨c + e, ih hc he, by rw [add_mul, add_sub_add_comm]; exact P.R.add_mem hd hf⟩

theorem times_base {n : ℕ} {a b : F} (ha : P.limit n a) (hb : b ∈ P.R) :
    P.limit n (a * b) := by
  induction n generalizing a with
  | zero => exact P.R.mul_mem ha hb
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ha
    refine ⟨c * b, ih hc, ?_⟩
    rw [mul_right_comm c b, ← sub_mul]
    exact P.R.mul_mem he hb

theorem minus {n : ℕ} {a b : F} (ha : P.limit n a) (hb : P.limit n b) : P.limit n (a - b) := by
  rw [sub_eq_add_neg]
  exact P.plus ha (by simpa using P.times_base hb (P.R.neg_mem P.R.one_mem))

theorem times_h {n : ℕ} {a : F} (ha : P.limit n a) : P.limit (n + 1) (a * P.h) :=
  ⟨a, ha, by simp⟩

theorem step {n : ℕ} {a : F} (ha : P.limit n a) : P.limit (n + 1) a := by
  induction n generalizing a with
  | zero => exact P.base ha _
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ha
    exact ⟨c, ih hc, he⟩

theorem up {n : ℕ} {a : F} (ha : P.limit n a) (m : ℕ) : P.limit (n + m) a := by
  induction m with
  | zero => exact ha
  | succ m ih => exact P.step ih

theorem times {n m : ℕ} {a b : F} (ha : P.limit n a) (hb : P.limit m b) :
    P.limit (n + m) (a * b) := by
  induction m generalizing b with
  | zero => exact P.times_base ha hb
  | succ m ih =>
    obtain ⟨c, hc, he⟩ := hb
    have h₂ := P.times_h (ih hc)
    have hf := P.up (P.times_base ha he) m
    rw [show a * b = a * (b - c * P.h) + a * c * P.h by ring]
    exact P.plus (P.step hf) h₂

theorem lead {n : ℕ} {a : F} (ha : P.limit (n + 1) a) :
    ∃ c : K, P.limit n (a - algebraMap K F c * P.h ^ (n + 1)) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨b, hb, h⟩ := ha
    obtain ⟨c, hc⟩ := P.residue b hb
    refine ⟨c, ?_⟩
    rw [pow_one, show a - algebraMap K F c * P.h =
      a - b * P.h + (b - algebraMap K F c) * P.h by ring]
    exact P.R.add_mem h hc
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := ha
    obtain ⟨c, hc⟩ := ih hb
    refine ⟨c, _, hc, ?_⟩
    rw [pow_succ _ (n + 1), ← mul_assoc, sub_mul, sub_sub_sub_cancel_right]
    exact h

end SimplePole
end Conjectures.CenterManuscripts.PlaneHighAux
