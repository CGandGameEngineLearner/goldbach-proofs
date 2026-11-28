import Mathlib
namespace WheelSurvivors
open Finset
private noncomputable def C (n d : ℕ) :=
  Nat.card {x : ZMod d // IsUnit (x*((n:ZMod d)-x))}
private theorem mult (n a b : ℕ) (h : a.Coprime b) : C n (a*b) = C n a*C n b := by
  let e := ZMod.chineseRemainder h
  let eqv : {x : ZMod (a*b) // IsUnit (x*((n:ZMod (a*b))-x))} ≃
      {x : ZMod a // IsUnit (x*((n:ZMod a)-x))} × {x : ZMod b // IsUnit (x*((n:ZMod b)-x))} := by
    apply (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
    intro x
    change IsUnit (x*((n:ZMod (a*b))-x)) ↔ _
    rw [← isUnit_map_iff e (x*((n:ZMod (a*b))-x)),map_mul,map_sub,map_natCast,Prod.isUnit_iff]
    rfl
  exact (Nat.card_congr eqv).trans (Nat.card_prod _ _)
private theorem prime (n p : ℕ) (hp : p.Prime) : C n p = if p ∣ n then p-1 else p-2 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have eqs : (univ.filter fun x : ZMod p => IsUnit (x*((n:ZMod p)-x))) = univ \ {0,(n : ZMod p)} := by
    ext x; simp [isUnit_iff_ne_zero,sub_ne_zero,ne_comm]
  unfold C
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eqs,card_sdiff_of_subset (subset_univ _)]
  by_cases h : p ∣ n
  · simp [h,(ZMod.natCast_eq_zero_iff n p).mpr h]
  · simp [h,Ne.symm ((ZMod.natCast_eq_zero_iff n p).not.mpr h)]
private theorem prod (n : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    C n (∏ p ∈ s,p) = ∏ p ∈ s, if p ∣ n then p-1 else p-2 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    unfold C
    have e : {x : ZMod 1 // IsUnit (x*((n:ZMod 1)-x))} ≃ ZMod 1 :=
      Equiv.subtypeUnivEquiv (fun x => by rw [Subsingleton.elim (x*((n:ZMod 1)-x)) 1]; exact isUnit_one)
    rw [Nat.card_congr e,Nat.card_zmod]
  | @insert p s hp ih =>
    have hpp := hs p (mem_insert_self p s)
    have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have co : p.Coprime (∏ q ∈ s,q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      apply (Nat.coprime_primes hpp (hsp q hq)).mpr
      exact fun he => hp (he ▸ hq)
    rw [prod_insert hp, mult n p _ co,prime n p hpp,ih hsp,prod_insert hp]
theorem result (n d : ℕ) (hd : 2≤d) (hs : Squarefree d) :
    ((range d).filter fun k => k.Coprime d ∧ (n+d-k).Coprime d).card =
      ∏ p ∈ d.primeFactors, if p∣n then p-1 else p-2 := by
  classical
  have _ : NeZero d := ⟨by omega⟩
  have eqc : C n d = ∏ p ∈ d.primeFactors, if p∣n then p-1 else p-2 := by
    convert prod n d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) using 1
    rw [Nat.prod_primeFactors_of_squarefree hs]
  rw [← eqc,C,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have bridge (k : ℕ) (hk : k < d) : IsUnit ((k : ZMod d)*((n : ZMod d)-k)) ↔ k.Coprime d ∧ (n+d-k).Coprime d := by
    have he : ((n+d-k:ℕ):ZMod d)=(n:ZMod d)-k := by rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]
    rw [IsUnit.mul_iff,← he,ZMod.isUnit_iff_coprime,ZMod.isUnit_iff_coprime]
  apply card_bij (fun (k : ℕ) _ => (k : ZMod d))
  · intro k hk
    obtain ⟨hr,h⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_univ _,(bridge k (mem_range.mp hr)).mpr h⟩
  · intro a ha b hb he
    have eqv := congrArg ZMod.val he
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] using eqv
  · intro x hx
    have hr := ZMod.val_lt x
    have h := (mem_filter.mp hx).2
    refine ⟨x.val,mem_filter.mpr ⟨mem_range.mpr hr,(bridge x.val hr).mp ?_⟩,ZMod.natCast_zmod_val x⟩
    simpa using h
end WheelSurvivors

theorem Conjectures.Cuts.Taskca48172ce4514368ae8e4fc7 : (∀ (x1 x2 : ℕ), (2 : ℕ) ≤ x2 → Squarefree x2 → {x5 ∈ Finset.range x2 | x5.Coprime x2 ∧ (x1 + x2 - x5).Coprime x2}.card = ∏ x5 ∈ x2.primeFactors, if x5 ∣ x1 then x5 - (1 : ℕ) else x5 - (2 : ℕ)) := WheelSurvivors.result
