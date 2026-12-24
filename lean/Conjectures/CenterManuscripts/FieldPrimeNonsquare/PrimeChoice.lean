import Mathlib
namespace FieldBound
open Primrec

def bigger (n : ℕ) := Nat.findGreatest Nat.Prime (n.factorial+1)

theorem bigger_spec (n : ℕ) : (bigger n).Prime ∧ n < bigger n := by
  have hn := Nat.factorial_pos n
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n.factorial+1 ≠ 1)
  have hu := Nat.le_of_dvd (by omega) hd
  have hl : n < p := by
    by_contra! h
    have := (Nat.dvd_add_right (Nat.dvd_factorial hp.pos h)).mp hd
    exact hp.not_dvd_one this
  refine ⟨Nat.findGreatest_spec hu hp,lt_of_lt_of_le hl ?_⟩
  exact le_of_not_gt (fun h => Nat.findGreatest_is_greatest h hu hp)

theorem fac_prim : Primrec Nat.factorial := by
  refine (Primrec.nat_rec₁ (f:=fun i a : ℕ => (i+1)*a) 1
    (nat_mul.comp (succ.comp fst) snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun v => (n+1)*v) ih

theorem pow_prim {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ^ g a) := by
  refine (Primrec.nat_rec' (h:=fun a (p : ℕ × ℕ) => p.2 * f a) hg (const 1)
    (nat_mul.comp (snd.comp snd) (hf.comp fst)).to₂).of_eq ?_
  intro a
  generalize g a = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact congrArg (· * f a) ih

theorem prime_prim : PrimrecPred Nat.Prime := by
  have hr : PrimrecRel fun d n : ℕ => ¬ (n % d = 0 ∧ d ≠ 1) :=
    PrimrecPred.not (PrimrecPred.and
      (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)) (Primrec.eq.comp fst (const 1)).not)
  refine ((nat_le.comp (const 2) Primrec.id).and
    (hr.forall_lt.comp Primrec.id Primrec.id)).of_eq ?_
  intro n
  simp only [Nat.prime_def_lt, Nat.dvd_iff_mod_eq_zero, not_and, not_not, id_eq]

theorem bigger_prim : Primrec bigger := by
  exact Primrec.nat_findGreatest (p:=fun _ n => Nat.Prime n)
    (succ.comp fac_prim) (prime_prim.comp snd)
end FieldBound
