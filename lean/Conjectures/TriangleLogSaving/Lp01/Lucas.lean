import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.ZMod.Basic

namespace LP01

def modPower (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    Nat.mod (Nat.mul (Nat.pow (modPower n a f (Nat.div e 256)) 256)
      (Nat.pow a (Nat.mod e 256))) n

private theorem modPower_cast (n a f e : ℕ) (he : e < 256^f) :
    (modPower n a f e : ZMod n) = (a : ZMod n)^e := by
  induction f generalizing e with
  | zero =>
    rw [pow_zero] at he
    rw [modPower, show e = 0 from by omega, pow_zero, Nat.cast_one]
  | succ f ih =>
    rw [pow_succ] at he
    change ((modPower n a f (e/256) ^ 256 * a ^ (e % 256) % n : ℕ) : ZMod n) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr he),
      ← pow_mul, Nat.mul_comm (e/256), ← pow_add, Nat.div_add_mod]

private theorem modPower_val {n a e : ℕ} (hn : 1 < n) (he : e < 256^5) :
    ((a : ZMod n)^e).val = modPower n a 5 e := by
  rw [← modPower_cast n a 5 e he]
  apply ZMod.val_natCast_of_lt
  rw [show 5 = 4+1 by rfl, modPower]
  exact Nat.mod_lt _ (by omega)

private theorem mem_factors {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hp : ∀ p ∈ l, p.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons p l ih =>
    rw [List.prod_cons] at hd
    rw [List.mem_cons]
    rcases hq.dvd_mul.mp hd with h|h
    · exact Or.inl (((Nat.dvd_prime (hp p (List.mem_cons_self))).mp h).resolve_left hq.ne_one)
    · exact Or.inr (ih (fun r hr => hp r (List.mem_cons_of_mem _ hr)) h)

def check (n a : ℕ) (l : List ℕ) : Bool :=
  Nat.blt 1 n && (Nat.blt (n-1) (256^5) &&
    (Nat.beq l.prod (n-1) &&
      (Nat.beq (modPower n a 5 (n-1)) 1 &&
        l.eraseDups.all (fun q => !(Nat.beq (modPower n a 5 ((n-1)/q)) 1)))))

theorem pratt (n a : ℕ) (l : List ℕ) (hp : ∀ q ∈ l, q.Prime)
    (h : check n a l = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨hn,hb,hl,hfull,hpart⟩ := h
  refine lucas_primality n (a : ZMod n) ?_ ?_
  · rw [← modPower_cast n a 5 (n-1) hb, hfull, Nat.cast_one]
  · intro q hq hd he
    have hmem := mem_factors hq l hp (hl.symm ▸ hd)
    have htest := hpart q (List.mem_eraseDups.mpr hmem)
    have hval := modPower_val (a := a) hn ((Nat.div_le_self (n-1) q).trans_lt hb)
    rw [he, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] at hval
    rw [← hval] at htest
    contradiction

end LP01


namespace LP01
def Certified (l : List ℕ) := ∀ q ∈ l, q.Prime

theorem noFactors : Certified [] := by simp [Certified]

theorem factor {p : ℕ} {l : List ℕ} (hp : Nat.Prime p) (h : Certified l) :
    Certified (p::l) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact h q hq

theorem primeBy (n a : ℕ) {l : List ℕ} (hp : Certified l) (h : check n a l = true) :
    Nat.Prime n := pratt n a l hp h
end LP01
