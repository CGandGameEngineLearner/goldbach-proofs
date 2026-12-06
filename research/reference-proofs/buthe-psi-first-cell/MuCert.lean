import RangeCheck
import RowBase

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

def primeBit (p : ℕ) : Bool :=
  (p==2) || (decide (3≤p) && (p%2==1) && ButheSieve.baseMask.testBit ((p-3)/2))

theorem primeBit_sound {p : ℕ} (h : primeBit p=true) : p.Prime := by
  simp only [primeBit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨lo,odd⟩,bit⟩
  · exact Nat.prime_two
  · have prime := ((ButheSieve.base_lookup _).mp bit).2
    rwa [show 3+2*((p-3)/2)=p by omega] at prime

private theorem moebius_at_factor {n p : ℕ} (hp : p.Prime) (dvd : p∣n) :
    μ n = if p∣n/p then 0 else -(μ (n/p)) := by
  have e := Nat.mul_div_cancel' dvd
  split_ifs with h
  · apply moebius_eq_zero_of_not_squarefree
    intro hs
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    simpa only [e] using Nat.mul_dvd_mul_left p h
  · calc
      μ n = μ (p*(n/p)) := congrArg _ e.symm
      _ = _ := by rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr h),
        moebius_apply_prime hp]; ring

/-- A zero factor marks a proposed prime; a positive factor must itself be prime. -/
def muCheck (v : ℕ→ℤ) (n p : ℕ) : Bool :=
  if n==1 then v n==1 else if p==0 then primeBit n && (v n==(-1)) else
  primeBit p && decide (1<p) && decide (0<n) && (n%p==0) &&
    (v n == (if (n/p)%p==0 then 0 else -(v (n/p))))

theorem muCheck_sound {v : ℕ→ℤ} {bound : ℕ}
    (hc : ∀ n, 0<n → n≤bound → ∃ p, muCheck v n p=true) :
    ∀ n, 0<n → n≤bound → v n=μ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro pos le
    obtain ⟨p,test⟩ := hc n pos le
    unfold muCheck at test
    split at test
    · rename_i h1
      have eq : n=1 := Nat.eq_of_beq_eq_true h1
      subst n
      simpa using test
    · split at test
      · simp only [Bool.and_eq_true,beq_iff_eq] at test
        rw [moebius_apply_prime (primeBit_sound test.1)]
        exact test.2
      · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
        obtain ⟨⟨⟨⟨pr,one⟩,_⟩,mod⟩,val⟩ := test
        have dvd := Nat.dvd_of_mod_eq_zero mod
        rw [moebius_at_factor (primeBit_sound pr) dvd]
        have smaller := Nat.div_lt_self pos one
        have ppos : 0<n/p := Nat.div_pos (Nat.le_of_dvd pos dvd) (by omega)
        rw [←ih (n/p) smaller ppos (by omega)]
        simpa only [Nat.dvd_iff_mod_eq_zero] using val

def factorRun (v : ℕ→ℤ) : ℕ→ℕ→ℕ→Bool
  | 0,_,_ => true
  | len+1,n,word =>
      muCheck v n (word%1024) && factorRun v len (n+1) (word >>> 10)

def HasFactors (v : ℕ→ℤ) (lo len : ℕ) :=
  ∀ n, lo≤n → n < lo+len → ∃ p, muCheck v n p=true

theorem factors_of_run {v : ℕ→ℤ} {lo len word : ℕ} (h : factorRun v len lo word=true) :
    HasFactors v lo len := by
  induction len generalizing lo word with
  | zero => intro n l u; omega
  | succ len ih =>
    simp only [factorRun,Bool.and_eq_true] at h
    obtain ⟨first,tail⟩ := h
    intro n l u
    by_cases eq : n=lo
    · exact eq ▸ ⟨_,first⟩
    · exact ih tail n (by omega) (by omega)

theorem factors_join {v : ℕ→ℤ} {lo n m : ℕ} (h : HasFactors v lo n) (k : HasFactors v (lo+n) m) :
    HasFactors v lo (n+m) := by
  intro i l r
  by_cases hlt : i < lo+n
  · exact h i l hlt
  · exact k i (by omega) (by omega)

end ButheAnchor.Seven
