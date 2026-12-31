import Conjectures.TriangleLogSaving.Eg05.ShortSignature

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05

structure Endpoint (S n i j : ℕ) (v : ℝ) (x : PrimePart) : Prop where
  lo : S^(2498+i) ≤ x.mult
  hi : x.mult ≤ S^(2521+j)
  odd : Odd x.mult
  prime : x.p.Prime
  gt : S^27000 < x.p
  value : EK03.wt n x.mult = v

variable {S M T i j l h g k t n a b v : ℕ} {z : ℤ} {x : PrimePart} {V : ℝ}
  {C B : ℕ} {s : Site C B} {I : Finset ℕ}

lemma Target.over (u : Target T n) (r : Regime S M T) (ht : S^2520 < t) : n < t^16 := by
  have hl := r.hi.trans_lt ((r.pow (by decide : 2500 ≤ 2520)).trans_lt ht)
  exact u.high.trans_lt (Nat.pow_lt_pow_left hl (by decide))

lemma Target.pair_cut (u : Target T n) (hl : T < 2*t) (hu : 5*t ≤ 3*T) :
    t^16 ≤ n ∧ n < (2*t)^16 := by
  refine ⟨?_,u.high.trans_lt (Nat.pow_lt_pow_left hl (by decide))⟩
  have he := Nat.pow_le_pow_left hu 16
  rw [mul_pow,mul_pow] at he
  have hv := he.trans (Nat.mul_le_mul_left _ u.low)
  norm_num at hv
  omega

lemma Packet.endpoint (p : Packet S k I g i j z x) (r : Regime S M T)
    (hm : Middle S I l h) (hl : 2498 ≤ l) (hu : h ≤ 2521) (hg : 27000 ≤ g)
    (he : EK03.wt n x.mult = V) : Endpoint S n i j V x := by
  obtain ⟨ha,hb⟩ := hm.bounds _ p.t
  obtain ⟨hp,_,hq⟩ := mem_primeBand.mp p.p
  refine ⟨?_,?_,p.oddt.mul p.oddv,hq,(r.pow hg).trans_lt hp,he⟩
  · rw [pow_add]
    exact Nat.mul_le_mul ((r.pow hl).trans ha) p.lo
  · rw [pow_add]
    exact Nat.mul_le_mul (hb.trans (r.pow hu)) p.hi

lemma Packet.negative (p : Packet s.S k s.negSide g i j z x) (u : Target s.T n)
    (hi : 1 ≤ i) (hj : j ≤ 370) (hg : 27000 ≤ g) : Endpoint s.S n i j (-1) x := by
  apply p.endpoint s.regime s.middleNegative le_rfl (by decide) hg
  obtain ⟨_,hl,hu,a,b,ha,hb,ha',_,heq,he⟩ := s.regime.negative_mem p.t
  have hx : 100 ≤ x.v := s.regime.large.trans ((Nat.le_pow hi).trans p.lo)
  have hv : x.v < a := by
    apply lt_of_le_of_lt p.hi
    exact (Nat.pow_lt_pow_right s.regime.two (by omega : j < 1000)).trans_le ha'
  exact wt_pair ha hb heq (by omega) hv he (u.pair_cut hl hu).1 (u.pair_cut hl hu).2

lemma Packet.positive (p : Packet s.S k s.posSide g i j z x) (u : Target s.T n)
    (hi : 1 ≤ i) (hj : j ≤ 370) (hg : 27000 ≤ g) : Endpoint s.S n i j 0 x := by
  apply p.endpoint s.regime s.middlePositive (by decide) le_rfl hg
  obtain ⟨ht,_,hp⟩ := mem_primeBand.mp p.t
  have hx : 100 ≤ x.v := s.regime.large.trans ((Nat.le_pow hi).trans p.lo)
  have hv : x.v^16 ≤ n := (Nat.pow_le_pow_left p.hi 16).trans
    ((pow_mul _ _ _).symm.le.trans ((s.regime.pow (by omega)).trans (u.min s.regime)))
  rw [PrimePart.mult,wt_drop hp (u.over s.regime ht) (by omega),wt_small (by omega) hv]

lemma Coord.odd {A : ℕ} (h : Coord S M A a) (r : Regime S M T) : Odd a := by
  have hs := r.large.trans ((Nat.le_pow (by decide)).trans h.range.1)
  exact h.prime.odd_of_ne_two (by omega)

lemma Coord.over {A : ℕ} (h : Coord S M A a) (r : Regime S M T) (u : Target T n) :
    n < a^16 := u.over r ((r.pow (by decide : 2520 ≤ 9999)).trans_lt (h.floor.trans_lt h.lo))

lemma Endpoint.attach {A : ℕ} (h : Endpoint S n i j V x)
    (ha : Coord S M A a) (r : Regime S M T) (u : Target T n) :
    Odd (a*x.mult) ∧ EK03.wt n (a*x.mult) = V ∧
      signature n (a*x.mult) = signature n x.mult := by
  have hp : 0 < x.mult := (pow_pos r.pos _).trans_le h.lo
  exact ⟨(ha.odd r).mul h.odd,(wt_drop ha.prime (ha.over r u) hp).trans h.value,
    signature_drop ha.prime (ha.over r u) x.mult⟩

end EG05
end
