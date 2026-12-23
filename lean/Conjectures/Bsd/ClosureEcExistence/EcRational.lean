import Conjectures.Bsd.LfunctionRational.Part59
import Conjectures.Bsd.ClosureEcExistence.EcFix
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Rational points: denominators and disk multiples
-/

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Rational blob a2ed4e49eb5e00f929c82d37e8ab92d4e3527d22.
-- Explicit ultrametric denominator relations; PC verification pending.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

variable {p : Nat.Primes}

lemma rational_fixed {z : ℂ} (hz : ∀ g : Aut.G, g z = z) :
    ∃ q : ℚ, (q : ℂ) = z :=
  exists_of_fixed (algebraMap ℚ ℂ) (fun g _ => hz g)

lemma v_den (e : ℂ ≃+* Cp p) (q : ℚ) :
    (World.fin e).v q.den * max 1 ((World.fin e).v q) = 1 := by
  obtain ⟨a,b,h⟩ := q.isCoprime_num_den
  have k : (a:ℂ) * q.num + b * q.den = 1 := by exact_mod_cast h
  have k' : (q:ℂ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  let v := (World.fin e).v
  change v (q.den:ℂ) * max 1 (v (q:ℂ)) = 1
  have vi (z : ℤ) : v (z:ℂ) ≤ 1 := by
    change (World.fin e).v (z:ℂ) ≤ 1
    rw [World.v_int_fin]
    exact IsUltrametricDist.norm_intCast_le_one _ z
  have hn := vi q.num
  have hd : v (q.den:ℂ) ≤ 1 := by
    change (World.fin e).v (q.den:ℂ) ≤ 1
    rw [World.v_nat_fin]
    exact IsUltrametricDist.norm_natCast_le_one _ q.den
  have hm : v (q:ℂ) * v (q.den:ℂ) = v (q.num:ℂ) := by
    have h := congrArg v k'
    rw [map_mul] at h
    exact h
  have hmax : max (v (q.num:ℂ)) (v (q.den:ℂ)) = 1 := by
    apply le_antisymm (max_le hn hd)
    calc
      1 = v ((a:ℂ)*q.num + b*q.den) := by rw [k,map_one]
      _ ≤ max (v ((a:ℂ)*q.num)) (v ((b:ℂ)*q.den)) := by
        simpa only [World.loss_fin,one_mul] using
          (World.fin e).v_add ((a:ℂ)*q.num) ((b:ℂ)*q.den)
      _ = max (v (a:ℂ)*v (q.num:ℂ)) (v (b:ℂ)*v (q.den:ℂ)) := by rw [map_mul,map_mul]
      _ ≤ _ := max_le_max
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (vi a) (v.nonneg (q.num:ℂ)))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (vi b) (v.nonneg (q.den:ℂ)))
  rcases le_total (v (q:ℂ)) 1 with hq|hq
  · rw [max_eq_left hq,mul_one]
    have hND : v (q.num:ℂ) ≤ v (q.den:ℂ) := by
      rw [←hm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (v.nonneg (q.den:ℂ))
    simpa only [max_eq_right hND] using hmax
  · rw [max_eq_right hq,mul_comm,hm]
    have hDN : v (q.den:ℂ) ≤ v (q.num:ℂ) := by
      rw [←hm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hq (v.nonneg (q.den:ℂ))
    simpa only [max_eq_left hDN] using hmax

def boundedRats (C : ℝ) : Set ℂ :=
  {z | (∀ g : Aut.G, g z = z) ∧
    (∀ p : Nat.Primes, ∀ e : ℂ ≃+* Cp p, (World.fin e).v z ≤ 1) ∧
    (World.inf 1).v z ≤ C}

lemma nonempty_ringEquiv_Cp (p : Nat.Primes) : Nonempty (ℂ ≃+* Cp p) := inferInstance

lemma finite_boundedRats (C) : (boundedRats C).Finite := by
  obtain ⟨n,hn⟩ := exists_int_gt C
  refine ((Set.finite_Icc (-n) n).image Int.cast).subset ?_
  rintro z ⟨fixed,pad,arch⟩
  obtain ⟨q,rfl⟩ := rational_fixed fixed
  have d : q.den = 1 := by
    by_contra ne
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨e⟩ := nonempty_ringEquiv_Cp ⟨p,hp⟩
    have h := v_den e q
    erw [max_eq_left (pad _ e),mul_one,World.v_nat_unit] at h
    exact h dvd
  have m : (q.num : ℂ) = q := by exact_mod_cast (q.den_eq_one_iff.mp d)
  refine ⟨q.num, ?_, m⟩
  rw [← m,World.inf_int] at arch
  exact abs_le.mp (by exact_mod_cast arch.trans hn.le)

namespace Model

def Rational (E : Model) (P : Pt) : Prop :=
  ∀ g, E.auto g P = P

namespace Rational
variable {E : Model} {P : Pt}

lemma nsmul (h : E.Rational P) (n : ℕ) : E.Rational (n • P) :=
  fun g => by rw [map_nsmul,h]

lemma coords (h : E.Rational P) :
    ∃ x y : ℚ, (x:ℂ) = E.T.x P ∧ (y:ℂ) = E.T.y P := by
  obtain ⟨x,hx⟩ := rational_fixed (z:=E.T.x P) (fun _ => by rw [← E.auto_x,h])
  obtain ⟨y,hy⟩ := rational_fixed (z:=E.T.y P) (fun _ => by rw [← E.auto_y,h])
  exact ⟨x,y,hx,hy⟩

lemma denominator (h : E.Rational P) (ne : P ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧ (∀ g : Aut.G, g d = d) ∧
      ∀ p : Nat.Primes, ∀ e : ℂ ≃+* Cp p, (World.fin e).v d = E.rho (.fin e) P := by
  obtain ⟨x,y,hx,hy⟩ := h.coords
  refine ⟨(y.den : ℂ) / x.den, by simp, by simp, ?_⟩
  intro p e
  have a := v_den e x
  have b := v_den e y
  rw [hx] at a
  rw [hy] at b
  have hxpos : 0 < max 1 ((World.fin e).v (E.T.x P)) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have hypos : 0 < max 1 ((World.fin e).v (E.T.y P)) :=
    zero_lt_one.trans_le (le_max_left _ _)
  have ha := mul_right_cancel₀ hxpos.ne' (a.trans (E.rho_x (.fin e) ne).symm)
  have hb := mul_right_cancel₀ hypos.ne' (b.trans (E.rho_y (.fin e) ne).symm)
  rw [map_div₀,hb,ha]
  have rpos := E.rho_pos (.fin e) ne
  field_simp [rpos.ne'] <;> ring

lemma rho_lt (h : E.Rational P) {e : ℂ ≃+* Cp p}
    (he : E.rho (.fin e) P < 1) (f : ℂ ≃+* Cp p) : E.rho (.fin f) P < 1 := by
  obtain ⟨x,_,hx,_⟩ := h.coords
  refine (E.rho_le_one ..).lt_of_ne ?_
  have hh := he.ne
  rw [Ne, rho_eq_one, ← hx, World.v_rat_fin] at hh ⊢
  exact hh

lemma disk (h : E.Rational P) (p : Nat.Primes) :
    ∃ n : ℕ, 0 < n ∧ ∀ e : ℂ ≃+* Cp p, E.rho (.fin e) (n • P) < 1 := by
  obtain ⟨e⟩ := nonempty_ringEquiv_Cp p
  let Q (n : ℕ) := (n+1) • P
  by_cases H : ∃ n, E.rho (.fin e) (Q n) < 1
  · obtain ⟨n,hn⟩ := H
    exact ⟨n+1,n.succ_pos,(h.nsmul _).rho_lt hn⟩
  have unit (n) : E.rho (.fin e) (Q n) = 1 :=
    (E.rho_le_one ..).antisymm (not_lt.mp fun lt => H ⟨_,lt⟩)
  have rat (n) : E.Rational (Q n) := h.nsmul _
  choose x y hx hy using fun n => (rat n).coords
  let z n : ℚ_[p.val] × ℚ_[p.val] := (x n, y n)
  have bd (n) : z n ∈ Metric.closedBall 0 1 := by
    have k := E.xy_int _ (unit n)
    rw [← hx,← hy,World.v_rat_fin,World.v_rat_fin] at k
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le k.1 k.2
  have pos : 0 < Real.sqrt ((World.fin e).v (discriminant E.a E.b)) :=
    Real.sqrt_pos.mpr ((World.fin e).v.pos (by exact_mod_cast E.disc_ne))
  obtain ⟨_,_,f,hf,hz⟩ := (isCompact_closedBall ..).tendsto_subseq bd
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq _ pos
  obtain ⟨m,n,mn,d⟩ : ∃ m n, m < n ∧ dist (z n) (z m) <
      Real.sqrt ((World.fin e).v (discriminant E.a E.b)) :=
    ⟨_,_,hf (Nat.lt_succ_self k),hk _ (Nat.le_succ _) _ le_rfl⟩
  have lo := E.xy_lower _ (unit n) (unit m)
  rw [← hx,← hx,← hy,← hy,← Rat.cast_sub,← Rat.cast_sub,
    World.v_rat_fin,World.v_rat_fin,Rat.cast_sub,Rat.cast_sub] at lo
  rw [dist_eq_norm,Prod.norm_def] at d
  have lt := lo.trans_lt d
  refine ⟨(n+1)-(m+1), by omega, (h.nsmul _).rho_lt (e:=e) ?_⟩
  rw [sub_nsmul _ (by omega), ← sub_eq_add_neg]
  exact (mul_lt_iff_lt_one_right pos).mp lt

end Rational
end Model
end OAI.NumberTheory.RankCircuits.EC
