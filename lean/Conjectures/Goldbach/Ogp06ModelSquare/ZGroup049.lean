import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup047
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup048

-- LocalCost
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

lemma local_eq (W : ℕ → ℝ) (hp : p.Prime) (j : ℕ) (x : ℝ) :
    tilt (1-x) W (p^j) = localW p W j * ((p:ℝ)^j)^x := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [tilt,Nat.cast_pow,Real.rpow_sub (by positivity),Real.rpow_one,localW]
  field_simp

lemma unit_profile : Profile (fun _ => 1) := by
  refine ⟨Sift.unit,ordinary_mass,?_,0,fun _ _ _ j => ?_⟩
  · intro p hp
    have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have h0 : 0 < (p:ℝ) := by linarith
    refine ⟨1/2,by norm_num,?_⟩
    have h := summable_geometric_of_lt_one (by positivity : 0 ≤ (p:ℝ)^(-(1/2:ℝ)))
      (Real.rpow_lt_one_of_one_lt_of_neg h1 (by norm_num))
    refine h.congr fun j => ?_
    rw [← local_eq _ hp,tilt,Nat.cast_pow,← Real.rpow_mul_natCast (by positivity),
      mul_comm,Real.rpow_natCast_mul (by positivity),
      show (1:ℝ)-1/2 = 1/2 by norm_num,Real.rpow_neg (by positivity),one_div]
    simp [one_div]
  · nlinarith [Nat.cast_nonneg (α:=ℝ) j]

lemma Profile.tiltable (h : Profile W) (hp : p.Prime) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, Summable (fun j : ℕ => tilt (1-δ) W (p^j)) := by
  obtain ⟨d,hd,hs⟩ := h.exp p hp
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hd : Set.Iio d ∈ 𝓝 0)] with δ he
  refine Summable.of_nonneg_of_le (fun j => tilt_nn h.toPosMul _ _) (fun j => ?_) hs
  simp only [local_eq W hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by exact_mod_cast hp.one_lt.le : 1 ≤ (p:ℝ))) (le_of_lt he))
    (div_nonneg (h.nn _) (by positivity))

lemma Profile.cost (h : Profile W) (hp : primes P) :
    ∃ d C : ℝ, 0 < d ∧ 1 ≤ C ∧ ∀ δ ≤ d, ∀ N, cash N (1-δ) W P ≤ C := by
  have hs : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p ∈ P, Summable (fun j : ℕ => tilt (1-d) W (p^j)) :=
    (P.eventually_all).mpr fun p he => h.tiltable (hp _ he)
  obtain ⟨d,hd,hz⟩ := (hs.and self_mem_nhdsWithin).exists
  let C := ∏ p ∈ P, ∑' j : ℕ, tilt (1-d) W (p^j)
  have hb : ∀ δ ≤ d, ∀ N, cash N (1-δ) W P ≤ C := by
    intro δ hδ N
    refine prod_le_prod₀ (fun p _ => add_nonneg zero_le_one
      (tail_nn h.toPosMul _ _ p)) (fun p hh => ?_)
    refine le_trans ?_ ((hd p hh).sum_le_tsum (range (N+1)) (fun _ _ => tilt_nn h.toPosMul _ _))
    rw [sum_range_succ',pow_zero,(h.toPosMul.tilt _).one,add_comm]
    refine add_le_add_left (sum_le_sum fun j _ => ?_) _
    exact div_le_div_of_nonneg_left (h.nn _) (by
      have := (hp p hh).pos
      positivity) (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.one_le_pow _ _ (hp p hh).pos) (by linarith))
  exact ⟨d,C,hz,(cash_lb h.toPosMul 1 (1-d) P).trans (hb _ le_rfl _),hb⟩
end Twin

end DM
end

-- Inside
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

structure Tame (J : ℕ) (κ Z : ℝ) (W : ℕ → ℝ) : Prop extends Profile W where
  size : 96 ≤ J
  pos : 0 < κ
  tiny : κ ≤ 1/8
  base : 1 ≤ Z
  out : ∀ p : ℕ, J < p → p.Prime → ∀ n : ℕ, W (p^n) ≤ (n+1:ℝ)^2
  limit : ∀ δ ≤ 4*κ, ∀ N, cash N (1-δ) W (small J) ≤ Z

lemma prepare (hw : Profile W) (hv : Profile V) (r : ℕ) :
    ∃ J κ Z, r ≤ J ∧ Tame J κ Z W ∧ Tame J κ Z V ∧ Tame J κ Z (fun _ => 1) := by
  obtain ⟨j,hj⟩ := hw.ram
  obtain ⟨k,hk⟩ := hv.ram
  let J := max (max 96 r) (max j k)
  obtain ⟨a,A,ha,hA,ea⟩ := hw.cost (small_primes J)
  obtain ⟨b,B,hb,hB,eb⟩ := hv.cost (small_primes J)
  obtain ⟨c,C,hc,hC,ec⟩ := unit_profile.cost (small_primes J)
  let κ := min (1/8) (min a (min b c) / 4)
  let Z := max A (max B C)
  have hp : 0 < κ := by unfold κ;positivity
  have hh : κ ≤ 1/8 := min_le_left _ _
  have he : 4*κ ≤ min a (min b c) := by
    linarith [show κ ≤ min a (min b c) / 4 from min_le_right _ _]
  have hz : 1 ≤ Z := hA.trans (le_max_left _ _)
  have h1 : 96 ≤ J := by unfold J;omega
  refine ⟨J,κ,Z,by unfold J;omega,
    ⟨hw,h1,hp,hh,hz,fun p h => hj p (by unfold J at h;omega),fun δ hd N =>
      (ea δ (hd.trans (he.trans (min_le_left _ _))) N).trans (le_max_left _ _)⟩,
    ⟨hv,h1,hp,hh,hz,fun p h => hk p (by unfold J at h;omega),fun δ hd N =>
      (eb δ (hd.trans (he.trans (by simp))) N).trans (by unfold Z; simp)⟩,
    ⟨unit_profile,h1,hp,hh,hz,fun _ _ _ n => ?_,fun δ hd N =>
      (ec δ (hd.trans (he.trans (by simp))) N).trans (by unfold Z; simp)⟩⟩
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

lemma Tame.rough (h : Tame J κ Z W) (hn : 0 < n) (hc : clearOf (small J) n) :
    W n ≤ tau n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [h.one,tau_one]
  | prime_pow p k hp hk =>
    rw [tau_pow hp]
    exact h.out p (lt_of_not_ge (fun he =>
      hc p (mem_small.mpr ⟨hp,he⟩) (dvd_pow_self p hk.ne'))) hp k
  | coprime a b ha hb he ia ib =>
    obtain ⟨hc,hd⟩ := (clear_mul (small_primes J)).mp hc
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    rw [h.mul a b ha' hb' he,show tau (a*b)^2 = _ from (tau_mul 2).mul a b ha' hb' he]
    exact mul_le_mul (ia ha' hc) (ib hb' hd) (h.nn _) (sq_nonneg _)

lemma Tame.smooth (h : Tame J κ Z W) (hn : 0 < n) (hs : smoothOn (small J) n) :
    W n ≤ Z * (n:ℝ)^(1-4*κ) := by
  have he : n ∈ sm n (small J) := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,le_rfl⟩,hs⟩
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^(1-4*κ))).mp
  exact (single_le_sum (f:=tilt (1-4*κ) W)
    (fun _ _ => tilt_nn h.toPosMul _ _) he).trans
    ((sm_tilt h.toPosMul (small_primes J) n _).trans (h.limit _ le_rfl _))
end Twin

end DM
end
