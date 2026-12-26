import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup025
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup003

-- Conjectures.Goldbach.ChenShortTargetWindow.FromChen
section
/- Use the verified ChenSquareSample block theorem of chth1z. -/
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open scoped Classical

namespace ChenLocal

theorem corr_eq {N t : ℕ} {u g : ℕ → ℝ}
    (ht : 2*N ≤ t) (ho : ∀ n, n ∉ support N → u n = 0 ∧ g n = 0) :
    corr N u g t = (pairValue t u g : ℂ) := by
  have sub : support N ⊆ range (t+1) := by
    intro n hn
    have := (mem_Ioc.mp hn).2
    exact mem_range.mpr (by omega)
  have row (a : ℕ) (ha : a ∈ support N) :
      (∑ b ∈ support N, if a+b=t then (u a : ℂ)*(g b : ℂ) else 0) =
        ((u a*g (t-a):ℝ):ℂ) := by
    have ha' := mem_range.mp (sub ha)
    have hi (b : ℕ) : a+b=t ↔ b=t-a := by omega
    simp only [hi,sum_ite_eq',Complex.ofReal_mul]
    split
    · rfl
    · next h => simp [(ho _ h).2]
  rw [corr,sum_congr rfl row,pairValue,Complex.ofReal_sum]
  exact sum_subset sub (fun n _ h => by simp [(ho _ h).1])

theorem zero_on_miss {t : ℕ} {ν : ℕ → ℝ} (ht : miss t)
    (hs : ∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n) :
    pairValue t ν ν = 0 := by
  apply sum_eq_zero
  intro n hn
  have hn' := mem_range.mp hn
  by_cases hz : ν n = 0
  · rw [hz,zero_mul]
  by_cases hz' : ν (t-n) = 0
  · rw [hz',mul_zero]
  exact False.elim (ht.2 ⟨n,t-n,(hs n hz).2,(hs (t-n) hz').2,by omega⟩)

theorem detect_sieve {N : ℕ} {e : ℝ} {ν m u v : ℕ → ℝ}
    (hpos : ∀ n,0 ≤ ν n ∧ 0 ≤ m n)
    (hs : ∀ n,ν n ≠ 0 → 3<n ∧ IsChen n)
    (hl : ∀ n,m n + u n - v n ≤ ν n)
    (ho : ∀ n,n ∉ support N → u n = 0 ∧ ν n + m n = 0)
    (hi : ∀ n ∈ support N,|ν n + m n| ≤ (N:ℝ)^e)
    (hmain : ∀ T : ℕ,5*(2*N) ≤ 4*T → 4*T ≤ 7*(2*N) → Nat.mod T 6 = 4 →
      (N:ℝ)^(1-e) + pairValue T v (fun n => ν n + m n) ≤ pairValue T m m) :
    Detects N e u (fun n => ν n + m n) := by
  refine ⟨hi,?_⟩
  intro t h1 h2 ht
  have h := lower_sieve_pair t ν m u v (fun n => (hpos n).1) (fun n => (hpos n).2) hl
  rw [zero_on_miss ht hs] at h
  rw [corr_eq (by omega : 2*N ≤ t) ho,Complex.norm_real,Real.norm_eq_abs]
  exact (show (N:ℝ)^(1-e) ≤ -pairValue t u (fun n => ν n + m n) by
    linarith only [h,hmain t h1 h2 ht.1]).trans (neg_le_abs _)

theorem peak_eq (N : ℕ) (u : ℕ → ℝ) (x : ℝ) :
    wave N u x = primeSum (support N) u (-x) := by
  change _ = ∑ a ∈ support N, (u a:ℂ) * GoldbachTripleMomentCharacter.E (((-(a:ℤ)):ℝ)*(-x))
  apply sum_congr rfl
  intro a _
  unfold GoldbachTripleMomentCharacter.E
  push_cast
  ring_nf

def PeakInput : Prop := ∃ k : ℝ, 0 < k ∧ k ≤ 1/4 ∧ ∀ e : ℝ, 0 < e →
  ∀ᶠ N : ℕ in atTop, ∃ u g : ℕ → ℝ, Detects N e u g ∧
    (∀ a ∈ support N, |u a| ≤ (N:ℝ)^e) ∧
    (∀ x : ℝ, ‖wave N u x‖ ≤ (N:ℝ)^(1-k))

theorem peak_of_blocks (hb : BlockSaving) : PeakInput := by
  obtain ⟨k,hk,hk1,h⟩ := hb
  refine ⟨k,hk,hk1,fun e he => ?_⟩
  filter_upwards [h e he] with N hn
  obtain ⟨ν,m,u,v,hpos,hs,hl,ho,hi,hf,hmain⟩ := hn
  exact ⟨u,fun n => ν n + m n,
    detect_sieve hpos hs hl ho (fun n h => (hi n h).2) hmain,
    fun n h => (hi n h).1, fun x => (congrArg norm (peak_eq N u x)).le.trans (hf (-x))⟩

theorem peak_input : PeakInput := peak_of_blocks block_saving

end ChenLocal
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Spectrum
section
/- The support of the second function may be much longer than the support
   of the Chen minorant. Only the minorant needs Fourier cancellation. -/
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open ChenLocal.Grid
open scoped Classical ComplexConjugate

namespace ChenMoving

def R (u : ℕ → ℝ) (n : ℕ) := (u n:ℂ)

theorem global_coeff {M X N t : ℕ} (hm : 2*N + 2*X < M) (ht : t ≤ 2*X)
    {u : ℕ → ℝ} (hu : ∀ n ∉ Ioc N (2*N), u n = 0) (g : ℕ → ℝ) :
    (M:ℂ) * (pairValue t u g:ℂ) = ∑ k ∈ range M,
      (ft M (Ioc N (2*N)) (R u) k * ft M (range (2*X+1)) (R g) k) *
        conj (phase M k t) := by
  have hconv : (pairValue t u g:ℂ) = ∑ a ∈ Ioc N (2*N),
      ∑ b ∈ range (2*X+1), if a+b=t then R u a * R g b else 0 := by
    let S := (range (t+1)) ∩ (Ioc N (2*N))
    rw [pairValue,Complex.ofReal_sum]
    refine Eq.trans (b:=∑ a ∈ S, ((u a*g (t-a):ℝ):ℂ))
      (sum_subset inter_subset_left ?_).symm ?_
    · intro a ha hn
      have hz := hu a (fun hh => hn (mem_inter.mpr ⟨ha,hh⟩))
      simp [hz]
    · have remove : (∑ a ∈ Ioc N (2*N), ∑ b ∈ range (2*X+1),
          if a+b=t then R u a * R g b else 0) =
          ∑ a ∈ S, ∑ b ∈ range (2*X+1), if a+b=t then R u a * R g b else 0 := by
        symm
        refine sum_subset inter_subset_right ?_
        intro a ha hh
        have h : a ∉ range (t+1) := fun ht => hh (mem_inter.mpr ⟨ht,ha⟩)
        rw [mem_range] at h
        exact sum_eq_zero (fun b _ => ite_eq_right (by omega))
      rw [remove]
      apply sum_congr rfl
      intro a ha
      have h := mem_range.mp (mem_inter.mp ha).1
      have he (b : ℕ) : a+b=t ↔ b=t-a := by omega
      simp only [he,sum_ite_eq',mem_range,ite_eq_left (show t-a < 2*X+1 by omega),
        Complex.ofReal_mul,R]
  rw [hconv]
  simp only [ft,sum_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=range M)]
  apply sum_congr rfl
  intro a ha
  have ha' := (mem_Ioc.mp ha).2
  rw [sum_comm (s:=range M)]
  apply sum_congr rfl
  intro b hb
  have hb' := mem_range.mp hb
  have term (k : ℕ) : R u a * phase M k a * (R g b * phase M k b) * conj (phase M k t) =
      R u a * R g b * (phase M k (a+b) * conj (phase M k t)) := by rw [phase_add]; ring
  simp_rw [term,← mul_sum]
  rw [orthogonal (by omega : 0<M) (by omega : a+b<t+M) (by omega : t<a+b+M)]
  split <;> ring

theorem energy {X N : ℕ} {u g : ℕ → ℝ} {A B : ℝ}
    (hu : ∀ n ∉ Ioc N (2*N), u n = 0)
    (hf : FourierBound (Ioc N (2*N)) u A) (hg : ∀ n, |g n| ≤ B) :
    (∑ t ∈ Icc X (2*X), |pairValue t u g|^2) ≤
      A^2 * (((2*X+1:ℕ):ℝ) * B^2) := by
  let M := 2*N+2*X+1
  have hm : 2*N + 2*X < M := Nat.lt_succ_self _
  have hm' : 0 < M := by omega
  let F := ft M (Ioc N (2*N)) (R u)
  let G := ft M (range (2*X+1)) (R g)
  have hs : compact M (Icc X (2*X)) := by
    intro a ha b _
    have := (mem_Icc.mp ha).2; omega
  have hv : compact M (range (2*X+1)) := by
    intro a ha b _
    have := mem_range.mp ha; omega
  have h := bessel hm' hs (R (fun t => pairValue t u g)) (fun k => F k * G k)
    (fun _ ht => global_coeff hm (mem_Icc.mp ht).2 hu g)
  have hb (k : ℕ) : ‖F k‖ ≤ A := by
    have he : F k = ChenLocal.wave N u ((k:ℝ)/M) := by simp only [F,ft,R,ChenLocal.wave,ChenLocal.support,phase_exp]
    rw [he,ChenLocal.peak_eq]
    exact hf _
  have he : (∑ k ∈ range M, ‖G k‖^2) ≤ (M:ℝ) * (((2*X+1:ℕ):ℝ) * B^2) := by
    rw [show G = ft M (range (2*X+1)) (R g) by rfl,parseval hm' hv]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ _n ∈ range (2*X+1), B^2 := by
        apply sum_le_sum
        intro n _
        rw [R,Complex.norm_real,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg _) _
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  simp only [R,Complex.norm_real,Real.norm_eq_abs] at h
  apply le_of_mul_le_mul_left _ (show 0<(M:ℝ) by exact_mod_cast hm')
  refine h.trans ?_
  calc
    _ ≤ ∑ k ∈ range M, A^2 * ‖G k‖^2 := by
      apply sum_le_sum
      intro k _
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb k) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,mul_left_comm (M:ℝ)]
      exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem density_bound {X N : ℕ} {u g : ℕ → ℝ} {A B S : ℝ} (hS : 0 < S)
    (hu : ∀ n ∉ Ioc N (2*N), u n = 0)
    (hf : FourierBound (Ioc N (2*N)) u A) (hg : ∀ n, |g n| ≤ B)
    (E : Finset ℕ) (hE : E ⊆ Icc X (2*X)) (hd : ∀ t ∈ E, S ≤ |pairValue t u g|) :
    (E.card:ℝ) ≤ A^2 * (((2*X+1:ℕ):ℝ) * B^2) / S^2 := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (energy hu hf hg)
  exact (sum_le_sum (fun t ht => pow_le_pow_left₀ hS.le (hd t ht) 2)).trans
    (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _))

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Count
section
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open scoped Classical

namespace ChenMoving

/-- All large-side candidates. The small summand a need only avoid the
    small prime divisors of a and a+2, with no primality test on a. -/
def candidates (N T w : ℕ) := (range (T+1)).filter (fun a =>
  a ∈ Ioc N (2*N) ∧ (Clean w a ∧ Clean w (a+2)) ∧
    3<T-a ∧ IsChen (T-a) ∧ Clean w (T-a) ∧ Clean w (T-a+2))

def rich (c : ℝ) (q N T : ℕ) :=
  let w := smallCut (3*N) q
  c * (rankAlpha q)^2 / 64 * (3*N:ℕ) * density (forbidden T) w ≤
    ((candidates N T w).card:ℝ)

def bad (n : ℕ) := n % 6=4 ∧ ¬ ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p+q=n ∧
  p^3 ≤ n^2 ∧ n ≤ p^2

def allowed (X N : ℕ) := 2*X ≤ N^2 ∧ (2*N)^3 ≤ X^2

theorem count_candidates (N T w B : ℕ) :
    pairValue T (roughWeight (2*N) w) (genuine B w) =
      ((candidates N T w).card:ℝ) * Real.log B := by
  rw [← nsmul_eq_mul,← sum_const,candidates,sum_filter,pairValue]
  apply sum_congr rfl
  intro a _
  rw [rough_on_block,onBlock,genuine,ind,ind]
  by_cases ha : a ∈ Ioc N (2*N)
  · by_cases hp : Clean w a ∧ Clean w (a+2)
    · simp only [ha,hp,ite_true,true_and,one_mul]
      split <;> simp
    · simp [hp]
  · simp [ha]

theorem covered_of_rich {N T q : ℕ} {c : ℝ} (h : rich c q N T) :
    let w := smallCut (3*N) q
    covered N T w (c*(rankAlpha q)^2) (genuine (3*N) w) := by
  intro w
  unfold covered
  rw [count_candidates]
  have hh := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg (3*N))
  apply le_trans _ hh
  dsimp [w]; apply le_of_eq; ring

theorem bad_missing {X N T : ℕ} (h : allowed X N) (ht : T ∈ Icc X (2*X))
    (hbad : bad T) (w : ℕ) :
    missing N T (genuine (3*N) w) := by
  rintro ⟨p,hp,hc,hg⟩
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hp
  have hq := genuine_support hg
  refine hbad.2 ⟨p,T-p,hc,hq.2.1,by have := hq.1; omega,?_,?_⟩
  · exact (Nat.pow_le_pow_left h₂ 3).trans (h.2.trans (Nat.pow_le_pow_left hl 2))
  · exact hu.trans (h.1.trans (Nat.pow_le_pow_left h₁.le 2))

theorem energy_saving {N X : ℕ} {k : ℝ} (hk : 0 < k) (hn : 3 ≤ N)
    (hx : 1 ≤ X) (h : X ≤ N^2) :
    ((N:ℝ)^(1-k))^2 * (((2*X+1:ℕ):ℝ) * Real.log (3*N:ℕ)^2) /
      ((N:ℝ)^(1-k/4))^2 ≤ 3*(8/k)^2*(X:ℝ)^(1-k/2) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hn' : 3 ≤ (N:ℝ) := by exact_mod_cast hn
  have hl : Real.log (3*N:ℕ) ≤ 8/k * (N:ℝ)^(k/4) := by
    have he := Real.log_le_log (by norm_num : (0:ℝ)<3) hn'
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
    calc
      _ ≤ 2*Real.log (N:ℝ) := by linarith only [he]
      _ ≤ 2*((N:ℝ)^(k/4)/(k/4)) := mul_le_mul_of_nonneg_left
        (Real.log_le_rpow_div hp.le (by positivity)) (by norm_num)
      _ = _ := by ring
  have hb : ((2*X+1:ℕ):ℝ) ≤ 3*X := by exact_mod_cast (show 2*X+1 ≤ 3*X by omega)
  have hpow : (X:ℝ)^(k/2) ≤ (N:ℝ)^k := by
    refine (Real.rpow_le_rpow hx'.le (show (X:ℝ) ≤ (N:ℝ)^2 by exact_mod_cast h)
      (show 0 ≤ k/2 by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hp.le]
    congr 1; push_cast; ring
  calc
    _ ≤ ((N:ℝ)^(1-k))^2 * (3*X * (8/k * (N:ℝ)^(k/4))^2) / ((N:ℝ)^(1-k/4))^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul hb
        (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl 2) (sq_nonneg _) (by positivity))
        (sq_nonneg _)) (sq_nonneg _)
    _ = 3*(8/k)^2*(X:ℝ)/(N:ℝ)^k := by
      have hi : ((N:ℝ)^(1-k))^2 * ((N:ℝ)^(k/4))^2 * (N:ℝ)^k = ((N:ℝ)^(1-k/4))^2 := by
        rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_mul_natCast hp.le,
          ← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,← Real.rpow_add hp]
        congr 1; push_cast;ring
      rw [div_eq_div_iff (by positivity) (by positivity),← hi]
      ring
    _ ≤ 3*(8/k)^2*(X:ℝ)/(X:ℝ)^(k/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = _ := by rw [Real.rpow_sub hx',Real.rpow_one,mul_div_assoc]

/-- A sufficient local supply of candidates can fail to give a moving-band
    pair on at most a power-saving set of targets. -/
theorem upgrade {c : ℝ} {q : ℕ} (hb : goodBlock q c) :
    ∃ d C : ℝ, 0 < d ∧ d < 1 ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ N, allowed X N →
      (((Icc X (2*X)).filter (fun n => bad n ∧ rich c q N n)).card:ℝ) ≤
        C*(X:ℝ)^(1-d) := by
  obtain ⟨k,hk,hk1,h⟩ := hb
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h (k/4) (by positivity))
  refine ⟨k/2,3*(8/k)^2,by positivity,by linarith,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M^2),eventually_ge_atTop (9:ℕ)] with X hx hx' N hn
  have ha : X ≤ N^2 := (show X ≤ 2*X by omega).trans hn.1
  have hmn := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hx.trans ha)
  have hn3 : 3 ≤ N := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (show 3^2 ≤ N^2 from hx'.trans ha)
  obtain ⟨u,hu,hf,hd⟩ := hM N hmn
  let w := smallCut (3*N) q
  let g := genuine (3*N) w
  have hgu : usable (3*N) w g :=
    ⟨genuine_bounds (Real.log_natCast_nonneg _) w,fun _ hh => (genuine_support hh).2.2⟩
  have hg (n : ℕ) : |g n| ≤ Real.log (3*N:ℕ) := by
    rw [abs_of_nonneg (hgu.1 n).1]
    exact (hgu.1 n).2
  refine le_trans ?_ (energy_saving hk hn3 (by omega : 1 ≤ X) ha)
  have hs : 0 < (N:ℝ)^(1-k/4) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  apply density_bound hs hu hf hg _ (filter_subset ..)
  intro n hn'
  obtain ⟨hi,hbad,hr⟩ := mem_filter.mp hn'
  exact hd n hbad.1 g hgu (covered_of_rich hr) (bad_missing hn hi hbad w)

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.PairModel
section
/- Interval version of the four-form presieve. Adapted from
   Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d of chth1z, Apache-2.0. -/
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology
namespace ChenMoving

theorem pair_comm (T : ℕ) (f g : ℕ → ℝ) : pairValue T f g = pairValue T g f := by
  unfold pairValue
  rw [← sum_range_reflect (f:=fun a => f a*g (T-a))]
  apply sum_congr rfl
  intro a ha
  have h : a ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self h,mul_comm]

theorem rough_spec {a H w : ℕ} (h : roughWeight (2*H) w a ≠ 0) :
    a ∈ Ioc H (2*H) ∧ Clean w a ∧ Clean w (a+2) := by
  rw [rough_on_block,onBlock,ind] at h
  split_ifs at h with hi hc
  · exact ⟨hi,hc⟩
  all_goals contradiction

theorem true_count {H N T w B : ℕ} (hl : N+2*H<T) (hu : T≤2*N+H) :
    pairValue T (onBlock N (genuine B w)) (roughWeight (2*H) w) =
      ((candidates H T w).card:ℝ)*Real.log B := by
  rw [pair_comm,← count_candidates]
  apply sum_congr rfl
  intro n _
  by_cases h : roughWeight (2*H) w n = 0
  · simp [h]
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (rough_spec h).1
  rw [onBlock,ite_eq_left (mem_Ioc.mpr ⟨by omega,by omega⟩ : T-n ∈ Ioc N (2*N))]

theorem prime_list (z : ℕ) : FareyBrun.primes z = z.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

private def restrictAt (R : (p : ℕ) → Finset (ZMod p)) (y p : ℕ) : Finset (ZMod p) :=
  if p≤y then R p else ∅

private theorem restrict_admissible (R : (p : ℕ) → Finset (ZMod p)) (y : ℕ)
    (hr : ∀ p,p.Prime → (R p).card≤4 ∧ localMass R p≤4/5) :
    ∀ p,p.Prime → ((restrictAt R y) p).card≤4 ∧ localMass (restrictAt R y) p≤4/5 := by
  intro p hp
  by_cases h : p≤y
  · simpa only [localMass,restrictAt,ite_eq_left h] using hr p hp
  · simp [restrictAt,h,localMass]; norm_num

private theorem restrict_density (R : (p : ℕ) → Finset (ZMod p)) {y z : ℕ} (h : y≤z) :
    (∏ p ∈ FareyBrun.primes z,(1-localMass (restrictAt R y) p))=density R y := by
  rw [prime_list]
  have hs : y.primesLE⊆z.primesLE := fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩
  have he := prod_subset (f:=fun p => (1-localMass (restrictAt R y) p)) hs (fun p hp hpy => by
    have h' : ¬p≤y := fun hh => hpy (Nat.mem_primesLE.mpr ⟨hh,Nat.prime_of_mem_primesLE hp⟩)
    simp [restrictAt,localMass,h'])
  rw [←he]
  exact prod_congr rfl (fun p hp => by simp [restrictAt,localMass,(Nat.mem_primesLE.mp hp).1])

private theorem restrict_sifted (R : (p : ℕ) → Finset (ZMod p)) {y z : ℕ} (h : y≤z) (lo hi : ℕ) :
    sifted (restrictAt R y) z lo hi=sifted R y lo hi := by
  unfold sifted
  apply filter_congr
  intro n _
  simp only [prime_list]
  constructor
  · intro hn p hp
    have hh := hn p (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩)
    simpa only [restrictAt,ite_eq_left (Nat.mem_primesLE.mp hp).1] using hh
  · intro hn p hp
    by_cases hh : p≤y
    · simpa only [restrictAt,ite_eq_left hh] using hn p (Nat.mem_primesLE.mpr ⟨hh,(Nat.mem_primesLE.mp hp).2⟩)
    · simp [restrictAt,hh]

/-- The central interval on the large summand may have length H, with
    H arbitrarily small relative to the large summand. -/
theorem cross_model :
    ∀ᶠ H : ℕ in atTop,∀ N T w : ℕ, w≤FareyBrun.cut H 131072 →
      N+2*H<T → T≤2*N+H → T % 6=4 →
      (H:ℝ)*density (forbidden T) w/4 ≤
        pairValue T (roughWeight (2*N) w) (roughWeight (2*H) w) := by
  filter_upwards [sifted_at_cut,eventually_ge_atTop (1:ℕ)] with H hH hp N T w hw hl hu hT
  rw [pair_comm]
  let V := sifted (forbidden T) w (H+1) (2*H)
  have h := hH (restrictAt (forbidden T) w) (restrict_admissible _ _ (admissible hT)) (H+1) (2*H)
    (by omega) (by omega)
  dsimp only at h
  rw [restrict_density _ hw,restrict_sifted _ hw,show 2*H-(H+1)+1=H by omega] at h
  have both (a : ℕ) (ha : a ∈ V) : roughWeight (2*H) w a = 1 ∧ roughWeight (2*N) w (T-a) = 1 := by
    obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp (mem_filter.mp ha).1
    have han : a≤T := by omega
    have residues (p : ℕ) (hp : p ∈ FareyBrun.primes w) :
        (a:ZMod p) ≠ 0 ∧ (a:ZMod p) ≠ -2 ∧ (a:ZMod p) ≠ (T:ZMod p) ∧
        (a:ZMod p) ≠ (T:ZMod p)+2 := by
      simpa only [forbidden,mem_insert,mem_singleton,not_or] using (mem_filter.mp ha).2 p hp
    constructor
    · apply ite_eq_left
      exact ⟨by omega,by omega,fun p hp => ⟨(residues p hp).1,(residues p hp).2.1⟩⟩
    · apply ite_eq_left
      refine ⟨by omega,by omega,?_⟩
      intro p hp
      rw [Nat.cast_sub han]
      constructor
      · intro he
        exact (residues p hp).2.2.1 (sub_eq_zero.mp he).symm
      · intro he
        apply (residues p hp).2.2.2
        linear_combination -he
  have sub : V ⊆ range (T+1) := fun a ha => mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp ha).1).2; omega)
  apply h.trans
  calc
    (V.card:ℝ) = ∑ a ∈ V, roughWeight (2*H) w a*roughWeight (2*N) w (T-a) := by
      trans ∑ _a ∈ V, (1:ℝ)
      · simp
      · apply sum_congr rfl
        intro a ha
        rw [(both a ha).1,(both a ha).2,one_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ =>
      mul_nonneg (rough_weight_bounds _ _ a).1 (rough_weight_bounds _ _ (T-a)).1)


end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ShortSizes
section
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology
namespace ChenMoving

theorem smaller {B H : ℕ} (h : B^4 ≤ H^7) (hH : 2≤H) : B<H^2 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
  apply lt_of_le_of_lt h
  rw [←pow_mul]
  exact Nat.pow_lt_pow_right (by omega : 1<H) (by decide)

theorem short_cut {q B H : ℕ} (h : B^4≤H^7) (hH : 2≤H) (ha : 0<rankAlpha q)
    (ha' : 2*rankAlpha q < 1/262144) : smallCut B q ≤ FareyBrun.cut H 131072 := by
  unfold smallCut powerFloor FareyBrun.cut
  apply Nat.floor_mono
  have h₁ : 1≤(H:ℝ) := Nat.one_le_cast.mpr (by omega)
  calc
    _ ≤ ((H:ℝ)^2)^(2*rankAlpha q) := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast (smaller h hH).le) (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_natCast_mul (Nat.cast_nonneg H)]
      apply Real.rpow_le_rpow_of_exponent_le h₁
      push_cast
      linarith only [ha']

theorem uniform_length {P : ℕ → Prop} (hp : ∀ᶠ H in atTop, P H) :
    ∀ᶠ N : ℕ in atTop, ∀ H, (3*N)^4≤H^7 → P H := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (x^7)] with N hN H h
  apply hx
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  have h₀ := Nat.le_self_pow (by decide : 4 ≠ 0) (3*N)
  exact (show x^7 ≤ (3*N)^4 by omega).trans h

theorem rel_floor {η ε : ℝ} (hη : 0<η) (he : 0<ε) :
    ∀ᶠ H : ℕ in atTop, ∀ T w : ℕ, T % 6=4 → w≤H →
      (H:ℝ)^(-η) ≤ ε*density (forbidden T) w := by
  obtain ⟨c,hc,hV⟩ := euler_subpower (half_pos hη)
  have ht := (tendsto_rpow_atTop (half_pos hη)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (1/(ε*c)),eventually_ge_atTop (2:ℕ)] with H hbig hH T w hT hw
  have hx : 0<(H:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hV (forbidden T) H w hH hw (admissible hT)
  rw [prime_list] at h
  change c*(H:ℝ)^(-(η/2))≤density (forbidden T) w at h
  change 1/(ε*c)≤(H:ℝ)^(η/2) at hbig
  have h₁ := (div_le_iff₀ (mul_pos he hc)).mp hbig
  apply le_trans _ (mul_le_mul_of_nonneg_left h he.le)
  calc
    _ ≤ (H:ℝ)^(-η)*((H:ℝ)^(η/2)*(ε*c)) := le_mul_of_one_le_right (by positivity) h₁
    _ = _ := by rw [←mul_assoc,←Real.rpow_add hx,show -η+η/2=-(η/2) by ring];ring

theorem short_square_density {ε : ℝ} (he : 0<ε) :
    ∀ᶠ H : ℕ in atTop, ∀ T w B z : ℕ, T % 6=4 → w≤H → H≤B → B^4≤H^7 →
      (B:ℝ)^(1/16:ℝ)≤z →
      ((H/z+B.sqrt:ℕ):ℝ) ≤ ε*(H:ℝ)*density (forbidden T) w := by
  filter_upwards [rel_floor (by norm_num : (0:ℝ)<1/16) (half_pos he),eventually_ge_atTop (2:ℕ)]
    with H h hH T w B z hT hw hB hBH hz
  have hx : 0<(H:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : 1≤(H:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hz' := (Real.rpow_le_rpow hx.le (Nat.cast_le.mpr hB) (by norm_num : (0:ℝ)≤1/16)).trans hz
  have hS : (B.sqrt:ℝ)≤(H:ℝ)^(7/8:ℝ) := by
    have hpow : B.sqrt^8 ≤ H^7 := by
      rw [show 8=2*4 by decide,pow_mul,sq]
      exact (Nat.pow_le_pow_left (Nat.sqrt_le B) _).trans hBH
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by positivity)
    rw [←Real.rpow_mul_natCast hx.le]
    norm_num
    exact_mod_cast hpow
  have hcost := (Nat.cast_div_le (α:=ℝ) (m:=H) (n:=z)).trans (div_le_div_of_nonneg_left hx.le
    (Real.rpow_pos_of_pos hx _) hz')
  have h₀ : (H:ℝ)^(7/8:ℝ)≤(H:ℝ)/(H:ℝ)^(1/16:ℝ) := by
    exact (Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (7/8:ℝ)≤1-1/16)).trans_eq
      (by rw [Real.rpow_sub hx,Real.rpow_one])
  rw [Nat.cast_add]
  apply (add_le_add hcost (hS.trans h₀)).trans
  have hh := mul_le_mul_of_nonneg_left (h T w hT hw) hx.le
  rw [Real.rpow_neg hx.le,←div_eq_mul_inv] at hh
  linarith only [hh]

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LargeMargin
section
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology
namespace ChenMoving

def many (a : ℝ) (H T w : ℕ) :=
  a / 8 * H * density (forbidden T) w ≤ ((candidates H T w).card:ℝ)

/-- The positive margin after localizing the error budget to one short interval.
    There are no losses depending on the ratio of the two scales. -/
theorem large_margin {N B T H w z b K D : ℕ} (C C₀ G a δ α m : ℝ)
    (hB : 2*N+2≤B) (hl : N+2*H<T) (hu : T≤2*N+H) (hz : 0<z) (hL : 0≤Real.log B) (hC : 0≤C)
    (hG : 1≤G) (ha : 0≤a) (ha' : a≤1) (hδ : 0≤δ)
    (hM : a*Real.log B ≤ m) (hV : 0≤density (forbidden T) w)
    (hS : (∑ n ∈ strip H (T-2*H) T w,errorWeight w b K δ n)≤C₀*(H:ℝ)*density (forbidden T) w*((δ+18/(2:ℝ)^K)/α^D))
    (hQ : ((H/z+B.sqrt:ℕ):ℝ)≤a^2/(256*(G+1))*(H:ℝ)*density (forbidden T) w)
    (hsmall : G*(16*C^3)*C₀*((δ+18/(2:ℝ)^K)/α^D)≤a^2/256)
    (hmod : (H:ℝ)*density (forbidden T) w/4 ≤ pairValue T (roughWeight (2*N) w) (roughWeight (2*H) w))
    (u : ℕ → ℝ)
    (hlower : ∀ n, m*roughWeight (2*N) w n + u n - onBlock N (debit B z w b K C δ) n ≤
      onBlock N (genuine B w) n) (hpoor : ¬many a H T w) :
    a/16*Real.log B*H*density (forbidden T) w ≤ |pairValue T u (roughWeight (2*H) w)| := by
  let L := Real.log B
  let V := density (forbidden T) w
  let S := ∑ n ∈ strip H (T-2*H) T w,errorWeight w b K δ n
  let E := (δ+18/(2:ℝ)^K)/α^D
  let g := roughWeight (2*H) w
  let v := onBlock N (debit B z w b K C δ)
  have hg : ∀ n,0≤g n ∧ g n≤G := fun n => ⟨(rough_weight_bounds _ _ n).1,
    (rough_weight_bounds _ _ n).2.trans hG⟩
  have hint (n : ℕ) (hn : n ∈ range (T+1)) (hg' : g (T-n) ≠ 0) : T-2*H≤n ∧ n≤T-2*H+H := by
    have := mem_Ioc.mp (rough_spec hg').1
    omega
  have hd : pairValue T v g ≤ G*(16*C^3*L*S+L*(H/z+B.sqrt:ℕ)) :=
    debit_short N B T z w b K H (T-2*H) C δ G g hint hB hz hC hδ hL hg (fun _ hh => (rough_spec hh).2)
  have hb : 0≤L*(H:ℝ)*V := mul_nonneg (mul_nonneg hL (Nat.cast_nonneg H)) hV
  have hser : G*(16*C^3*L*S)≤(a^2/256)*(L*(H:ℝ)*V) := by
    calc
      _ ≤ G*(16*C^3*L*(C₀*(H:ℝ)*V*E)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hS (mul_nonneg (by positivity) hL)) (zero_le_one.trans hG)
      _ = (G*(16*C^3)*C₀*E)*(L*(H:ℝ)*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hb
  have hfrac : G*(a^2/(256*(G+1)))≤a^2/256 := by
    have hpos : 0<G+1 := by linarith only [hG]
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg a]
  have hsq : G*(L*((H/z+B.sqrt:ℕ):ℝ))≤(a^2/256)*(L*(H:ℝ)*V) := by
    calc
      _ ≤ G*(L*(a^2/(256*(G+1))*(H:ℝ)*V)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hQ hL) (zero_le_one.trans hG)
      _ = (G*(a^2/(256*(G+1))))*(L*(H:ℝ)*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfrac hb
  have hm := mul_le_mul hM hmod (div_nonneg (mul_nonneg (Nat.cast_nonneg H) hV) (by norm_num))
    ((mul_nonneg ha hL).trans hM)
  have he : m * pairValue T (roughWeight (2*N) w) g + pairValue T u g - pairValue T v g ≤
      pairValue T (onBlock N (genuine B w)) g := by
    rw [pairValue,pairValue,pairValue,pairValue,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro n _
    rw [←mul_assoc,←add_mul,←sub_mul]
    exact mul_le_mul_of_nonneg_right (hlower n) (hg _).1
  rw [true_count hl hu] at he
  rw [mul_add] at hd
  have hf := mul_le_mul_of_nonneg_right (le_of_not_ge hpoor) hL
  have ha₂ := mul_le_mul_of_nonneg_right (show a^2≤a by nlinarith only [ha,ha']) hb
  change a/16*L*H*V ≤ |pairValue T u g|
  apply le_trans _ (neg_le_abs _)
  dsimp only [L,V,g] at *
  linarith only [hd,hser,hsq,hm,he,hf,ha₂,mul_nonneg ha hb]

end ChenMoving
end
end
