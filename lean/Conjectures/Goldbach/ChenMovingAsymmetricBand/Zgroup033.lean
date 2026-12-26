import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup031
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup032
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup029

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APDistribution
section
/- The conversion of the character increment follows WindowGrhRational.rational_error
   in the verified WindowPowerException by zhu-chen. -/
noncomputable section
open ChenMoving.Interval
open Finset Filter ArithmeticFunction WindowGrhArithmetic WindowGrhClasses WindowGrhBound
open scoped Classical
namespace ChenMoving.AP

theorem inc_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (y H : ℕ) :
    fixedInc χ H y = excess χ y H := by
  have split : range (y+H+1) = range (y+1) ∪ interval y H := by
    ext n; simp only [interval,mem_range,mem_union,mem_Ioc]; omega
  have dis : Disjoint (range (y+1)) (interval y H) := by
    apply disjoint_left.mpr; intro n hn ht; have := mem_range.mp hn; have := (mem_Ioc.mp ht).1; omega
  rw [fixedInc,centered,centered,sharp_range,sharp_range,←Nat.cast_add,Nat.floor_natCast,Nat.floor_natCast,split,sum_union dis,excess]
  by_cases e : χ=1 <;> simp only [e,↓reduceIte,Complex.ofReal_natCast,Complex.ofReal_add,Nat.cast_add] <;> abel

theorem variance {X H Y q : ℕ} {u : ℝ} (hu : 0<u) (h : sizes X H)
    (hx : 2200000000000000000≤X) (hy : X≤2*Y) (hy' : Y≤X)
    (hq : 0<q) (hq' : q≤X) (χ : DirichletCharacter ℂ q) :
    (∑ y ∈ Ico Y (2*Y), ‖excess χ y H‖^2) ≤
      (1080*classConst*(Real.log 48+4+1/(u/4))^4)*(X:ℝ)*H*(X:ℝ)^u := by
  have : NeZero q := ⟨hq.ne'⟩
  simp_rw [←inc_eq]
  refine (discrete_variance riemannHypothesis LFunction_ne_zero_of_half_lt_re
    LFunction_eq_zero_re χ (by omega) (by omega) h.1 (small_ratio h hy)).trans ?_
  have ha := absorb (X:=X) (Y:=Y) (by omega) (by omega) hy' hu
  have hpos : 0≤classConst := by unfold classConst spectralConst; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hy') (by positivity : 0≤1080*classConst)) (Nat.cast_nonneg H))
    ha (by positivity) (by positivity)).trans_eq ?_
  ring

/-- A common exceptional set for every unit residue and all moduli up to
X^(1/3−4u), at the exact scale needed for the moving asymmetric band. -/
theorem distribution {u : ℝ} (hu : 0<u) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, (Q:ℝ)≤(X:ℝ)^(1/3-4*u) →
      ((exceptional X (scale X) Q u).card:ℝ) ≤ C*(X:ℝ)^(1-5*u) := by
  have hc : 0<classConst := by unfold classConst spectralConst; positivity
  have hd : 0<Real.log 48 := Real.log_pos (by norm_num)
  let C := 1080*classConst*(Real.log 48+4+1/(u/4))^4
  have hp : 0<C := by unfold C; positivity
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [scale_sizes,eventually_ge_atTop (2200000000000000000:ℕ)] with X hs hx Q hQ
  have hle : Q≤X := Nat.cast_le.mp (hQ.trans
    ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤X))
      (by linarith : 1/3-4*u≤1)).trans_eq (Real.rpow_one _)))
  exact transfer (by omega) hs hp.le hQ (fun _ hy hy' _ hq hq' =>
    variance hu hs hx hy hy' hq (hq'.trans hle))

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APLower
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

open ArithmeticFunction RoughModel

def rate (r : ℝ) := amplitude*r^2/1600
def area (T H z : ℕ) := (H:ℝ)*density (forbidden T) z

theorem area_nonneg {T : ℕ} (hT : T % 6=4) (H z : ℕ) : 0≤area T H z :=
  mul_nonneg (Nat.cast_nonneg _) (ChenMoving.density_nonneg _ _ (fun p hp => (ChenMoving.admissible hT p hp).2))

theorem rate_pos {r : ℝ} (hr : 0<r) : 0<rate r :=
  div_pos (mul_pos amplitude_pos (sq_pos_of_pos hr)) (by norm_num)

theorem log_bounds {X : ℕ} (hx : 16≤X) : 1 ≤ Real.log (3*X:ℕ) ∧
    Real.log (3*X:ℕ) ≤ 2*Real.log X := by
  have h := Real.log_le_log (show (0:ℝ)<2^2 by norm_num)
    (show (2:ℝ)^2 ≤ (3*X:ℕ) by exact_mod_cast (show 2^2 ≤ 3*X by omega))
  have ht := Real.log_le_log (show (0:ℝ)<(3*X:ℕ) by positivity)
    (show ((3*X:ℕ):ℝ) ≤ (X:ℝ)^2 by exact_mod_cast (show 3*X≤X^2 by nlinarith))
  rw [Real.log_pow,Nat.cast_ofNat] at h ht
  exact ⟨by linarith only [h,Real.log_two_gt_d9],ht⟩

theorem cost_ratio {X H D z : ℕ} {r : ℝ} (hr : 0<r)
    (hl : level_ok X D) (hc : cut_ok X H D z r) :
    amplitude*r ≤ unitCost D z := by
  have hd := hl.size
  have hh := Real.log_pos (show (1:ℝ)<D by exact_mod_cast hd)
  have hlog := Real.log_le_log (show 0<(D:ℝ) by positivity) (Nat.cast_le.mpr hl.top)
  rw [unitCost,le_div_iff₀ hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlog hr.le).trans hc.ratio) amplitude_pos.le

theorem sieve_main {X H D z T : ℕ} {r : ℝ} (hr : 0<r) (hT : T % 6=4)
    (hl : level_ok X D) (hc : cut_ok X H D z r) :
    16*rate r * area T H z * Real.log (3*X:ℕ) ≤
      H * (unitCost D z/50) * volume z (omitted T) := by
  have hp := amplitude_pos
  have hU := unitCost_pos hc.pos hc.floor
  have hd := ChenMoving.density_nonneg _ z (fun p hp => (ChenMoving.admissible hT p hp).2)
  have h₁ := cost_ratio hr hl hc
  have h₂ := volume_lower hT z
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add] at h₂
  have h₃ : r/2 * Real.log (3*X:ℕ) ≤ Real.log (z+1:ℕ) := by
    linarith only [mul_le_mul_of_nonneg_left (log_bounds hl.big).2 hr.le, hc.ratio]
  have h₄ := (mul_le_mul_of_nonneg_left h₃ hd).trans h₂
  have h₅ := Real.log_natCast_nonneg (3*X)
  unfold area rate
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁
    (show (0:ℝ)≤50 by norm_num)) (Nat.cast_nonneg H)) h₄ (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem sift_lower {r : ℝ} (hr : 0<r) :
    ∀ᶠ X : ℕ in atTop, ∀ H z T : ℕ, region X H → level_ok X (limit X) →
      cut_ok X H (limit X) z r → band_ok z → product_ok z → T % 6=4 →
      allError (reach X z) (start T H) H ≤ (H:ℝ)*(X:ℝ)^(-gap) →
      15*rate r * area T H z * Real.log (3*X:ℕ) ≤
      ∑ n ∈ sift z (limit X) (start T H) H T, vonMangoldt n := by
  have hε := rate_pos hr
  filter_upwards [rel_floor (by unfold gap; norm_num : (0:ℝ)<gap/2)
    (by positivity : 0<rate r/20)] with X hx H z T hreg hl hc hb hp hT hE
  have h₀ := hl.big
  have h₁ := hreg.2.1
  have h₂ := hc.size
  have hcost := cost_le (by omega : 1≤X) hc.pos hc.small hE
  have hloss : expense z (reach X z) (start T H) H ≤ rate r * area T H z := by
    apply hcost.trans
    unfold area
    linarith only [mul_le_mul_of_nonneg_left (hx T z hT (by omega)) (Nat.cast_nonneg H)]
  have hh := hloss.trans (le_mul_of_one_le_right (mul_nonneg hε.le (area_nonneg hT _ _))
    (log_bounds hl.big).1)
  apply le_trans _ (sieve hc.pos hc.floor hb hp (le_refl (reach X z)) hT _ H)
  linarith only [hh,sieve_main hr hT hl hc]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APDiscard
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.AP

open ArithmeticFunction

theorem nonprime {B : ℕ} (hb : 1≤B) (S : Finset ℕ) (h : ∀ n∈S, 0<n ∧ n≤B) :
    (∑ n∈S with ¬n.Prime,vonMangoldt n) ≤ 4*(B.sqrt:ℝ)*Real.log B := by
  have h₀ : 1≤B.sqrt := Nat.le_sqrt.mpr (by simpa using hb)
  have h₁ : Real.sqrt B ≤ 2*(B.sqrt:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (Nat.lt_succ_sqrt B).le.trans (show B.sqrt.succ * B.sqrt.succ≤(2*B.sqrt)^2 by nlinarith)
  have h₂ := Chebyshev.psi_sub_theta_le (x:=(B:ℝ)) (Nat.one_le_cast.mpr hb)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at h₂
  apply le_trans _ (h₂.trans (show 2*Real.sqrt B*Real.log B ≤ 4*(B.sqrt:ℝ)*Real.log B from
    mul_le_mul_of_nonneg_right (by linarith only [h₁]) (Real.log_natCast_nonneg B)))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (fun n hn => mem_Ioc.mpr (h n hn)))
    (fun _ _ _ => vonMangoldt_nonneg)

theorem prime_only {B : ℕ} (S : Finset ℕ) (h : ∀ n∈S, n.Prime ∧ n≤B) :
    (∑ n∈S,vonMangoldt n) ≤ (S.card:ℝ)*Real.log B := by
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,he⟩ := h n hn
  rw [vonMangoldt_apply_prime hp]
  exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr he)

def siftedPrimes (S : Finset ℕ) :=
  (S.filter Nat.Prime).filter fun n => Squarefree (n+2)

theorem strip {B H y b : ℕ} (hb : 1≤B) (hc : 0<b) (S : Finset ℕ)
    (h : ∀ n∈S, y<n ∧ n≤y+H ∧ n+2≤B) (hf : ∀ n∈S, n.Prime → Rough b (n+2)) :
    (∑ n∈S,vonMangoldt n) ≤
      ((siftedPrimes S).card + 5*((H/b+B.sqrt:ℕ):ℝ)) * Real.log B := by
  have hh : ∀ n∈S, 0<n ∧ n≤B := fun n hn => by obtain ⟨h₁,_,h₂⟩ := h n hn;omega
  have hh' : ∀ n∈S.filter Nat.Prime,n.Prime ∧ n≤B :=
    fun n hn => ⟨(mem_filter.mp hn).2,(hh n (mem_filter.mp hn).1).2⟩
  have hsq := short_square_loss (Z:=y) (H:=H) (B:=B) hc (S.filter Nat.Prime)
    (fun n hn => by obtain ⟨h₁,h₂,_⟩ := h n (mem_filter.mp hn).1; omega)
    (fun n hn => (h n (mem_filter.mp hn).1).2.2)
  have hcard : (((S.filter Nat.Prime).filter fun n => ¬Squarefree (n+2)).card:ℝ) ≤
      ((H/b+B.sqrt:ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) hsq
    intro n hn
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,hf n (mem_filter.mp hn).1 (mem_filter.mp hn).2,hs⟩
  have hp := prime_only (siftedPrimes S) (B:=B) (fun n hn => hh' n (mem_filter.mp hn).1)
  have hq := (prime_only ((S.filter Nat.Prime).filter fun n => ¬Squarefree (n+2)) (B:=B)
    (fun n hn => hh' n (mem_filter.mp hn).1)).trans (mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg B))
  have he : (B.sqrt:ℝ) ≤ ((H/b+B.sqrt:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_left ..)
  rw [←sum_filter_add_sum_filter_not S Nat.Prime,
    ←sum_filter_add_sum_filter_not (S.filter Nat.Prime) (fun n => Squarefree (n+2))]
  unfold siftedPrimes at hp ⊢
  linarith only [hp,hq,nonprime hb S hh,mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg B)]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SwStrip
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Sw
open ChenMoving.AP

open ArithmeticFunction

theorem strip_fee {B H y b : ℕ} (hb : 1≤B) (hc : 0<b) (S : Finset ℕ)
    (h : ∀ n∈S, y<n ∧ n≤y+H ∧ n+2≤B) (hf : ∀ n∈S, n.Prime → Rough b (n+2))
    (w : ℕ → ℝ) (hw : ∀ n, 0≤w n ∧ w n≤1) :
    (∑ n∈S,vonMangoldt n * w n) ≤
      ((∑ n∈siftedPrimes S,w n) + 5*((H/b+B.sqrt:ℕ):ℝ)) * Real.log B := by
  have hh : ∀ n∈S, 0<n ∧ n≤B := fun n hn => by obtain ⟨h₁,_,h₂⟩ := h n hn;omega
  have hh' : ∀ n∈S.filter Nat.Prime,n.Prime ∧ n≤B :=
    fun n hn => ⟨(mem_filter.mp hn).2,(hh n (mem_filter.mp hn).1).2⟩
  have hsq := short_square_loss (Z:=y) (H:=H) (B:=B) hc (S.filter Nat.Prime)
    (fun n hn => by obtain ⟨h₁,h₂,_⟩ := h n (mem_filter.mp hn).1; omega)
    (fun n hn => (h n (mem_filter.mp hn).1).2.2)
  have hcard : (((S.filter Nat.Prime).filter fun n => ¬Squarefree (n+2)).card:ℝ) ≤
      ((H/b+B.sqrt:ℕ):ℝ) := by
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) hsq
    intro n hn
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,hf n (mem_filter.mp hn).1 (mem_filter.mp hn).2,hs⟩
  have hu (s : Finset ℕ) : ∑ n∈s,vonMangoldt n*w n ≤ ∑ n∈s,vonMangoldt n :=
    sum_le_sum (fun n _ => mul_le_of_le_one_right vonMangoldt_nonneg (hw n).2)
  have hp : ∑ n∈siftedPrimes S,vonMangoldt n * w n ≤ (∑ n∈siftedPrimes S,w n)*Real.log B := by
    rw [sum_mul]
    apply sum_le_sum
    intro n hn
    obtain ⟨hpr,hle⟩ := hh' n (mem_filter.mp hn).1
    rw [vonMangoldt_apply_prime hpr,mul_comm (w n)]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hpr.pos) (Nat.cast_le.mpr hle))
      (hw n).1
  have hq := (hu _).trans ((prime_only ((S.filter Nat.Prime).filter fun n => ¬Squarefree (n+2)) (B:=B)
    (fun n hn => hh' n (mem_filter.mp hn).1)).trans (mul_le_mul_of_nonneg_right hcard (Real.log_natCast_nonneg B)))
  have he : (B.sqrt:ℝ) ≤ ((H/b+B.sqrt:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_add_left ..)
  rw [←sum_filter_add_sum_filter_not S Nat.Prime,
    ←sum_filter_add_sum_filter_not (S.filter Nat.Prime) (fun n => Squarefree (n+2))]
  unfold siftedPrimes at hp ⊢
  linarith only [hp,hq,(hu _).trans (nonprime hb S hh),mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg B)]
end ChenMoving.Sw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwCount
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open ArithmeticFunction BrunCut RoughModel

def loss (B D z T H : ℕ) := ∑ m∈eligible z T D (start T H+2) H,(triples B D H).coeff m

theorem scores {X D z T H : ℕ} (h : Params D z) (hr : region X H)
    (hw : z≤H) (ht : T∈Icc X (2*X)) (hd : 2*D≤X) (hB : 3*X<(base D).stop*(pivot D)^3) :
    (∑ n∈siftedPrimes (filtered D z T H),score D z n) ≤
      ((ChenMoving.candidates H T z).card:ℝ) + loss (3*X) D z T H / 4 := by
  let S := siftedPrimes (filtered D z T H)
  have mem (n) (hn : n∈S) : n∈filtered D z T H ∧ n.Prime ∧ Squarefree (n+2) := by
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2,hs⟩
  have spec (n) (hn : n∈S) := filtered_spec hr hw ht hd (mem n hn).1
  have hscore (n) (hn : n∈S) : score D z n ≤ (if IsChen n then 1 else 0) +
      (triples (3*X) D H).coeff (n+2)/4 := by
    obtain ⟨h₁,_,hz,hh,_,_,hc,hf⟩ := spec n hn
    obtain ⟨_,hp,hs⟩ := mem n hn
    exact score_charge H h hB h₁.2.2 (clean_factors hp hz hh hc).2.1 hf hs hp
  apply (sum_le_sum hscore).trans
  rw [sum_add_distrib,←sum_div]
  apply add_le_add
  · rw [sum_boole]
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun n => T-n) ?_ ?_
    · intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨_,h₃,hz,hh,_,hI,hc,_⟩ := spec n hn
      obtain ⟨ha,hb,hd'⟩ := clean_factors (mem n hn).2.1 hz hh hc
      refine mem_filter.mpr ⟨mem_range.mpr (by simp only;omega),hI,hd',?_⟩
      rw [Nat.sub_sub_self hh]
      exact ⟨h₃,hp,ha,hb⟩
    · intro a ha b hb he
      have h₁ := (spec a (mem_filter.mp ha).1).2.2.2.1
      have h₂ := (spec b (mem_filter.mp hb).1).2.2.2.1
      simp only at he
      omega
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hi : Set.InjOn (fun n : ℕ => n+2) S := fun _ _ _ _ he => Nat.add_right_cancel he
  rw [←sum_image (f:=(triples (3*X) D H).coeff) hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => triple_nonneg ..)
  intro m hm
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  obtain ⟨h₁,_,hz,hh,hD,_,hc,_⟩ := spec n hn
  have hp := (mem n hn).2.1
  obtain ⟨ha,hb,hc',hd'⟩ := clean_factors hp hz hh hc
  apply mem_filter.mpr
  rw [Nat.add_sub_cancel]
  exact ⟨mem_Ioc.mpr (by omega),shifted_clean hh ha hb hc' hd',hp,hD⟩

theorem collect {X D z T H : ℕ} (h : Params D z) (hr : region X H)
    (hw : z≤H) (ht : T∈Icc X (2*X)) (hd : 2*D≤X) (hB : 3*X<(base D).stop*(pivot D)^3) :
    (∑ n ∈ Sw.candidates z (start T H) H T, vonMangoldt n * score D z n) ≤
      ((ChenMoving.candidates H T z).card + loss (3*X) D z T H / 4 +
        5*((H/((base D).stop-1)+(3*X).sqrt:ℕ):ℝ)) * Real.log (3*X:ℕ) := by
  let S := filtered D z T H
  let b := (base D).stop-1
  have hh := h.pos
  have hb := h.floor
  have hp : 0<b := by unfold b;omega
  have hX := hr.2.1
  have hH := hr.1
  have spec (n) (hn : n∈S) := filtered_spec hr hw ht hd hn
  have hrough : ∀ n∈S,n.Prime → Rough b (n+2) := by
    intro n hn hn' p hpf
    obtain ⟨_,_,hz,hh,_,_,hc,hpass⟩ := spec n hn
    have := (score_factor h.two (clean_factors hn' hz hh hc).2.1 hpass p hpf).1
    unfold b; omega
  apply le_trans (b:=∑ n∈S,vonMangoldt n * score D z n)
  · apply le_of_eq
    apply (sum_subset (filter_subset _ _) ?_).symm
    intro n hn hn'
    have hz : score D z n=0 :=
      le_antisymm (le_of_not_gt fun h => hn' (mem_filter.mpr ⟨hn,h⟩)) (score_nonneg ..)
    exact mul_eq_zero_of_right _ hz
  apply (strip_fee (by omega : 1≤3*X) hp S (y:=start T H) (H:=H)
    (fun n hn => (spec n hn).1) hrough (score D z) (fun n => ⟨score_nonneg ..,score_cap ..⟩)).trans
  exact mul_le_mul_of_nonneg_right (add_le_add (scores h hr hw ht hd hB) le_rfl)
    (Real.log_natCast_nonneg _)

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwPrime
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open ArithmeticFunction

def cushion (D z : ℕ) := coefficients (base D) true z

def direct (D z T n : ℕ) :=
  let v := indicator (omitted T) n
  profile D (mix D z) n * hi z v - profile D (cushion D z) n * hi z v +
    profile D (cushion D z) n * lo z v

def center (D z T H : ℕ) :=
  let v := mass (omitted T)
  H * realMean D (mix D z) * hi z v - H * realMean D (cushion D z) * hi z v +
    H * realMean D (cushion D z) * lo z v

def primeError (D z T H : ℕ) :=
  center D z T H - ∑ n∈interval (start T H) H,direct D z T n

theorem prime_control {D z T Q : ℕ} (h : Params D z) (hT : T % 6=4)
    (hq : bank z*D≤Q) (H : ℕ) :
    primeError D z T H ≤ expense z Q (start T H) H := by
  have hr := omitted_ok hT z
  have he := approximations h.pos hr (mix_bounded h) hq (start T H) H
  have hu := approximations h.pos hr (show bounded z D (cushion D z) 2 from
    coeff_bounded (base D) true z (by norm_num)) hq (start T H) H
  unfold primeError center direct expense
  dsimp only
  rw [sum_add_distrib,sum_sub_distrib]
  linarith only [(abs_le.mp he.1).1,(abs_le.mp hu.1).2,hu.2]

theorem center_low {D z T : ℕ} (h : Params D z) (hs : Sharp z) (hm : slack D z)
    (hT : T % 6=4) (H : ℕ) :
    H * (1904/10000 * unitCost D z) * volume z (omitted T) ≤ center D z T H := by
  have hp := unitCost_pos h.pos h.cube
  unfold slack at hm
  have hl : 0≤realMean D (mix D z) := by linarith only [hm,hp]
  have hu : realMean D (cushion D z) ≤ 135/100 * unitCost D z := by
    rw [show realMean D (cushion D z) = (base D).mean true z from coeff_mean _ _ h.pos]
    exact hs.upper _ h
  have hr := omitted_ok hT z
  apply le_trans _ (main_bound h.pos hr (mul_nonneg (Nat.cast_nonneg H) hl)
    (mul_nonneg (Nat.cast_nonneg H) (by positivity)) (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg H)))
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg H)])
    (model h.pos hr).1

theorem direct_low {D z T : ℕ} (h : Params D z) (hs : Sharp z) (hm : slack D z)
    (hT : T % 6=4) (H : ℕ) :
    H * (1904/10000 * unitCost D z) * volume z (omitted T) - primeError D z T H ≤
      ∑ n ∈ Sw.candidates z (start T H) H T,vonMangoldt n * score D z n := by
  apply le_trans (b:=∑ n∈interval (start T H) H,direct D z T n)
  · unfold primeError
    linarith only [center_low h hs hm hT H]
  rw [Sw.candidates,sum_filter]
  apply sum_le_sum
  intro n _
  obtain ⟨h₀,h₁,h₂⟩ := score_bounds h n
  obtain ⟨ha,hb⟩ := indicator_bounds h.pos (omitted T) n
  have hh := sandwich (by split <;> norm_num) ha hb h₁ h₂ h₀
  have he := mul_le_mul_of_nonneg_left hh (vonMangoldt_nonneg (n:=n))
  unfold direct cushion profile hi lo
  split_ifs at he ⊢ <;> linarith only [he]
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwShift
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

def crossed (v : Weight) (D z T m : ℕ) :=
  curve v D (coefficients (row D) true z) m * hi z (indicator (shifted T) m)

def switchedCenter (v : Weight) (D z T y : ℕ) :=
  (v.model y * (row D).mean true z) * hi z (mass (omitted T))

def productError (v : Weight) (D z T y H : ℕ) :=
  (∑ m∈interval y H,crossed v D z T m) - switchedCenter v D z T y

def penalty (B D z T H : ℕ) := primeError D z T H +
  productError (triples B D H) D z T (start T H+2) H / 4 * Real.log B

theorem product_control (v : Weight) {D z T Q : ℕ} (hz : 2≤z) (hT : T % 6=4)
    (hq : bank z*D≤Q) (y H : ℕ) :
    productError v D z T y H ≤ expansion v 1 (bank z) Q y H := by
  have hr := shifted_ok hT z
  have h := Sw.box_estimate v (shifted T) (parts z) (evenCut z) (coeff_bounded (row D) true z (le_refl 1)) hq
    (parts_prime z) (parts_disjoint hz) hr.1 (bank_support hz (evenCut z) (fun j => Nat.le_succ _)) y H
  rw [shifted_mass,coeff_mean _ _ hz] at h
  exact (abs_le.mp h).2

theorem crossed_cap (v : Weight) {z D T y H : ℕ} (h : Params D z)
    (hy : 3≤y) (hv : ∀ n,0≤v.coeff n) :
    (∑ m∈eligible z T D y H,v.coeff m) ≤ switchedCenter v D z T y + productError v D z T y H := by
  let r := row D
  let w := coefficients r true z
  have hd := h.two
  have hs := row_size D (by omega)
  rw [productError,add_sub_cancel,eligible,sum_filter]
  apply sum_le_sum
  intro m hmem
  have hy' := (mem_Ioc.mp hmem).1
  have hu := down_row r h.pos hd hs (m:=m) (by omega)
  have hv' := (indicator_bounds h.pos (shifted T) m).2
  have hn : 0≤down D w m := le_trans (by unfold ind; split <;> norm_num) hu
  have hn' : 0≤hi z (indicator (shifted T) m) := le_trans (by split <;> norm_num) hv'
  have hc := hv m
  change _ ≤ curve v D w m * _
  unfold curve
  split
  · next he =>
    have hh : (m-2).Coprime (r.modulus z) := by
      apply r.coprime_of_factors (by omega)
      intro p hp
      have hr' := he.2.1
      have hp := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hr').mp (Nat.dvd_of_mem_primeFactors hp)
      exact Or.inr (hp.symm ▸ hs.trans he.2.2.le)
    rw [ind,ite_eq_left hh.symm] at hu
    rw [ite_eq_left he.1] at hv'
    exact (le_mul_of_one_le_right hc hu).trans (le_mul_of_one_le_right (mul_nonneg hc hn) hv')
  · exact mul_nonneg (mul_nonneg hc hn) hn'
end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwCost
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

open FareyBrun

def epsilon : ℝ := 1/20000
def height (X : ℕ) := powerFloor X (1249/2500)
def radius (X z : ℕ) := bank z * height X

theorem radius_le {X z : ℕ} (hx : 1≤X) (hz : (z:ℝ) ≤ (X:ℝ)^tiny) :
    (radius X z:ℝ) ≤ (X:ℝ)^(9997/20000-4*epsilon) := by
  have h₀ : (0:ℝ)<X := Nat.cast_pos.mpr hx
  rw [radius,bank,Nat.cast_mul,Nat.cast_pow]
  have hd : (height X:ℝ) ≤ (X:ℝ)^(1249/2500:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ ((X:ℝ)^tiny)^(8*(128+2):ℕ) * (X:ℝ)^(1249/2500:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hz _) hd (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast h₀.le,←Real.rpow_add h₀]
      apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx)
      norm_num [tiny,epsilon]

theorem scale_loss {X z : ℕ} (hx : 1≤X) (hsmall : (z:ℝ) ≤ (X:ℝ)^tiny) :
    (z:ℝ)*(bank z:ℝ)*(bank z:ℝ)*(X:ℝ)^(-epsilon) ≤ (X:ℝ)^(-(epsilon/2)) := by
  have hp : (0:ℝ)<X := Nat.cast_pos.mpr hx
  unfold bank
  rw [Nat.cast_pow]
  let U := (X:ℝ)^tiny
  have hl : (z:ℝ)^(8*(128+2):ℕ) ≤ U^(8*(128+2):ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hsmall _
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul hsmall hl (by positivity) (by positivity)) hl (by positivity) (by unfold U; positivity))
    (by positivity))
  unfold U
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_add hp,←Real.rpow_add hp,←Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx)
  norm_num [tiny,epsilon]

theorem prime_loss {X z Q y H : ℕ} (hx : 1≤X) (hz : 2≤z)
    (hsmall : (z:ℝ) ≤ (X:ℝ)^tiny) (he : allError Q y H ≤ (H:ℝ)*(X:ℝ)^(-epsilon)) :
    expense z Q y H ≤ 20*(H:ℝ)*(X:ℝ)^(-(epsilon/2)) := by
  have hp : (0:ℝ)<X := Nat.cast_pos.mpr hx
  have hh : 0≤allError Q y H := allError_nonneg ..
  have hm := scale_loss hx hsmall
  unfold expense unrollError
  calc
    _ ≤ 10*(z:ℝ)*(2*(bank z:ℝ)*(bank z:ℝ)*((H:ℝ)*(X:ℝ)^(-epsilon))) :=
      mul_le_mul (cell_cost hz) (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg H)]

theorem product_loss (v : Weight) {X z Q y H : ℕ} (hx : 1≤X) (hz : 2≤z)
    (hsmall : (z:ℝ) ≤ (X:ℝ)^tiny) (he : budget v Q y H ≤ (H:ℝ)*(X:ℝ)^(-epsilon)) :
    expansion v 1 (bank z) Q y H ≤ (H:ℝ)*(X:ℝ)^(-(epsilon/2)) := by
  have hm := scale_loss hx hsmall
  have hz' : (1:ℝ)≤z := Nat.one_le_cast.mpr (by omega)
  unfold expansion
  calc
    _ ≤ 1*(bank z:ℝ)*(bank z:ℝ)*((H:ℝ)*(X:ℝ)^(-epsilon)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (z:ℝ)*(bank z:ℝ)*(bank z:ℝ)*((H:ℝ)*(X:ℝ)^(-epsilon)) := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg H)]

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwLevel
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

def Level (X D : ℕ) : Prop :=
  level_ok X D ∧ 1000000 ≤ Real.log D ∧ 2*D ≤ X ∧
    Real.log (3*X:ℕ) ≤ 2002/1000 * Real.log D

theorem levels : ∀ᶠ X : ℕ in atTop, Level X (height X) := by
  filter_upwards [log_large.eventually_ge_atTop 10000000,eventually_ge_atTop (16:ℕ)] with X h hx
  change 10000000 ≤ Real.log X at h
  have hp : (0:ℝ)<X := by positivity
  let D := height X
  have hD : (X:ℝ)^(1249/2500:ℝ) < (D:ℝ)+1 := Nat.lt_floor_add_one _
  have hg := Real.log_le_log (Real.rpow_pos_of_pos hp _) hD.le
  rw [Real.log_rpow hp] at hg
  have hd : 2≤D := by
    by_contra! hn
    have h' := Real.log_le_log (show 0<(D:ℝ)+1 by positivity)
      (show (D:ℝ)+1≤2 by have : (D:ℝ) ≤ 1 := by exact_mod_cast (show D≤1 by omega)
                         linarith)
    linarith only [hg,h,h',Real.log_two_lt_d9]
  have hd₀ : 0<(D:ℝ) := by positivity
  have hd₁ : 1≤(D:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hj := Real.log_le_log (show 0<(D:ℝ)+1 by positivity)
      (show (D:ℝ)+1≤2*(D:ℝ) by linarith only [hd₁])
  rw [Real.log_mul (by norm_num) hd₀.ne'] at hj
  have hb : Real.log (3*X:ℕ) = Real.log 3 + Real.log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
  have hm : (32/100)*Real.log X ≤ Real.log D := by linarith only [h,hg,hj,Real.log_two_lt_d9]
  have hc : Real.log (3*X:ℕ) ≤ (2002/1000)*Real.log D := by
    linarith only [h,hg,hj,hb,Real.log_two_lt_d9,Real.log_three_lt_d9]
  have htop : 2*D≤X := by
    have hle := Real.log_le_log hd₀ (show (D:ℝ)≤(X:ℝ)^(1249/2500:ℝ) from Nat.floor_le (by positivity))
    rw [Real.log_rpow hp] at hle
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply (Real.log_le_log_iff (by positivity) hp).mp
    rw [Real.log_mul (by norm_num) hd₀.ne']
    linarith only [hle,h,Real.log_two_lt_d9]
  refine ⟨⟨hx,hd,by change D≤X;omega,hm,by linarith only [hc,h,hm],?_⟩,
    by linarith only [hm,h],htop,hc⟩
  let v := (row D).stop
  have hv : (D:ℝ)^(1/3:ℝ)≤v := Nat.le_ceil _
  have hv' : 2≤v := by
    have hlt := Real.one_lt_rpow (show (1:ℝ)<D by exact_mod_cast hd)
      (by norm_num : (0:ℝ)<1/3)
    exact Nat.lt_of_succ_le (Nat.succ_le_of_lt (Nat.one_lt_cast.mp (hlt.trans_le hv)))
  have hv₂ : (v:ℝ) ≤ 2*((v-1:ℕ):ℝ) := by exact_mod_cast (show v ≤ 2*(v-1) by omega)
  have hv₀ : 0<((v-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have he := Real.log_le_log (Real.rpow_pos_of_pos hd₀ _) (hv.trans hv₂)
  rw [Real.log_rpow hd₀,Real.log_mul (by norm_num) hv₀.ne'] at he
  apply (Real.log_le_log_iff (by positivity) hv₀).mp
  rw [Real.log_rpow (by positivity)]
  linarith only [hm,h,hc,he,Real.log_two_lt_d9]

theorem height_top : Tendsto height atTop atTop := by
  refine tendsto_atTop.2 (fun n => ?_)
  filter_upwards [levels,log_large.eventually_ge_atTop (4*Real.log (n+1:ℕ))] with X h hl
  have hd := h.1.size
  have hh := h.1.cost
  change 4*Real.log (n+1:ℕ) ≤ Real.log X at hl
  apply le_trans (Nat.le_succ n)
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  linarith only [hh,hl,Real.log_natCast_nonneg (n+1)]

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwSizes
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

structure Shape (X D : ℕ) : Prop where
  first : 1248/10000*Real.log (3*X:ℕ) ≤ Real.log (base D).stop
  rest : 333/1000*Real.log (3*X:ℕ) ≤ Real.log (pivot D)
  many : 3*X < (base D).stop * (pivot D)^3
  square : ((3*X:ℕ):ℝ)^(1/16:ℝ)≤((base D).stop-1:ℕ)
  enough : ((X:ℝ)^epsilon)^8 ≤ (base D).stop

theorem shape {X D z : ℕ} (h : Level X D) (hp : Params D z) : Shape X D := by
  obtain ⟨h,hL,_,hB⟩ := h
  have hx := h.big
  have hd := hp.two
  have ha := hp.floor
  have hb := (base_le hp.two)
  have hz := hp.pos
  let a := (base D).stop
  have h₁ : 1/4 * Real.log D ≤ Real.log a := (exp_log hd (by norm_num : (0:ℝ)<1/4)).1
  have h₂ : 2/3 * Real.log D ≤ Real.log (pivot D) :=
    (exp_log hd (by norm_num : (0:ℝ)<2/3)).1
  have ha' : 2≤a := by unfold a;omega
  have h₃ : 0<(a:ℝ) := by positivity
  have h₄ : 0<(pivot D:ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · change _≤Real.log a
    linarith only [h₁,hL,hB]
  · linarith only [h₂,hL,hB]
  · change 3*X < a * (pivot D)^3
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_mul a,Nat.cast_pow]
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul h₃.ne' (by positivity),Real.log_pow,Nat.cast_ofNat]
    linarith only [h₁,h₂,hB,hL]
  · have ha₂ : (a:ℝ) ≤ 2*((a-1:ℕ):ℝ) := by exact_mod_cast (show a ≤ 2*(a-1) by omega)
    have ha₀ : 0<((a-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have he := Real.log_le_log h₃ ha₂
    rw [Real.log_mul (by norm_num) ha₀.ne'] at he
    apply (Real.log_le_log_iff (by positivity) ha₀).mp
    rw [Real.log_rpow (by positivity)]
    linarith only [hL,h₁,hB,he,Real.log_two_lt_d9]
  · apply (Real.log_le_log_iff (by positivity) h₃).mp
    rw [Real.log_pow,Real.log_rpow (by positivity),Nat.cast_ofNat]
    unfold epsilon
    linarith only [h.cost,h₁,hL]

theorem triples_model {X D z T H : ℕ} (h : Level X D) (hp : Params D z)
    (hr : region X H) (ht : T∈Icc X (2*X)) :
    3≤ start T H+2 ∧ 0≤(triples (3*X) D H).model (start T H+2) ∧
      (triples (3*X) D H).model (start T H+2) ≤ 4*(1885/10000)/Real.log (3*X:ℕ) * H := by
  have hg := shape h hp
  obtain ⟨h,hL,hD,_⟩ := h
  have hh := hr.2.1
  have hx := h.big
  have hd := h.size
  have hz := hp.pos
  have ha := hp.floor
  obtain ⟨hX,hX'⟩ := mem_Icc.mp ht
  let y := start T H+2
  have hy : 3≤y := by unfold y start; omega
  refine ⟨hy,triple_model (by omega) (base_le hp.two) (by omega) (show 0<y by omega)
    (show y+H≤3*X by unfold y start;omega) ?_ hg.first hg.rest⟩
  have he := Real.log_le_log (show (0:ℝ)<(3*X:ℕ) by positivity)
    (Nat.cast_le.mpr (show 3*X≤6*y by unfold y start;omega))
  rw [Nat.cast_mul 6,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at he
  have hs := Real.log_le_log (show (0:ℝ)<D by positivity)
    (Nat.cast_le.mpr (show D≤3*X by omega))
  change _ ≤ Real.log y
  linarith only [he,hs,hL,log_six]

end ChenMoving.Tw
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.TwAfter
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open scoped Classical
namespace ChenMoving.Tw
open ChenMoving.AP ChenMoving.Sw

theorem triple_price {X D z T H : ℕ} (h : Level X D) (hp : Params D z)
    (hr : region X H) (ht : T∈Icc X (2*X)) (hT : T % 6=4) (hs : Sharp z) :
    loss (3*X) D z T H / 4 * Real.log (3*X:ℕ) ≤ H * (1895/10000 * unitCost D z) * volume z (omitted T) +
    productError (triples (3*X) D H) D z T (start T H+2) H / 4 * Real.log (3*X:ℕ) := by
  let v := triples (3*X) D H
  let L := Real.log (3*X:ℕ)
  let C := unitCost D z
  let V := volume z (omitted T)
  let U := (4*(1885/10000)/L*H) * (1001/1000 * C)
  have hl : 0<L := lt_of_lt_of_le zero_lt_one (log_bounds h.1.big).1
  have hc : 0<C := unitCost_pos hp.pos hp.cube
  have hr' := model hp.pos (omitted_ok hT z)
  have hv : 0≤V := hr'.1
  have hu : 0≤U := by unfold U;positivity
  obtain ⟨hy,hm,hb⟩ := triples_model h hp hr ht
  have hμ : v.model (start T H+2) * (row D).mean true z ≤ U :=
    (mul_le_mul_of_nonneg_left (hs.regular D hp.cube) hm).trans
      (mul_le_mul_of_nonneg_right hb (by positivity))
  have hh : loss (3*X) D z T H ≤ U * (257/256 * V) +
        productError v D z T (start T H+2) H :=
    (crossed_cap v hp hy (fun n => triple_nonneg ..)).trans
      (add_le_add (mul_le_mul hμ hr'.2.2.1 (hv.trans hr'.2.1) hu) le_rfl)
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh (by norm_num)) hl.le)
  rw [add_div,add_mul]
  apply add_le_add _ le_rfl
  change U * (257/256 * V) / 4 * L ≤ H * (1895/10000*C) * V
  unfold U
  field_simp
  linarith only [show 0≤(H:ℝ)*V by positivity]

theorem after_switch {X D z T H : ℕ} (h : Level X D) (hp : Params D z)
    (hr : region X H) (ht : T∈Icc X (2*X)) (hT : T % 6=4) (hs : Sharp z) (hm : slack D z)
    (hw : z≤H) :
    H * (unitCost D z/2000) * volume z (omitted T) ≤
      (((ChenMoving.candidates H T z).card:ℝ) + 5*((H/((base D).stop-1)+(3*X).sqrt:ℕ):ℝ)) *
        Real.log (3*X:ℕ) + penalty (3*X) D z T H := by
  have h₁ := direct_low hp hs hm hT H
  have h₂ := collect hp hr hw ht h.2.2.1 (shape h hp).many
  have h₃ := triple_price h hp hr ht hT hs
  have h₄ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (unitCost_pos hp.pos hp.cube).le)
    (model hp.pos (omitted_ok hT z)).1
  unfold penalty
  linarith only [h₁.trans h₂,h₃,h₄]
end ChenMoving.Tw
end
end
