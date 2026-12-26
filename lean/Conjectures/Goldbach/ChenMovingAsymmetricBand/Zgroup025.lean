import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup024
import Conjectures.Goldbach.RoughShortCoefficientWindowFromLocalEnergy
import Conjectures.Cuts.Cut0f4531bfd70c9ff30e85b9bf
import Conjectures.Cuts.Taska571f1c3077acc5aaa440e63
import Conjectures.Cuts.Task55ca555399b62eda03aa00dc
import Conjectures.Cuts.Task4496d411004e70e6e084ab9b

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ShortPresieve
section
/- Interval version of the four-form presieve. Adapted from
   Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d of chth1z, Apache-2.0. -/
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology
namespace ChenMoving

private theorem presieve_tau_pos {n : ℕ} (hn : 0<n) : 0<n.divisors.card :=
  card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩

theorem shifted_relative_moment (m : ℕ) : ∃ (C : ℝ) (D : ℕ),0<C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (y z Z : ℕ), Z+X+2<X^2 →
    y≤z → z≤FareyBrun.cut X 131072 →
    (∀ p,p.Prime → (R p).card≤4 ∧ localMass R p≤4/5) → A⊆sifted R y Z (Z+X) →
    (∀ n ∈ A,0<n ∧ ∀ p ∈ y.primesLE,¬p∣n ∧ ¬p∣n+2) →
    (∑ n ∈ A,(n.divisors.card:ℝ)^m*((n+2).divisors.card:ℝ)^m)≤
      C*(X:ℝ)*density R z*((1+Real.log ((X:ℝ)+3))/(1+Real.log ((y:ℝ)+1)))^D := by
  obtain ⟨C,D,hC,hm⟩ := shifted_rough_moment m
  obtain ⟨K,hK,hband⟩ := prime_product_band
  refine ⟨C*(2*K)^(20+D),20+D,by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop (2:ℕ)] with X hX hx R A y z Z hZ hyz hz hr hA hn
  have hzX : z≤X := hz.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X))
  let L := (1+Real.log ((X:ℝ)+3))/(1+Real.log ((y:ℝ)+1))
  have hden : 0≤1+Real.log ((y:ℝ)+1) := by
    have h := Real.log_nonneg (show 1≤(y:ℝ)+1 by linarith only [Nat.cast_nonneg (α:=ℝ) y])
    linarith only [h]
  have hL : 0≤L := div_nonneg (by have := Real.log_nonneg (show 1≤(X:ℝ)+3 by linarith only [Nat.cast_nonneg (α:=ℝ) X]); linarith) hden
  have hk : 0≤K := zero_le_one.trans hK
  have h₁ : primeProduct ((X^2).primesLE\y.primesLE)≤(2*K)*L := by
    apply (hband (X^2) y (by omega)).trans
    have hr := Real.log_le_log (by positivity : 0<((X^2:ℕ):ℝ)+1)
      (show ((X^2:ℕ):ℝ)+1≤((X:ℝ)+3)^2 by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) X])
    rw [Real.log_pow] at hr
    push_cast at hr
    unfold L
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hden
    have := mul_le_mul_of_nonneg_left hr hk
    push_cast; linarith only [this,hk]
  have h₂ : primeProduct (z.primesLE\y.primesLE)≤(2*K)*L := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (show K≤2*K by linarith) hL)
    apply (hband z y hyz).trans
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
    apply div_le_div_of_nonneg_right _ hden
    have hg := Real.log_le_log (by positivity : 0<(z:ℝ)+1) (show (z:ℝ)+1≤(X:ℝ)+3 by linarith only [show (z:ℝ)≤X from Nat.cast_le.mpr hzX])
    linarith only [hg]
  have hprod (S : Finset ℕ) (hs : ∀ p ∈ S,p.Prime) : 0≤primeProduct S :=
    prod_nonneg (fun p hp => by
      have hh : (2:ℝ)≤p := Nat.ofNat_le_cast.mpr (hs p hp).two_le
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (by linarith only [hh])))
  have hp (w : ℕ) : 0≤primeProduct (w.primesLE\y.primesLE) :=
    hprod _ (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hV := density_nonneg R z (fun p hp => (hr p hp).2)
  have hd := (density_cut R hyz hr).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp z) h₂ 20) hV)
  apply (hX R A y Z hZ (hyz.trans hz) hr hA hn).trans
  calc
    _ ≤ C*(X:ℝ)*(density R z*((2*K)*L)^20)*((2*K)*L)^D := mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity))
      (pow_le_pow_left₀ (hp (X^2)) h₁ D) (pow_nonneg (hp (X^2)) _) (by positivity)
    _ = _ := by dsimp only [L]; rw [pow_add,pow_add]; simp only [mul_pow]; ring


/-- A segment in which the reflected integer and its translate are sifted. -/
def strip (X Z T z : ℕ) := (partners (Z+X) T z).filter fun n => Z ≤ n

theorem short_slice (m : ℕ) : ∃ (C : ℝ) (D : ℕ),0<C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (T z y Z : ℕ) (A : Finset ℕ), Z+X+2<X^2 → Nat.mod T 6=4 → z≤FareyBrun.cut X 131072 → y≤z → A⊆strip X Z T z →
    (∑ n ∈ slice A y,divisorMoment m n)≤
    C*(X:ℝ)*density (forbidden T) z*((1+Real.log ((X:ℝ)+3))/(1+Real.log ((y:ℝ)+1)))^D := by
  obtain ⟨C,D,hC,hm⟩ := shifted_relative_moment m
  refine ⟨C,D,hC,?_⟩
  filter_upwards [hm] with X hX T z y Z A hZ hT hz hy hA
  apply hX (forbidden T) (slice A y) y z Z hZ hy hz (admissible hT)
  · intro n hn
    obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp hn
    obtain ⟨hb,h₃,h₄⟩ := mem_filter.mp (mem_filter.mp (hA ha)).1
    obtain ⟨hnT,hnX⟩ := le_min_iff.mp (mem_Icc.mp hb).2
    have hh := four_clean hnT hnX h₁ h₂ (clean_mono hy h₃) (clean_mono hy h₄)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_filter.mp (hA ha)).2,hnX⟩,(mem_filter.mp hh).2⟩
  · intro n hn
    obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp hn
    exact ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp (hA ha)).1).1).1,fun p hp => ⟨h₁ p hp,h₂ p hp⟩⟩
private theorem rank_sum {z : ℕ} (b K D : ℕ) (hb : D+3≤b) {α : ℝ} (hα : 0<α) :
    (∑ j : Index z,((2*(j.val:ℝ)+3)^2/(2:ℝ)^(deg b K j))*(((2:ℝ)^(j.val+1))/α)^D)≤
      18/((2:ℝ)^K*α^D) := by
  have hpol (j : ℕ) : 2*(j:ℝ)+3≤3*(2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ]
      have h' := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)
      linarith only [ih,h']
  have hpt (j : Index z) : ((2*(j.val:ℝ)+3)^2/(2:ℝ)^(deg b K j))*(((2:ℝ)^(j.val+1))/α)^D≤
      (9/((2:ℝ)^K*α^D))*(1/2:ℝ)^j.val := by
    have hh : K+((j.val+1)*D+2*j.val+j.val)≤deg b K j := by
      have h₁ := Nat.mul_le_mul_right (K+j.val+1) hb
      dsimp only [deg]
      nlinarith only [h₁,Nat.zero_le (D*K),Nat.zero_le K,Nat.zero_le j.val,Nat.zero_le D]
    have hex := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hh
    have hsq := pow_le_pow_left₀ (show 0≤2*(j.val:ℝ)+3 by positivity) (hpol j.val) 2
    rw [mul_pow,←pow_mul] at hsq
    simp only [pow_add,pow_mul] at hex
    rw [div_pow,one_div_pow]
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity : 0≤(2:ℝ)^(deg b K j)))
      (show 0≤((2:ℝ)^(j.val+1))^D/α^D by positivity)).trans
    field_simp
    ring_nf at hex ⊢
    have hfour : (4:ℝ)^j.val=2^(j.val*2) := by rw [Nat.mul_comm j.val 2,pow_mul]; norm_num
    have hthree : (2:ℝ)^(j.val*3)=2^j.val*2^(j.val*2) := by rw [←pow_add]; congr 1; omega
    rw [hfour] at hex
    rw [hthree]
    nlinarith only [hex]
  apply (sum_le_sum (fun j _ => hpt j)).trans
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun j : ℕ => (1/2:ℝ)^j)]
  have H := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have hh := H.summable.sum_le_tsum (range (FareyBrun.blockCount z)) (fun i _ => by positivity)
  rw [H.tsum_eq] at hh
  norm_num at hh
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0≤9/((2:ℝ)^K*α^D))).trans_eq
  ring


/-- Physical-space leakage for the two small-prime sieves. The fixed
rank kills all failures of the full cutoff at an exponential rate. -/
theorem short_presieve (m : ℕ) : ∃ (C : ℝ) (D : ℕ),0<C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (T z b K Z : ℕ) (A : Finset ℕ) (α δ : ℝ), Z+X+2<X^2 →
      Nat.mod T 6=4 → 2≤z → z≤FareyBrun.cut X 131072 → D+3≤b → A⊆strip X Z T z →
      0<α → α≤1 → α*Real.log ((X:ℝ)+3)≤Real.log (z:ℝ) → 0≤δ →
      (∑ n ∈ A,tolerance z n δ*pairEnvelope z b K n*divisorMoment m n)≤
        C*(X:ℝ)*density (forbidden T) z*((δ+18/(2:ℝ)^K)/α^D) := by
  obtain ⟨C,D,hC,hs⟩ := short_slice (m+2)
  refine ⟨C,D,hC,?_⟩
  filter_upwards [hs] with X hX T z b K Z A α δ hZ hT hz hzX hb hA hα ha hscale hδ
  let V := C*(X:ℝ)*density (forbidden T) z
  let coeff' := fun j : Index z => (2*(j.val:ℝ)+3)^2/(2:ℝ)^(deg b K j)
  let G := fun n : ℕ => divisorMoment (m+2) n
  let incl := fun y n : ℕ => if Clean y n ∧ Clean y (n+2) then G n else 0
  have hG (n : ℕ) : 0≤G n := by dsimp only [G,divisorMoment]; positivity
  have hI (y n : ℕ) : 0 ≤ incl y n := by dsimp only [incl]; split_ifs <;> simp_all
  have hc (j : Index z) : 0≤coeff' j := by dsimp only [coeff']; positivity
  have hV : 0≤V := mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (density_nonneg _ _ (fun p hp => (admissible hT p hp).2))
  have hpt (n : ℕ) (hn : n∈A) : tolerance z n δ*pairEnvelope z b K n*divisorMoment m n≤
      δ*incl z n+∑ j : Index z,coeff' j*incl (bottom j) n := by
    have hn' : 0<n := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (hA hn)).1).1).1
    have hrest : 0≤∑ j : Index z,coeff' j*incl (bottom j) n := sum_nonneg (fun j _ => mul_nonneg (hc j) (hI _ _))
    by_cases h : Clean z n ∧ Clean z (n+2)
    · have hm : divisorMoment m n≤G n := by
        apply mul_le_mul
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (presieve_tau_pos hn')) (by omega)
        · exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (presieve_tau_pos (by omega))) (by omega)
        · positivity
        · positivity
      simp only [tolerance,ite_eq_left h,pairEnvelope,(envelope_clean hz h.1 b K).1,(envelope_clean hz h.2 b K).1,mul_one,incl] at *
      exact (mul_le_mul_of_nonneg_left hm hδ).trans (by linarith only [hrest])
    · simp only [tolerance,ite_eq_right h,one_mul]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg hδ (hI z n)))
      by_cases he : pairEnvelope z b K n=0
      · rw [he,zero_mul]; exact hrest
      obtain ⟨j,h₁,h₂,hj⟩ := last_occupied hz hn' b K m h he
      have hsingle := single_le_sum (s:=(univ : Finset (Index z))) (f:=fun i => coeff' i*incl (bottom i) n)
        (fun i _ => mul_nonneg (hc i) (hI _ _)) (mem_univ j)
      apply le_trans _ hsingle
      simpa only [incl,ite_eq_left (And.intro h₁ h₂),coeff',G] using hj
  have hrow (y : ℕ) (hy : y≤z) : (∑ n ∈ A,incl y n)≤V*((1+Real.log ((X:ℝ)+3))/(1+Real.log ((y:ℝ)+1)))^D := by
    dsimp only [incl]
    rw [←sum_filter]
    exact hX T z y Z A hZ hT hzX hy hA
  have hratio (y : ℕ) : 0≤(1+Real.log ((X:ℝ)+3))/(1+Real.log ((y:ℝ)+1)) := by
    have h₁ := Real.log_nonneg (show 1≤(X:ℝ)+3 by linarith only [Nat.cast_nonneg (α:=ℝ) X])
    have h₂ := Real.log_nonneg (show 1≤(y:ℝ)+1 by linarith only [Nat.cast_nonneg (α:=ℝ) y])
    exact div_nonneg (by linarith only [h₁]) (by linarith only [h₂])
  have hzrow := (hrow z le_rfl).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hratio z) (full_log_ratio hα ha (by omega) hscale) D) hV)
  have hjrow (j : Index z) := (hrow (bottom j) (bottom_le hz j)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hratio (bottom j)) (RoughModel.edge_log_ratio hα ha (by omega) hscale (j.val+1)) D) hV)
  apply (sum_le_sum hpt).trans
  rw [sum_add_distrib,←mul_sum,sum_comm]
  simp_rw [←mul_sum]
  apply (add_le_add (mul_le_mul_of_nonneg_left hzrow hδ)
    (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hjrow j) (hc j)))).trans
  have hterm (j : Index z) : coeff' j*(V*(((2:ℝ)^(j.val+1))/α)^D)=V*(coeff' j*(((2:ℝ)^(j.val+1))/α)^D) := by ring
  simp_rw [hterm]
  rw [←mul_sum]
  have hh := mul_le_mul_of_nonneg_left (rank_sum (z:=z) b K D hb hα) hV
  apply (add_le_add le_rfl hh).trans_eq
  change δ*(V*(1/α)^D)+V*(18/((2:ℝ)^K*α^D))=V*((δ+18/(2:ℝ)^K)/α^D)
  rw [one_div_pow]
  field_simp


end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.ShortDebit
section
/- Interval version of the four-form presieve. Adapted from
   Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d of chth1z, Apache-2.0. -/
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology
namespace ChenMoving

private theorem square_divisor_step (N j : ℕ) (hj : 0<j) :
    N/(j+1)^2 + N/(j+1) ≤ N/j := by
  let a := N/(j+1)^2
  let b := N/(j+1)
  have ha : a*(j+1) ≤ b := (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr
    (by simpa only [Nat.mul_assoc,←sq] using Nat.div_mul_le_self N ((j+1)^2))
  apply (Nat.le_div_iff_mul_le hj).mpr
  calc
    (a+b)*j = a*j+b*j := Nat.add_mul _ _ _
    _ ≤ b+b*j := Nat.add_le_add_right ((Nat.mul_le_mul_left a (Nat.le_succ j)).trans ha) _
    _ = b*(j+1) := by ring
    _ ≤ N := Nat.div_mul_le_self N (j+1)

private theorem multiples_bound {Z H d : ℕ} (A : Finset ℕ) (h : ∀ a ∈ A, Z≤a ∧ a≤Z+H ∧ d∣a+2) :
    A.card ≤ H/d + 1 := by
  rcases A.eq_empty_or_nonempty with hz|ha
  · simp [hz]
  let u := A.min' ha
  have hu : u ∈ A := min'_mem A ha
  have hlu (a : ℕ) (ha : a ∈ A) : u ≤ a := min'_le _ _ ha
  have hh (a : ℕ) (ha : a ∈ A) : d ∣ a-u := by
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub (h a ha).2.2 (h u hu).2.2
  rw [← Nat.card_Iic]
  apply card_le_card_of_injOn (fun a => (a-u)/d)
  · intro a ha
    have hb := (h a ha).2.1
    have hc := (h u hu).1
    exact mem_Iic.mpr (Nat.div_le_div_right (by omega : a-u ≤ H))
  · intro a ha b hb he
    dsimp only at he
    have ht : a-u = b-u := by
      rw [← Nat.mul_div_cancel' (hh a ha),← Nat.mul_div_cancel' (hh b hb),he]
    have := hlu a ha
    have := hlu b hb
    omega

theorem short_square_loss {B z H Z : ℕ} (hz : 0 < z) (A : Finset ℕ)
    (hint : ∀ n ∈ A, Z≤n ∧ n≤Z+H) (hB : ∀ n ∈ A, n+2≤B) :
    (A.filter (fun n => Rough z (n+2) ∧ ¬Squarefree (n+2))).card ≤ H/z+B.sqrt := by
  let E := A.filter (fun n => Rough z (n+2) ∧ ¬Squarefree (n+2))
  let D (j : ℕ) := A.filter (fun n => (z+j+1)^2 ∣ n+2)
  have covers : E ⊆ (range B.sqrt).biUnion D := by
    intro n hn
    obtain ⟨hnI,hr,hs⟩ := mem_filter.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p,hp,hd⟩ := hs
    have hd' : p ∣ n+2 := (dvd_mul_right p p).trans hd
    have hpn : p ∈ (n+2).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩
    have hzp := hr p hpn
    have hbound := Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega : 0<n+2) hd).trans (hB n hnI))
    have he : z+(p-z-1)+1=p := by omega
    exact mem_biUnion.mpr ⟨p-z-1,mem_range.mpr (by omega),mem_filter.mpr
      ⟨hnI,by simpa only [he,sq] using hd⟩⟩
  have telescope (k : ℕ) : (∑ j ∈ range k, H/(z+j+1)^2)+H/(z+k) ≤ H/z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,Nat.add_succ,Nat.add_assoc]
      exact (Nat.add_le_add_left (square_divisor_step H (z+k) (by omega)) _).trans ih
  calc
    E.card ≤ _ := card_le_card covers
    _ ≤ ∑ j ∈ range B.sqrt, (D j).card := card_biUnion_le
    _ ≤ ∑ j ∈ range B.sqrt, (H/(z+j+1)^2 + 1) := by
      refine sum_le_sum fun j _ => multiples_bound (Z:=Z) (D j) ?_
      intro n hn
      exact ⟨(hint n (mem_filter.mp hn).1).1,(hint n (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
      exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (telescope B.sqrt)) _

private theorem squares_short {A : Finset ℕ} {B z H Z : ℕ} (hint : ∀ n ∈ A, Z≤n ∧ n≤Z+H) (hz : 0<z) (hB : ∀ n ∈ A,n+2≤B) (hL : 0≤Real.log B) :
    (∑ n ∈ A,squares B z n)≤Real.log B*((H/z+B.sqrt:ℕ):ℝ) := by
  classical
  let T := A.filter (fun n => Rough z (n+2) ∧ ¬Squarefree (n+2))
  have hcard : T.card≤H/z+B.sqrt := short_square_loss hz A hint hB
  have he : (∑ n ∈ A,squares B z n)=Real.log B*T.card := by
    calc
      _ = ∑ n ∈ A,Real.log B*ind (Rough z (n+2) ∧ ¬Squarefree (n+2)) := rfl
      _ = _ := by
        rw [←mul_sum]; congr 1
        trans ∑ _n ∈ T,(1:ℝ)
        · rw [show T=A.filter (fun n => Rough z (n+2) ∧ ¬Squarefree (n+2)) from rfl,sum_filter]
          apply sum_congr rfl; intro n _
          by_cases hh : Rough z (n+2) ∧ ¬Squarefree (n+2) <;> simp [ind,hh]
        · simp
  exact he.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hL)

private theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
private theorem errorWeight_nonneg {δ : ℝ} (hδ : 0≤δ) (w b K n : ℕ) : 0≤errorWeight w b K δ n := by
  unfold errorWeight
  have ht : 0≤tolerance w n δ := by unfold tolerance; split_ifs <;> simp_all
  have he : 0≤pairEnvelope w b K n := by unfold pairEnvelope envelope; positivity
  have hd : 0≤divisorMoment 2 n := by unfold divisorMoment; positivity
  exact mul_nonneg (mul_nonneg ht he) hd
theorem debit_short (N B T z w b K H Z : ℕ) (C δ G : ℝ) (g : ℕ → ℝ)
    (hint : ∀ n, n ∈ range (T+1) → g (T-n)≠0 → Z≤n ∧ n≤Z+H) (hB : 2*N+2≤B) (hz : 0<z) (hC : 0≤C) (hδ : 0≤δ) (hL : 0≤Real.log B)
    (hg : ∀ n,0≤g n ∧ g n≤G) (hs : ∀ n,g n≠0 → Clean w n ∧ Clean w (n+2)) :
    (∑ n ∈ range (T+1),onBlock N (debit B z w b K C δ) n*g (T-n))≤
    G*((16*C^3)*Real.log B*(∑ n ∈ strip H Z T w,errorWeight w b K δ n)+Real.log B*(H/z+B.sqrt:ℕ)) := by
  let S := range (T+1)
  let A := S.filter (fun n => n∈Ioc N (2*N) ∧ g (T-n)≠0)
  let V := 16*C^3*Real.log B
  have hV : 0≤V := by dsimp only [V]; positivity
  have hG : 0≤G := (hg 0).1.trans (hg 0).2
  have he : (∑ n ∈ S,onBlock N (debit B z w b K C δ) n*g (T-n))=∑ n ∈ A,debit B z w b K C δ n*g (T-n) := by
    rw [show A=S.filter (fun n => n∈Ioc N (2*N) ∧ g (T-n)≠0) from rfl,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : n∈Ioc N (2*N) <;> by_cases h : g (T-n)=0 <;> simp [onBlock,hn,h]
  rw [show range (T+1)=S from rfl,he]
  have hA : A⊆strip H Z T w := by
    intro n hn
    obtain ⟨hn,hi,hg'⟩ := mem_filter.mp hn
    have h₁ := mem_range.mp hn
    have h₂ := mem_Ioc.mp hi
    have hu := hint n hn hg'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_min (by omega) (by omega)⟩,hs _ hg'⟩,hu.1⟩
  have h₁ (n : ℕ) : 0≤debit B z w b K C δ n := add_nonneg (mul_nonneg hV (errorWeight_nonneg hδ ..)) (mul_nonneg hL (ind_nonneg _))
  apply (sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hg (T-n)).2 (h₁ n))).trans
  rw [←sum_mul,mul_comm _ G]
  apply mul_le_mul_of_nonneg_left _ hG
  simp only [debit,sum_add_distrib,←mul_sum]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hA (fun n _ _ => errorWeight_nonneg hδ ..)) hV
  · exact squares_short (fun n hn => hint n (mem_filter.mp hn).1 (mem_filter.mp hn).2.2) hz (fun n hn => by have := (mem_Ioc.mp (mem_filter.mp hn).2.1).2; omega) hL


end ChenMoving
end
end

-- Conjectures.Goldbach.ChenShortTargetWindow.Cell
section
/- Localized transference for sums of Chen primes. The short coefficient
   estimate comes from RoughShortCoefficientWindowFromLocalEnergy. -/
noncomputable section
open Finset Filter
open scoped Classical

namespace ChenLocal

abbrev chen (p : ℕ) : Prop :=
  p.Prime ∧ (p+2).primeFactorsList.length ≤ 2

def miss (n : ℕ) : Prop :=
  n % 6 = 4 ∧ ¬ ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n

def support (N : ℕ) := Ioc N (2*N)

def wave (N : ℕ) (u : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ n ∈ support N, (u n : ℂ) *
    Complex.exp (((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I)

def corr (N : ℕ) (u g : ℕ → ℝ) (t : ℕ) : ℂ :=
  ∑ a ∈ support N, ∑ b ∈ support N,
    if a+b=t then (u a : ℂ) * (g b : ℂ) else 0

def Energy (N w : ℕ) (u : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ j : ℕ, j < w →
    (∫ x in (j:ℝ)/w..((j:ℝ)+1)/w, ‖wave N u x‖^2) ≤ M

def Detects (N : ℕ) (e : ℝ) (u g : ℕ → ℝ) : Prop :=
  (∀ a ∈ support N, |g a| ≤ (N:ℝ)^e) ∧
  ∀ t : ℕ, 5*(2*N) ≤ 4*t → 4*t ≤ 7*(2*N) → miss t →
    (N:ℝ)^(1-e) ≤ ‖corr N u g t‖

theorem wave_continuous (N : ℕ) (u : ℕ → ℝ) : Continuous (wave N u) := by
  unfold wave
  apply continuous_finsetSum
  intro n _
  fun_prop

theorem energy_of_peak {N w : ℕ} {u : ℕ → ℝ} {A : ℝ} (hw : 1 ≤ w)
    (hu : ∀ x, ‖wave N u x‖ ≤ A) :
    Energy N w u (A^2 / w) := by
  have hw' : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  intro j _
  have hab : (j:ℝ)/w ≤ ((j:ℝ)+1)/w := by gcongr; linarith
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (((wave_continuous N u).norm.pow 2).intervalIntegrable ..)
    (intervalIntegrable_const (c := A^2)) (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hu x) 2)
  refine h.trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem localized_of_sum {N w b : ℕ} {u g : ℕ → ℝ} {M e : ℝ}
    (hm : 0 ≤ M) (hwave : (∑ t ∈ Ico b (b+w), ‖corr N u g t‖^2) ≤
      (1+4*Real.pi) * w * M * ∑ a ∈ support N, ‖(g a:ℂ)‖^2)
    (hd : Detects N e u g)
    (hlo : 5*(2*N) ≤ 4*b) (hhi : 4*(b+w) ≤ 7*(2*N)) :
    (((Ico b (b+w)).filter miss).card:ℝ) * ((N:ℝ)^(1-e))^2 ≤
      (1+4*Real.pi) * w * M * ((N:ℝ) * ((N:ℝ)^e)^2) := by
  let B := (Ico b (b+w)).filter miss
  have hb : (B.card:ℝ) * ((N:ℝ)^(1-e))^2 ≤
      ∑ t ∈ Ico b (b+w), ‖corr N u g t‖^2 := by
    calc
      _ = ∑ _t ∈ B, ((N:ℝ)^(1-e))^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ t ∈ B, ‖corr N u g t‖^2 := by
        apply sum_le_sum
        intro t ht
        obtain ⟨hi,hbad⟩ := mem_filter.mp ht
        have := mem_Ico.mp hi
        exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (hd.2 t (by omega) (by omega) hbad) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hg : (∑ a ∈ support N, ‖(g a : ℂ)‖^2) ≤ (N:ℝ) * ((N:ℝ)^e)^2 := by
    calc
      _ ≤ ∑ _a ∈ support N, ((N:ℝ)^e)^2 := by
        apply sum_le_sum
        intro a ha
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd.1 a ha) 2
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,support,Nat.card_Ioc,show 2*N-N=N by omega]
  exact hb.trans (hwave.trans (mul_le_mul_of_nonneg_left hg (by positivity)))

theorem localized {N w b : ℕ} {u g : ℕ → ℝ} {M e : ℝ}
    (hw : 1 ≤ w) (hm : 0 ≤ M) (hc : Energy N w u M)
    (hd : Detects N e u g)
    (hlo : 5*(2*N) ≤ 4*b) (hhi : 4*(b+w) ≤ 7*(2*N)) :
    (((Ico b (b+w)).filter miss).card:ℝ) * ((N:ℝ)^(1-e))^2 ≤
      (1+4*Real.pi) * w * M * ((N:ℝ) * ((N:ℝ)^e)^2) := by
  have hwave := Conjectures.Goldbach.RoughShortCoefficientWindowFromLocalEnergy
    (support N) (fun a => (u a : ℂ)) (fun a => (g a : ℂ)) w b M hw hm hc
  exact localized_of_sum hm hwave hd hlo hhi

theorem power_of_sum {N w b : ℕ} {u g : ℕ → ℝ} {k : ℝ}
    (hn : 0 < N)
    (hwave : (∑ t ∈ Ico b (b+w), ‖corr N u g t‖^2) ≤
      (1+4*Real.pi) * w * ((N:ℝ)^(1-k)) * ∑ a ∈ support N, ‖(g a:ℂ)‖^2)
    (hd : Detects N (k/8) u g)
    (hlo : 5*(2*N) ≤ 4*b) (hhi : 4*(b+w) ≤ 7*(2*N)) :
    (((Ico b (b+w)).filter miss).card:ℝ) ≤
      (1+4*Real.pi) * w / (N:ℝ)^(k/2) := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast hn
  have h := localized_of_sum (by positivity) hwave hd hlo hhi
  apply le_of_mul_le_mul_right (a := ((N:ℝ)^(1-k/8))^2) _ (by positivity)
  refine h.trans_eq ?_
  have hpow : (N:ℝ)^(1-k) * ((N:ℝ) * ((N:ℝ)^(k/8))^2) * (N:ℝ)^(k/2)
      = ((N:ℝ)^(1-k/8))^2 := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_one (N:ℝ)] -- keep every base at the same power
    simp only [Real.rpow_one]
    rw [show (N:ℝ)*_ = (N:ℝ)^(1+k/8*(2:ℕ)) by
      rw [Real.rpow_add hx,Real.rpow_one],← Real.rpow_add hx,← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
  rw [← hpow]
  ring

theorem localized_power {N w b : ℕ} {u g : ℕ → ℝ} {k : ℝ}
    (hw : 1 ≤ w) (hn : 0 < N)
    (hc : Energy N w u ((N:ℝ)^(1-k)))
    (hd : Detects N (k/8) u g)
    (hlo : 5*(2*N) ≤ 4*b) (hhi : 4*(b+w) ≤ 7*(2*N)) :
    (((Ico b (b+w)).filter miss).card:ℝ) ≤
      (1+4*Real.pi) * w / (N:ℝ)^(k/2) := by
  exact power_of_sum hn
    (Conjectures.Goldbach.RoughShortCoefficientWindowFromLocalEnergy
      (support N) (fun a => (u a : ℂ)) (fun a => (g a : ℂ)) w b _ hw (by positivity) hc)
    hd hlo hhi

end ChenLocal
end
end

-- Conjectures.Goldbach.ChenShortTargetWindow.Discrete
section
/- Orthogonality and Parseval adapted from the verified
   Conjectures.Goldbach.DiscreteParseval for finite supports of diameter < M. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace ChenLocal.Grid

def root (M : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (M:ℂ))
def phase (M k a : ℕ) := (root M ^ a)^k

theorem phase_add (M k a b : ℕ) : phase M k (a+b) = phase M k a * phase M k b := by
  simp only [phase,pow_add,mul_pow]

theorem phase_norm (M k a : ℕ) : ‖phase M k a‖ = 1 := by
  have he : root M = Complex.exp (((2 * Real.pi / M : ℝ) : ℂ) * Complex.I) := by
    unfold root
    congr 1
    push_cast
    ring
  rw [phase,he,norm_pow,norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow,one_pow]

theorem phase_exp (M k a : ℕ) :
    phase M k a = Complex.exp (((2 * Real.pi * a * ((k:ℝ)/M) : ℝ) : ℂ) * Complex.I) := by
  rw [phase,root,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem orthogonal {M a b : ℕ} (hm : 0 < M) (h₁ : a < b+M) (h₂ : b < a+M) :
    ∑ k ∈ range M, phase M k a * conj (phase M k b) = if a=b then (M:ℂ) else 0 := by
  have hz : IsPrimitiveRoot (root M) M := Complex.isPrimitiveRoot_exp M hm.ne'
  have h0 : root M ≠ 0 := Complex.exp_ne_zero _
  have term (k : ℕ) : phase M k a * conj (phase M k b) = (root M^a / root M^b)^k := by
    rw [← Complex.inv_eq_conj (phase_norm M k b),phase,phase,div_pow,div_eq_mul_inv]
  simp_rw [term]
  by_cases heq : a=b
  · subst b
    simp [div_self (pow_ne_zero a h0)]
  have hp (i : ℕ) : (root M^i)^M = 1 := by
    rw [← pow_mul, Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  rw [ite_eq_right heq,geom_sum_eq]
  · simp [div_pow,hp]
  intro hh
  have hpow : root M^a = root M^b := (div_eq_one_iff_eq (pow_ne_zero _ h0)).mp hh
  have hmod (i : ℕ) : root M^(i % M) = root M^i := by
    calc
      _ = root M^(M*(i/M) + i % M) := by rw [pow_add,pow_mul,hz.pow_eq_one,one_pow,one_mul]
      _ = _ := by rw [Nat.div_add_mod]
  have hm' : a ≡ b [MOD M] := hz.pow_inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
    (by rw [hmod,hmod,hpow])
  apply heq
  exact hm'.eq_of_abs_lt (by rw [abs_lt]; omega)

def ft (M : ℕ) (S : Finset ℕ) (f : ℕ → ℂ) (k : ℕ) :=
  ∑ a ∈ S, f a * phase M k a

def compact (M : ℕ) (S : Finset ℕ) := ∀ a ∈ S, ∀ b ∈ S, a < b+M

theorem parseval {M : ℕ} (hm : 0 < M) {S : Finset ℕ} (hs : compact M S) (f : ℕ → ℂ) :
    (∑ k ∈ range M, ‖ft M S f k‖^2) = (M:ℝ) * ∑ a ∈ S, ‖f a‖^2 := by
  have expand (k : ℕ) :
      ft M S f k * conj (ft M S f k) =
        ∑ a ∈ S, ∑ b ∈ S, f a * conj (f b) *
          (phase M k a * conj (phase M k b)) := by
    rw [ft,map_sum,sum_mul]
    refine sum_congr rfl (fun a _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun b _ => ?_)
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj',expand]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  have he (b : ℕ) (hb : b ∈ S) :
      (∑ k ∈ range M, f a * conj (f b) * (phase M k a * conj (phase M k b))) =
        if a=b then (M:ℂ) * (f a * conj (f a)) else 0 := by
    rw [← mul_sum,orthogonal hm (hs _ ha _ hb) (hs _ hb _ ha)]
    split
    · next h => subst b; ring
    · exact mul_zero _
  rw [sum_congr rfl he,sum_ite_eq,ite_eq_left ha]

theorem cs {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ S, a i * b i‖^2 ≤ (∑ i ∈ S, ‖a i‖^2) * ∑ i ∈ S, ‖b i‖^2 := by
  have h := norm_sum_le S (fun i => a i * b i)
  simp_rw [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖b i‖))

/-- Bessel's inequality for a finite list of coefficients with no aliasing. -/
theorem bessel {M : ℕ} (hm : 0 < M) {S : Finset ℕ} (hs : compact M S)
    (f F : ℕ → ℂ) (h : ∀ t ∈ S, (M:ℂ)*f t =
      ∑ k ∈ range M, F k * conj (phase M k t)) :
    (M:ℝ) * (∑ t ∈ S, ‖f t‖^2) ≤ ∑ k ∈ range M, ‖F k‖^2 := by
  have he : (((M:ℝ) * ∑ t ∈ S, ‖f t‖^2 : ℝ):ℂ) =
      ∑ k ∈ range M, F k * conj (ft M S f k) := by
    push_cast
    simp_rw [← Complex.mul_conj',ft,map_sum,mul_sum]
    rw [sum_comm (s:=range M)]
    apply sum_congr rfl
    intro t ht
    rw [← mul_assoc,h _ ht,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [map_mul]
    ring
  have hcs := cs (range M) F (fun k => conj (ft M S f k))
  simp only [RCLike.norm_conj] at hcs
  rw [← he,Complex.norm_real,Real.norm_eq_abs,sq_abs,parseval hm hs] at hcs
  have hn : 0 ≤ (M:ℝ) * ∑ t ∈ S, ‖f t‖^2 := by positivity
  rcases hn.eq_or_lt with hz|hz
  · rw [← hz]; positivity
  · exact le_of_mul_le_mul_right (by rwa [← sq]) hz

end ChenLocal.Grid
end
end

-- Conjectures.Goldbach.ChenShortTargetWindow.Transfer
section
noncomputable section
open Finset Filter
open scoped Classical

namespace ChenLocal

def WindowClaim : Prop := by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    (((Finset.Icc X (X+H)).filter (fun n => n % 6=4 ∧ ¬good n)).card:ℝ) ≤ (H:ℝ)^(1-δ)

def AlignedInput : Prop :=
  ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ ∀ᶠ w : ℕ in atTop,
    ∀ j : ℕ, w ≤ j → j ≤ 8*w →
    let N := j*w/3
    ∃ u g : ℕ → ℝ, Detects N (k/8) u g ∧ Energy N w u ((N:ℝ)^(1-k))

theorem align {w j : ℕ} (hw : 12 ≤ w) (hj : w ≤ j) :
    w ≤ j*w/3 ∧ 5*(2*(j*w/3)) ≤ 4*(j*w) ∧ 4*(j*w+w) ≤ 7*(2*(j*w/3)) := by
  have hbw : 12*w ≤ j*w := Nat.mul_le_mul_right w (hw.trans hj)
  omega

theorem absorb {k : ℝ} (hk : 0 < k) :
    ∀ᶠ w : ℕ in atTop, ∀ N : ℕ, w ≤ N →
      (1+4*Real.pi) * w / (N:ℝ)^(k/2) ≤ (w:ℝ)^(1-k/4) := by
  have ht : Tendsto (fun w : ℕ => (w:ℝ)^(k/4)) atTop atTop :=
    (tendsto_rpow_atTop (show 0<k/4 by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (1+4*Real.pi),eventually_ge_atTop (1:ℕ)] with w hc hw N hn
  have hx : 0 < (w:ℝ) := by exact_mod_cast (show 0<w by omega)
  have hy : (w:ℝ) ≤ N := by exact_mod_cast hn
  have hz := hx.trans_le hy
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)^(k/2))).mpr
  calc
    _ ≤ (w:ℝ)^(k/4) * w := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = (w:ℝ)^(1-k/4) * (w:ℝ)^(k/2) := by
      rw [← Real.rpow_add hx,show 1-k/4+k/2=k/4+1 by ring,Real.rpow_add hx,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hy (by positivity)) (by positivity)

theorem miss_eq (n : ℕ) : miss n ↔ n % 6 = 4 ∧
    ((range (n+1)).filter (fun p => chen p ∧ chen (n-p))).card = 0 := by
  have hr : (∃ p q, chen p ∧ chen q ∧ p+q=n) ↔
      ((range (n+1)).filter (fun p => chen p ∧ chen (n-p))).Nonempty := by
    constructor
    · rintro ⟨p,q,hp,hq,h⟩
      exact ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,(show q=n-p by omega) ▸ hq⟩⟩
    · rintro ⟨p,hp⟩
      obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
      have := mem_range.mp hp
      exact ⟨p,n-p,h₁,h₂,by omega⟩
  simp only [miss,hr,card_eq_zero,not_nonempty_iff_eq_empty]

theorem window_of_aligned {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hin : ∀ᶠ w : ℕ in atTop, ∀ j : ℕ, w ≤ j → j ≤ 8*w →
      (((Ico (j*w) (j*w+w)).filter miss).card:ℝ) ≤
        (1+4*Real.pi) * w / ((j*w/3:ℕ):ℝ)^(k/2)) : WindowClaim := by
  apply Conjectures.Cuts.Cut0f4531bfd70c9ff30e85b9bf
    Conjectures.Cuts.Taska571f1c3077acc5aaa440e63
    Conjectures.Cuts.Task55ca555399b62eda03aa00dc
    Conjectures.Cuts.Task4496d411004e70e6e084ab9b
  refine ⟨k/4,by positivity,by linarith,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hin,absorb hk,eventually_ge_atTop (12:ℕ)] with w hw hpow h12 j hj hj'
  have hn := (align h12 hj).1
  have hc := (hw j hj hj').trans (hpow _ hn)
  rw [Nat.add_mul,one_mul]
  have hf : (Ico (j*w) (j*w+w)).filter miss =
      (Ico (j*w) (j*w+w)).filter (fun n => n % 6 = 4 ∧
        ((range (n+1)).filter (fun p => chen p ∧ chen (n-p))).card = 0) :=
    filter_congr (fun n _ => miss_eq n)
  rw [hf] at hc
  exact hc

theorem window_of_input (h : AlignedInput) : WindowClaim := by
  obtain ⟨k,hk,hk1,hin⟩ := h
  apply window_of_aligned hk hk1
  filter_upwards [hin,eventually_ge_atTop (12:ℕ)] with w hw h12 j hj hj'
  obtain ⟨u,g,hd,he⟩ := hw j hj hj'
  obtain ⟨hn,hl,hh⟩ := align h12 hj
  exact localized_power (by omega : 1 ≤ w) (by omega : 0 < j*w/3) he hd hl hh

end ChenLocal
end
end
