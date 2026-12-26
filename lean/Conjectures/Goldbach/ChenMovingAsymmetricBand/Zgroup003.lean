import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup002
import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup001
import Mathlib

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SmallSide
section
/- Adapted from ChenSquareSample.ChenMinor.block_saving in
   Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d of chth1z, Apache-2.0.
   The rank is now chosen after the threshold. The other summand may
   live on a much larger scale. -/
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology
namespace ChenMoving

/- Admissibility and sign adapted from the verified ChenPrescribedProgressions. -/
theorem density_nonneg (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hr : ∀ p, p.Prime → localMass R p ≤ 4 / 5) : 0 ≤ density R z := by
  apply prod_nonneg
  intro p hp
  linarith only [hr p (Nat.prime_of_mem_primesLE hp)]

theorem admissible {n : ℕ} (hn : Nat.mod n 6 = 4) (p : ℕ) (hp : p.Prime) :
    (forbidden n p).card ≤ 4 ∧ localMass (forbidden n) p ≤ 4 / 5 := by
  have hcard : (forbidden n p).card ≤ 4 := by
    have h₁ := card_insert_le (0 : ZMod p) ({-2, (n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p))
    have h₂ := card_insert_le (-2 : ZMod p) ({(n : ZMod p), (n : ZMod p) + 2} : Finset (ZMod p))
    have h₃ := card_insert_le (n : ZMod p) ({(n : ZMod p) + 2} : Finset (ZMod p))
    simp only [card_singleton] at h₃
    unfold forbidden
    omega
  refine ⟨hcard, ?_⟩
  have hdec : 6 * (n / 6) + Nat.mod n 6 = n := Nat.div_add_mod n 6
  rw [hn] at hdec
  by_cases h2 : p = 2
  · subst p
    have nc : (n : ZMod 2) = 0 := (ZMod.natCast_eq_natCast_iff' n 0 2).mpr (by omega)
    have cc : (forbidden n 2).card = 1 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass, cc]
  by_cases h3 : p = 3
  · subst p
    have nc : (n : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' n 1 3).mpr (by omega)
    have cc : (forbidden n 3).card = 2 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass, cc]
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 5 ≤ p)
  change ((forbidden n p).card : ℝ) / (p : ℝ) ≤ 4 / 5
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < p) (by norm_num)]
  have hc : ((forbidden n p).card : ℝ) ≤ 4 := by exact_mod_cast hcard
  linarith

private theorem primes_eq (z : ℕ) : FareyBrun.primes z = z.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

private theorem gain_power {a ε : ℝ} (ha : 0<a) (he : 0<ε) :
    ∀ᶠ B : ℕ in atTop,∀ T w : ℕ,Nat.mod T 6=4 → w≤B →
      (B:ℝ)^(1-ε)≤a^2/128*(Real.log B)^2*B*density (forbidden T) w := by
  obtain ⟨c,hc,hV⟩ := euler_subpower (half_pos he)
  have ht := (tendsto_rpow_atTop (half_pos he)).comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B:ℝ)) atTop atTop)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B:ℝ)) atTop atTop)
  filter_upwards [ht.eventually_ge_atTop (128/(a^2*c)),hlog.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with B hbig hL hB T w hT hw
  have hx : 0<(B:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hV (forbidden T) B w hB hw (admissible hT)
  rw [primes_eq] at h
  change c*(B:ℝ)^(-(ε/2))≤density (forbidden T) w at h
  change 128/(a^2*c)≤(B:ℝ)^(ε/2) at hbig
  change 1≤Real.log (B:ℝ) at hL
  have h₁ := (div_le_iff₀ (mul_pos (sq_pos_of_pos ha) hc)).mp hbig
  have h₂ : 1≤a^2/128*c*(B:ℝ)^(ε/2) := by linarith only [h₁]
  have h₃ := one_le_pow₀ hL (n:=2)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  calc
    _ ≤ (B:ℝ)^(1-ε)*(a^2/128*c*(B:ℝ)^(ε/2)) := le_mul_of_one_le_right (Real.rpow_nonneg hx.le _) h₂
    _ = a^2/128*(B:ℝ)*(c*(B:ℝ)^(-(ε/2))) := by
      have h₄ : (B:ℝ)^(1-ε)*(B:ℝ)^(ε/2)=(B:ℝ)*(B:ℝ)^(-(ε/2)) := by
        calc
          _ = (B:ℝ)^((1:ℝ)+(-(ε/2))) := by rw [←Real.rpow_add hx]; congr 1; ring
          _ = _ := by rw [Real.rpow_add hx,Real.rpow_one]
      linear_combination (a^2/128*c)*h₄
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h₃ (show 0≤a^2/128*(B:ℝ)*(c*(B:ℝ)^(-(ε/2))) by positivity)]

private theorem tendsto_triple_nat : Tendsto (fun N : ℕ => 3*N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n≤3*a by omega))

def goodBlock (q : ℕ) (c : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ k ≤ 1/4 ∧ ∀ e : ℝ, 0 < e →
    ∀ᶠ N : ℕ in atTop,
      let B := 3*N
      let w := smallCut B q
      ∃ u : ℕ → ℝ, (∀ n ∉ Ioc N (2*N), u n = 0) ∧
        FourierBound (Ioc N (2*N)) u ((N:ℝ)^(1-k)) ∧
        ∀ T : ℕ, T % 6 = 4 → ∀ g : ℕ → ℝ, usable B w g →
          covered N T w (c*(rankAlpha q)^2) g →
          missing N T g → (N:ℝ)^(1-e) ≤ |pairValue T u g|

theorem small_side :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ →
      ∀ᶠ q : ℕ in atTop, goodBlock q c₀ := by
  classical
  obtain ⟨c₁,η,τ,K,hc₁,hη,hη',hτ,hτ',hpositive⟩ := positive_parameters
  refine ⟨c₁,hc₁,?_⟩
  intro c₀ hc₀ hcc
  obtain ⟨Cw,c,hCw,hc,hwindows⟩ := physical_block
  obtain ⟨C₀,D,hC₀,hphys⟩ := physical_presieve 2
  obtain ⟨U,s,hU,hmeans⟩ := mean_parameters
  let σ := τ/32
  have hσ : 0<σ := by dsimp only [σ]; positivity
  have hσ' : σ≤1/32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ,hκ,hκ',hmedium⟩ := medium_fourier hσ hσ'
  let b := D+3
  let A := U+Cw
  have hA : 1≤A := by dsimp only [A]; linarith only [hCw,hU]
  let j := min (κ/4) (min (η/16) (τ/16))
  have hj : 0<j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  filter_upwards [choose_rank hc hCw hc₀ hC₀ hA hj b s D] with q rank
  obtain ⟨hq,hθ,hθloss,hθ₁,hα,hα',hℓ,hℓγ,hℓj,hC,hδ,hδ',hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A*(q:ℝ)^s
  let G := 5*C^3
  let a := c₀*α^2
  let δ := rankError Cw c q
  have hCp : 0<C := zero_lt_one.trans_le hC
  have hG : 1≤G := by
    exact (one_le_pow₀ hC (n:=3)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have ha : 0<a := mul_pos hc₀ (sq_pos_of_pos hα)
  have hα₁ : α≤1 := by change 2*α<1/262144 at hα'; linarith only [hα']
  have hℓκ : ℓ<κ/4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ<η/16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ<τ/16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (α/2) (min (η/32) (τ/32))
  have hρ : 0<ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ<α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ≤η/32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ≤τ/32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ≤1/32 := by linarith only [hρη,hη']
  obtain ⟨W₀,hcore⟩ := hwindows hq hθloss hθ₁
  let W := max W₀ K
  have hW : W₀≤W := le_max_left ..
  have hWK : K≤W := le_max_right ..
  have hinc : U*(q:ℝ)^s≤C := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw≤C := (le_add_of_nonneg_left (zero_le_one.trans hU)).trans (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q:=q) (b:=b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k,hk,hk',hrows⟩ := fourier_rows (q:=q) (b:=b) (η:=η) (τ:=τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0<arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q≤1/128 := by unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q≤1/32 := by linarith only [hα']
  obtain ⟨v,hv,hv',hfour⟩ := block_fourier (q:=q) (b:=b) (η:=η) (τ:=τ) hk hk' hC hγ hγ' hα hα₂
  refine ⟨v,hv,hv',?_⟩
  intro e he
  let e' := min e (1/2)
  have he' : 0<e' := lt_min he (by norm_num)
  let ε := a^2/(256*(G+1))
  have hε : 0<ε := by dsimp only [ε,G]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W,tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q:=q) hη hη' hτ hτ' hα' K,hnum,hcore,hrows,hfour,
    tendsto_triple_nat.eventually hphys,
    tendsto_triple_nat.eventually (square_density hε),tendsto_triple_nat.eventually (gain_power ha he'),eventually_ge_atTop (5:ℕ)]
    with N sm sc sb₀ fs₀ physical rows fft hb₀ hs₀ hg₀ hN
  let B := 3*N
  let w := smallCut B q
  let z := roughCut B η
  let y := middleCut B τ
  let m := modelScalar B q η τ
  let L := Real.log B
  have hB : 1<B := by dsimp only [B]; omega
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hNB : N≤B := by dsimp only [B]; omega
  have hBplus : 2*N+2≤B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV' (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a*L≤ m :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (sq_nonneg α)) hL).trans
      (hpositive hB hα sm sc sb)
  let u := onBlock N (fun n => blockRaw B q b η τ n-blockCore B q b η τ n)
  have hw : 2≤w := (show 2≤ max W 3 from (by decide : 2≤3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0<z := (show 0<w by omega).trans_le sb.w_z
  refine ⟨u,fun n hn => ite_eq_right hn, hf.congr (fun n hn => (ite_eq_left hn).symm),?_⟩
  intro T hT g hg hcov hmiss
  let V := density (forbidden T) w
  have hV : 0≤V := density_nonneg _ _ (fun p hp => (admissible hT p hp).2)
  have hdebit := hb₀ T w b q (partners B T w) α δ hT hw sm.cutoffB (le_refl b) (Subset.rfl) hα hα₁ sm.small_log hδ
  have hsquare := hs₀ T z w hT (sb.w_z.trans sb.z_B) sb.z_min
  have hmargin := margin (N:=N) (B:=B) (T:=T) (w:=w) (z:=z) (b:=b) (K:=q) (D:=D) C C₀ G a δ α m
    hBplus rfl hz hL hCp.le hG ha.le hδ hm hV hdebit hsquare hbudget g hg hcov
  have hd := detected hg hmiss
    (lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx)
    hmargin
  have hg' : (B:ℝ)^(1-e')≤a^2/128*L^2*(B:ℝ)*V := hg₀ T w hT (sb.w_z.trans sb.z_B)
  have hNp : (N:ℝ)^(1-e)≤(B:ℝ)^(1-e') := (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega : 1≤N))
    (sub_le_sub_left (min_le_left ..) 1)).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB)
    (show 0≤1-e' by have ht : e'≤1/2 := min_le_right ..; linarith only [ht]))
  exact (hNp.trans hg').trans hd

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APResidues
section
noncomputable section
open Finset ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open ChenSquareSample.BrunCut
open scoped Classical
namespace ChenMoving.AP

def omitted (T p : ℕ) := (forbidden T p).erase 0

theorem primes_eq (z : ℕ) : FareyBrun.primes z=z.primesLE := by
  ext p
  simp only [FareyBrun.primes,mem_filter,mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩

theorem conditional_mass (T p : ℕ) (hp : p.Prime) :
    1-mass (omitted T) p=(1-localMass (forbidden T) p) * (1+1/((p:ℝ)-1)) := by
  have h₀ : (0:ZMod p) ∈ forbidden T p := mem_insert_self ..
  have hsize : ((omitted T p).card:ℝ)+1 = (forbidden T p).card := by
    exact_mod_cast card_erase_add_one h₀
  have hp' : (1:ℝ)<p := Nat.one_lt_cast.mpr hp.one_lt
  have ha : (p:ℝ) ≠ 0 := by linarith
  have hb : (p:ℝ)-1 ≠ 0 := by linarith
  rw [mass,localMass,Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one,←hsize]
  field_simp
  ring

theorem reduced_mass {T p : ℕ} (hT : T % 6=4) (hp : p.Prime) :
    mass (omitted T) p ≤ localMass (forbidden T) p := by
  have hd := (ChenMoving.admissible hT p hp).2
  have hu : (1:ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hv : 1≤1+1/((p:ℝ)-1) := le_add_of_nonneg_right (one_div_nonneg.mpr (by linarith))
  have h := le_mul_of_one_le_right (show 0 ≤ 1-localMass (forbidden T) p by linarith) hv
  rw [←conditional_mass T p hp] at h
  linarith

theorem omitted_ok {T : ℕ} (hT : T % 6=4) (z : ℕ) : admissible z (omitted T) := by
  constructor
  · intro p hp _ a ha
    have : Fact p.Prime := ⟨hp⟩
    exact isUnit_iff_ne_zero.mpr (mem_erase.mp ha).1
  intro p hp _
  obtain ⟨hc,hm⟩ := ChenMoving.admissible hT p hp
  have h := reduced_mass hT hp
  exact ⟨h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg p)),h.trans hm⟩

theorem volume_eq (z T : ℕ) :
    volume z (omitted T) = density (forbidden T) z * primeProduct z.primesLE := by
  rw [volume,primes_eq,density,primeProduct,←prod_mul_distrib]
  exact prod_congr rfl fun p hp => conditional_mass T p (Nat.prime_of_mem_primesLE hp)

theorem volume_lower {T : ℕ} (hT : T % 6=4) (z : ℕ) :
    density (forbidden T) z * Real.log ((z:ℝ)+1) ≤ volume z (omitted T) := by
  rw [volume_eq]
  exact mul_le_mul_of_nonneg_left (log_le_prime_product z)
    (ChenMoving.density_nonneg _ _ (fun p hp => (ChenMoving.admissible hT p hp).2))

theorem clean_factors {z T n : ℕ} (hn : n.Prime) (hz : z<n) (ht : n≤T)
    (hc : clean z (omitted T) n) :
    Clean z n ∧ Clean z (n+2) ∧ Clean z (T-n) ∧ Clean z (T-n+2) := by
  have he (p) (hp : p ∈ z.primesLE) :
      (n:ZMod p) ≠ 0 ∧ (n:ZMod p) ≠ -2 ∧ (n:ZMod p) ≠ T ∧ (n:ZMod p) ≠ T+2 := by
    have hx : (n:ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro h
      rcases (Nat.dvd_prime hn).mp h with h|h
      · exact (Nat.prime_of_mem_primesLE hp).ne_one h
      · exact (Nat.mem_primesLE.mp hp).1.not_gt (h.symm ▸ hz)
    have h : (n:ZMod p) ∉ forbidden T p :=
      fun h => hc p (by rwa [primes_eq]) (mem_erase.mpr ⟨hx,h⟩)
    simpa only [forbidden,mem_insert,mem_singleton,not_or] using h
  refine ⟨fun p hp h => (he p hp).1 ((ZMod.natCast_eq_zero_iff ..).mpr h),?_,?_,?_⟩
  · intro p hp h
    have h' := (ZMod.natCast_eq_zero_iff (n+2) p).mpr h
    rw [Nat.cast_add,Nat.cast_ofNat] at h'
    exact (he p hp).2.1 (eq_neg_of_add_eq_zero_left h')
  · intro p hp h
    have h' := (ZMod.natCast_eq_zero_iff (T-n) p).mpr h
    rw [Nat.cast_sub ht] at h'
    exact (he p hp).2.2.1 (sub_eq_zero.mp h').symm
  · intro p hp h
    have h' := (ZMod.natCast_eq_zero_iff (T-n+2) p).mpr h
    rw [Nat.cast_add,Nat.cast_sub ht,Nat.cast_ofNat,sub_add_eq_add_sub] at h'
    exact (he p hp).2.2.2 (sub_eq_zero.mp h').symm

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.APRow
section
noncomputable section
open Finset ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.ChenSieve
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier
open MathlibNt.SieveTheory.LinearSieve
open scoped Classical
namespace ChenMoving.AP

def coefficients (r : Row) (u : Bool) (z : ℕ) := rosser u (r.modulus z) r.D

theorem coeff_small (r : Row) (u : Bool) (z d : ℕ) : |coefficients r u z d| ≤ 1 := by
  cases u <;> simp [coefficients,rosser]
  · exact abs_lowerRosserWeight_le_one ..
  · exact abs_upperRosserWeight_le_one ..

theorem coeff_support (r : Row) (u : Bool) (z d : ℕ) (h : coefficients r u z d ≠ 0) :
    d∈(r.modulus z).divisors ∧ d<r.D := by
  cases u
  · change lowerRosserWeight _ _ d ≠ 0 at h
    unfold lowerRosserWeight at h
    split_ifs at h <;> simp_all
  · change upperRosserWeight _ _ d ≠ 0 at h
    unfold upperRosserWeight at h
    split_ifs at h <;> simp_all

theorem coeff_mean (r : Row) (u : Bool) {z : ℕ} (hz : 2≤z) :
    realMean r.D (coefficients r u z) = r.mean u z :=
  real_mean_eq (r.odd hz) _ (coeff_support r u z)

theorem coeff_prime (r : Row) (u : Bool) {z d p : ℕ}
    (hc : coefficients r u z d ≠ 0) (hp : p.Prime) (hd : p ∣ d) : z<p ∧ p<r.stop := by
  have h' := (Nat.mem_divisors.mp (coeff_support r u z d hc).1).1
  have he := (r.factors z p).mp (Nat.mem_primeFactors.mpr
    ⟨hp,hd.trans h',(r.squarefree z).ne_zero⟩)
  exact ⟨he.1,he.2.1⟩

theorem coeff_bounded (r : Row) (u : Bool) (z : ℕ) {M : ℝ} (hm : 1≤M) :
    bounded z r.D (coefficients r u z) M := by
  refine ⟨zero_le_one.trans hm,fun d _ => ⟨(coeff_small r u z d).trans hm,?_⟩⟩
  intro hc p hp hl
  exact hp.coprime_iff_not_dvd.mpr (fun h => hl.not_gt (coeff_prime r u hc hp h).1)

def promote (p : ℕ) (w : ℕ → ℝ) (d : ℕ) := if p∣d then w (d/p) else 0

theorem promote_sum (p D : ℕ) (w f : ℕ → ℝ) (hp : 0<p) :
    (∑ d ∈ Icc 1 D, promote p w d * f d) =
      ∑ d ∈ Icc 1 (D/p), w d * f (p*d) := by
  simp only [promote,ite_mul,zero_mul,←sum_filter]
  symm
  refine sum_bij' (fun d _ => p*d) (fun d _ => d/p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd,hD⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hd,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hD⟩,dvd_mul_right ..⟩
  · intro d hd
    obtain ⟨hd,hpd⟩ := mem_filter.mp hd
    obtain ⟨hd,hD⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd hpd) hp,Nat.div_le_div_right hD⟩
  · exact fun d _ => Nat.mul_div_cancel_left d hp
  · exact fun d hd => Nat.mul_div_cancel' (mem_filter.mp hd).2
  · intro d _
    rw [Nat.mul_div_cancel_left d hp]

end ChenMoving.AP
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundProduct
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open ChenSquareSample ChenSquareSample.ChenSieve ChenSquareSample.ChenMinor
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
variable {Z k D : ι → ℕ} {t x y : ℝ} {u : Bool}

def expC := exp eulerMascheroniConstant
theorem expC_pos : 0<expC := exp_pos _

def normal (X : ℝ) (z : ℕ) := expC * log (z+1:ℕ) / log X

theorem normal_pos {X : ℝ} {z : ℕ} (hx : 1<X) (hz : 2≤z) : 0<normal X z :=
  div_pos (mul_pos expC_pos (log_pos (by exact_mod_cast (by omega : 1<z+1)))) (log_pos hx)

def relative (z k : ℕ) :=
  localProduct (bandModulus (z+1) k)*log k / log (z+1:ℕ)

theorem relative_limit (hz : Tendsto Z s.l atTop) (hk : ∀ᶠ i in s.l,Z i<k i) :
    Tendsto (fun i => relative (Z i) (k i)) s.l (𝓝 1) := by
  have hh (ε : ℝ) (hε : 0<ε) :
      ∀ᶠ i in s.l, 1/(1+ε) ≤ relative (Z i) (k i) ∧ relative (Z i) (k i) ≤ 1+ε := by
    obtain ⟨A,hA⟩ := eventually_atTop.mp (band_log_ratio hε)
    filter_upwards [hk,hz.eventually_ge_atTop A,hz.eventually_ge_atTop 2] with i h ha ht
    have hp := log_pos (show 1<((Z i+1:ℕ):ℝ) by exact_mod_cast (by omega : 1<Z i+1))
    obtain ⟨h₁,h₂⟩ := hA _ (show A≤Z i+1 by omega) _ h
    refine ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr h₂⟩
    rwa [div_mul_eq_mul_div,one_mul]
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hd : Tendsto (fun ε : ℝ => 1/(1+ε)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (show ContinuousAt (fun ε : ℝ => (1:ℝ)/(1+ε)) 0 by fun_prop (disch:=norm_num)).continuousWithinAt
        (s:=Set.Ioi 0) |>.tendsto
    obtain ⟨ε,hε,h⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
      (hd.eventually (lt_mem_nhds hr))).exists
    filter_upwards [hh ε hε] with i hi using lt_of_lt_of_le h hi.1
  · intro r hr
    filter_upwards [hh ((r-1)/2) (by linarith)] with i hi
    linarith only [hi.2,hr]

theorem product_limit (hz : Tendsto Z s.l atTop) (hz' : Count s Z 0)
    (hk : Count s k x) (hx : 0<x) :
    Tendsto (fun i => localProduct (bandModulus (Z i+1) (k i)) / normal (s.X i) (Z i)) s.l
      (𝓝 (1 / (expC*x))) := by
  refine ((relative_limit hz (hz'.lt hk hx)).div
    (hk.rate.lim.const_mul expC) (mul_pos expC_pos hx).ne').congr' ?_
  filter_upwards [s.high,(s.c 1).lt hk hx,hz.eventually_ge_atTop 2] with i hi h h'
  have ht := log_pos (show (1:ℝ)<k i by exact_mod_cast h)
  unfold normal relative
  have hX := log_pos hi
  have hz₁ := log_pos (show 1<((Z i+1:ℕ):ℝ) by exact_mod_cast (by omega : 1<Z i+1))
  have hc := expC_pos
  simp only [Pi.div_apply]
  field_simp

def sg (u : Bool) : ℝ := if u then 1 else -1
@[simp] theorem sgt : sg true = 1 := rfl
@[simp] theorem sgf : sg false = -1 := rfl
@[simp] theorem opposite (u : Bool) : sg (!u) = -sg u := by cases u <;> simp

def factor (u : Bool) (x : ℝ) :=
  if u then suzukiContinuousUpperFactor x else suzukiContinuousLowerFactor x

def valid (u : Bool) (t : ℝ) := 3/2≤t ∧ (u=false → 2≤t)


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundMean
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open ChenSquareSample ChenSquareSample.ChenSieve ChenSquareSample.ChenMinor
open ChenSquareSample.RosserPacking ChenSquareSample.SieveFourier AP
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
variable {Z k D : ι → ℕ} {t x y : ℝ} {u : Bool}

def tier (n : ℕ) (t : ℝ) := ⌈(n:ℝ)^t⌉₊
def scheme (n : ℕ) (t : ℝ) : Row := ⟨tier n t,n⟩

theorem tier_large (ht : 0<t) (n : ℕ) : n≤⌈(tier n t:ℝ)^(1/t)⌉₊ := by
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) t)
    (Nat.le_ceil _) (show 0≤1/t by positivity)
  rw [one_div,Real.rpow_rpow_inv (Nat.cast_nonneg n) ht.ne'] at hr
  rw [one_div]
  exact_mod_cast hr.trans (Nat.le_ceil _)

theorem lower_tier {n : ℕ} (hn : 1≤n) (ht : 1≤t) : n≤tier n t := by
  exact_mod_cast (Real.self_le_rpow_of_one_le (show (1:ℝ)≤n by exact_mod_cast hn)
    ht).trans (Nat.le_ceil _)

theorem tier_rate (hk : Count s k x) (hx : 0<x) (ht : 0<t) :
    Count s (fun i => tier (k i) t) (t*x) :=
  (hk.rate.real t).ceil (((hk.rate.real t).grow (mul_pos ht hx)).eventually_ge_atTop 1)

theorem joint_mean (ht : valid u t) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ D : ℕ in atTop,∀ k z : ℕ,2≤z → 2≤k → k≤⌈(D:ℝ)^(1/t)⌉₊ →
    sg u * (Row.mk D k).mean u z ≤
    (sg u*factor u t+ε) * localProduct (bandModulus (z+1) k) := by
  cases u
  · filter_upwards [full_lower hε (ht.2 rfl)] with D h k z hz hk hd
    let r : Row := ⟨D,k⟩
    have hh := h _ (r.squarefree z)
      (fun p hp => hz.trans_lt ((r.factors z p).mp hp).1)
      (hk.trans hd) (fun p hp => ((r.factors z p).mp hp).2.1.trans_le hd)
    change -1 * divisorMean _ (lowerRosserWeight (r.modulus z) D) ≤
      (-1*suzukiContinuousLowerFactor t+ε)*localProduct (r.modulus z)
    linarith only [hh]
  · filter_upwards [full_upper hε ht.1] with D h k z hz hk hd
    let r : Row := ⟨D,k⟩
    rw [sgt,one_mul,one_mul]
    exact h _ (r.squarefree z)
      (fun p hp => hz.trans_lt ((r.factors z p).mp hp).1)
      (hk.trans hd) (fun p hp => ((r.factors z p).mp hp).2.1.trans_le hd)

theorem signed_mean (hz : Tendsto Z s.l atTop) (hz' : Count s Z 0)
    (hk : Count s k x) (hx : 0<x) (ht : valid u t) :
    Below s (fun i => sg u * (scheme (k i) t).mean u (Z i) / normal (s.X i) (Z i))
      (sg u * factor u t / (expC*x)) := by
  let h := fun r : ℝ => (sg u*factor u t+r)*(1/(expC*x))
  rw [show sg u * factor u t / (expC*x)=h 0 by dsimp [h];ring]
  apply approach (h:=h) (by unfold h;fun_prop)
  intro ε hε
  have h₁ := limit ((product_limit hz hz' hk hx).const_mul (sg u*factor u t+ε))
  have ht₁ : 0<t := by linarith [ht.1]
  refine h₁.le ?_
  filter_upwards [s.high,hz.eventually_ge_atTop 2,(diverge hk hx).eventually_ge_atTop 2,
    (diverge (tier_rate hk hx ht₁) (mul_pos ht₁ hx)).eventually (joint_mean ht hε)]
    with i hi hz₁ hk₁ hD
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (hD _ _ hz₁ hk₁ (tier_large ht₁ _)) (normal_pos hi hz₁).le


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundTheta
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens

def theta (X : ℝ) (k : ℕ) := (∑ p∈(k-1).primesLE,log p/(p:ℝ))/log X

theorem jump (X : ℝ) {p : ℕ} (hp : 0<p) :
    theta X (p+1) - theta X p = if p.Prime then log p/log X/p else 0 := by
  unfold theta
  rw [Nat.add_sub_cancel]
  have he : p.primesLE = if p.Prime then insert p (p-1).primesLE else (p-1).primesLE := by
    simpa [Nat.sub_add_cancel hp] using Nat.primesLE_succ (p-1)
  rw [he]
  split
  · rw [sum_insert (by simp [Nat.mem_primesLE];omega)]
    ring
  · ring

theorem minus_count (hm : Count s m a) (ha : 0<a) : Count s (fun i => m i-1) a := by
  refine (hm.rate.smul (show (0:ℝ)<1/2 by norm_num)).squeeze hm.rate ?_ ?_
  · filter_upwards [(s.c 1).lt hm ha] with i hi
    rw [Nat.cast_sub hi.le,Nat.cast_one]
    linarith only [show (2:ℝ)≤ m i by exact_mod_cast hi]
  exact Eventually.of_forall fun _ => Nat.cast_le.mpr (Nat.sub_le _ _)

theorem theta_limit (hm : Count s m a) (ha : 0<a) :
    Tendsto (fun i => theta (s.X i) (m i)) s.l (𝓝 a) := by
  let n := fun i => m i-1
  have hn : Count s n a := minus_count hm ha
  obtain ⟨C,hC,h⟩ := mertensFirst
  have hl := hn.rate.lim.sub (s.logs.const_div_atTop C)
  have hu := hn.rate.lim.add (s.logs.const_div_atTop C)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have he : ∀ᶠ i in s.l,log (n i)/log (s.X i) - C/log (s.X i) ≤ theta (s.X i) (m i) ∧
      theta (s.X i) (m i) ≤ log (n i)/log (s.X i) + C/log (s.X i) := by
    filter_upwards [s.high,(diverge hn ha).eventually_ge_atTop 2] with i hi hi'
    have hb := h (n i) (by exact_mod_cast hi')
    have hh : primesUpTo (n i)=(n i).primesLE := by ext p; simp [Nat.mem_primesLE,and_comm]
    rw [Nat.floor_natCast,hh,abs_le] at hb
    rw [← sub_div,←add_div]
    change _≤(∑ p∈(n i).primesLE,log p/(p:ℝ))/log (s.X i) ∧
      (∑ p∈(n i).primesLE,log p/(p:ℝ))/log (s.X i)≤_
    constructor <;> apply div_le_div_of_nonneg_right _ (log_pos hi).le <;> linarith only [hb.1,hb.2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

theorem choose_event {α : Type*} [Nonempty α] {P : ι → α → Prop}
    (h : ∀ᶠ i in s.l,∃ x,P i x) : ∃ x : ι → α,∀ᶠ i in s.l,P i (x i) := by
  have he (i) : ∃ x,(∃ x,P i x) → P i x := by
    by_cases ht : ∃ x,P i x
    · exact ⟨ht.choose,fun _ => ht.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun h => (ht h).elim⟩
  choose x hx using he
  exact ⟨x,h.mono hx⟩


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.BoundSlope
section
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate Real
namespace ChenMoving.Bound

open Filter Topology Real
open Mellin
variable {ι : Type*} {s : Scale ι} {a b c : ℝ} {f g : ι → ℝ} {m n : ι → ℕ}
variable {G J : ℝ → ℝ} {p : ι → ℕ}

structure Path (G J : ℝ → ℝ) : Prop where
  slope : ∀ x,0<x → HasDerivAt G (J x) x
  cont : ∀ x,0<x → ContinuousAt J x

def step (G : ℝ → ℝ) (X : ℝ) (p : ℕ) :=
  G (theta X (p+1)) - G (theta X p)

theorem Path.rate (h : Path G J) (hp : Count s p a)
    (ha : 0<a) (hf : ∀ᶠ i in s.l,(p i).Prime) :
    Tendsto (fun i => ((p i:ℝ)-1)*step G (s.X i) (p i)) s.l (𝓝 (a*J a)) := by
  let lo := fun i => theta (s.X i) (p i)
  let hi := fun i => theta (s.X i) (p i+1)
  have hl : Tendsto lo s.l (𝓝 a) := theta_limit hp ha
  have hu : Tendsto hi s.l (𝓝 a) :=
    theta_limit ((hp.add (s.c 1)).adjust (max_eq_left ha.le)) ha
  have hq : ∀ᶠ i in s.l,∃ z∈Set.Ioo (lo i) (hi i),
      G (hi i)-G (lo i)=J z*(hi i-lo i) := by
    filter_upwards [hf,s.high,hl.eventually (lt_mem_nhds ha)] with i h₁ h₂ h₃
    have hlt : lo i<hi i := by
      apply sub_pos.mp
      dsimp only [lo,hi]
      rw [jump _ h₁.pos,if_pos h₁]
      exact div_pos (div_pos (log_pos (by exact_mod_cast h₁.one_lt)) (log_pos h₂))
        (Nat.cast_pos.mpr h₁.pos)
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope G J hlt
      (fun y hy => (h.slope y (lt_of_lt_of_le h₃ hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => h.slope y (lt_trans h₃ hy.1))
    exact ⟨c,hc,((eq_div_iff (sub_pos.mpr hlt).ne').mp he).symm⟩
  obtain ⟨z,hz⟩ := choose_event hq
  have hc := tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=z) hl hu
    (hz.mono fun _ h => h.1.1.le) (hz.mono fun _ h => h.1.2.le)
  have hi₀ : Tendsto (fun i => 1-(p i:ℝ)⁻¹) s.l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp (hp.rate.grow ha))
  have hh := (hp.rate.lim.mul hi₀).mul ((h.cont _ ha).tendsto.comp hc)
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [hz,hf] with i h' h₁
  change _ = ((p i:ℝ)-1)*(G (hi i)-G (lo i))
  rw [h'.2]
  simp only [Pi.mul_apply,Function.comp_apply,lo,hi,jump _ h₁.pos,if_pos h₁]
  have hx : (p i:ℝ)≠0 := (Nat.cast_pos.mpr h₁.pos).ne'
  field_simp
  <;> ring


end ChenMoving.Bound
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.IntegerMatrix
section
/- Integer determinant arithmetic for the near-pair count. -/
namespace ChenMoving.Box

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

theorem Mat.ext {x y : Mat} (h0 : x.a=y.a) (h1 : x.b=y.b) (h2 : x.c=y.c) (h3 : x.d=y.d) : x=y := by
  cases x
  cases y
  simp_all

namespace Mat

def det (A : Mat) := A.a*A.d - A.b*A.c
def tr (A : Mat) := A.a + A.d
def adj (A : Mat) : Mat := ⟨A.d,-A.b,-A.c,A.a⟩
def mul (A B : Mat) : Mat :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩
def smul (k : ℤ) (A : Mat) : Mat := ⟨k*A.a,k*A.b,k*A.c,k*A.d⟩
def diff (B A : Mat) : Mat := ⟨B.a-A.a,B.b-A.b,B.c-A.c,B.d-A.d⟩
def rel (A B : Mat) : Mat := (B.diff A).mul A.adj

theorem det_adj (A : Mat) : A.adj.det = A.det := by
  simp only [adj,det];ring

theorem det_mul (A B : Mat) : (A.mul B).det = A.det * B.det := by
  simp only [mul,det];ring

theorem mul_assoc (A B C : Mat) : (A.mul B).mul C = A.mul (B.mul C) := by
  apply Mat.ext <;> simp only [mul] <;> ring

theorem mul_adj_cancel (A B : Mat) : (B.mul A.adj).mul A = B.smul A.det := by
  apply Mat.ext <;> simp only [adj,mul,smul,det] <;> ring

theorem adj_mul_cancel (A B : Mat) : A.adj.mul (A.mul B) = B.smul A.det := by
  apply Mat.ext <;> simp only [adj,mul,smul,det] <;> ring

theorem smul_inj {k : ℤ} (hk : k ≠ 0) {A B : Mat} (h : A.smul k = B.smul k) : A = B := by
  apply Mat.ext
  · exact mul_left_cancel₀ hk (congrArg Mat.a h)
  · exact mul_left_cancel₀ hk (congrArg Mat.b h)
  · exact mul_left_cancel₀ hk (congrArg Mat.c h)
  · exact mul_left_cancel₀ hk (congrArg Mat.d h)

theorem mul_left_inj {M A B : Mat} (hm : M.det ≠ 0) (h : M.mul A = M.mul B) : A=B := by
  have he := congrArg M.adj.mul h
  rw [adj_mul_cancel,adj_mul_cancel] at he
  exact smul_inj hm he

theorem diff_inj {A B C : Mat} (h : B.diff A = C.diff A) : B=C := by
  apply Mat.ext
  · exact sub_left_inj.mp (congrArg Mat.a h)
  · exact sub_left_inj.mp (congrArg Mat.b h)
  · exact sub_left_inj.mp (congrArg Mat.c h)
  · exact sub_left_inj.mp (congrArg Mat.d h)

theorem tr_rel {A B : Mat} (h : A.det = B.det) : (A.rel B).tr = -(B.diff A).det := by
  simp only [tr,rel,adj,mul,diff,det] at *
  linear_combination -h

theorem det_rel (A B : Mat) : (A.rel B).det = (B.diff A).det*A.det := by
  rw [rel,det_mul,det_adj]

theorem rel_mul (A B : Mat) : (A.rel B).mul A = (B.diff A).smul A.det :=
  mul_adj_cancel ..

theorem rel_right_inj {A B C : Mat} (hA : A.det ≠ 0) (h : A.rel B = A.rel C) : B=C := by
  have he := congrArg (fun M : Mat => M.mul A) h
  rw [rel_mul,rel_mul] at he
  exact diff_inj (smul_inj hA he)

theorem pair_inj {A B A' B' : Mat} (hA : A.det = A'.det) (hk : A.det ≠ 0)
    (hx : (B.diff A).det ≠ 0)
    (hm : A.rel B = A'.rel B') (hc : B.diff A = B'.diff A') : (A,B) = (A',B') := by
  have h := rel_mul A B
  rw [hc,hA,← rel_mul,←hm] at h
  have e := mul_left_inj (M:=A.rel B) (by rw [det_rel]; exact mul_ne_zero hx hk) h
  subst A'
  rw [diff_inj hc]

theorem cross_id {A B A' B' : Mat} (h : A.rel B = A'.rel B') :
    (B.diff A).mul (A.adj.mul A') = (B'.diff A').smul A'.det := by
  rw [←mul_assoc]
  exact (congrArg (fun M : Mat => M.mul A') h).trans (rel_mul ..)

theorem rel_factor {A B : Mat} {k t : ℤ} (hA : A.det=k) (hB : B.det=k)
    (ht : (B.diff A).det=t) :
    (A.rel B).b*(A.rel B).c = (A.rel B).a*(-t-(A.rel B).a)-t*k := by
  have h := tr_rel (hA.trans hB.symm)
  rw [ht,tr] at h
  have hd := det_rel A B
  rw [ht,hA,det] at hd
  rw [show -t-(A.rel B).a=(A.rel B).d by omega]
  linear_combination -hd

end Mat
end ChenMoving.Box
end
