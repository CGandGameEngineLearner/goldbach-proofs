import Conjectures.Goldbach.ChenMovingAsymmetricBand.Zgroup026

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.LargeSide
section
/- Interval version of the four-form presieve. Adapted from
   Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d of chth1z, Apache-2.0. -/
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology
namespace ChenMoving

private theorem tendsto_triple_nat : Tendsto (fun N : ℕ => 3*N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n≤3*a by omega))


def largeBlock (q : ℕ) (c : ℝ) : Prop :=
  ∃ k : ℝ, 0 < k ∧ k ≤ 1/4 ∧ ∀ e : ℝ, 0 < e →
    ∀ᶠ N : ℕ in atTop,
      let B := 3*N
      let w := smallCut B q
      ∃ u : ℕ → ℝ, (∀ n ∉ Ioc N (2*N), u n = 0) ∧
        FourierBound (Ioc N (2*N)) u ((N:ℝ)^(1-k)) ∧
        ∀ H T : ℕ, B^4 ≤ H^7 → N+2*H<T → T≤2*N+H → T % 6=4 →
          ¬ many (c*(rankAlpha q)^2) H T w →
            (H:ℝ)^(1-e) ≤ |pairValue T u (roughWeight (2*H) w)|

theorem large_side :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ →
      ∀ᶠ q : ℕ in atTop, largeBlock q c₀ := by
  classical
  obtain ⟨c₁,η,τ,K,hc₁,hη,hη',hτ,hτ',hpositive⟩ := positive_parameters
  refine ⟨min c₁ 1,lt_min hc₁ one_pos,?_⟩
  intro c₀ hc₀ hcc₀
  obtain ⟨hcc,hc₀'⟩ := le_min_iff.mp hcc₀
  obtain ⟨Cw,c,hCw,hc,hwindows⟩ := physical_block
  obtain ⟨C₀,D,hC₀,hphys⟩ := short_presieve 2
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
  let ε := a^2/(256*(G+1))
  have hε : 0<ε := by dsimp only [ε,G]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W,tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q:=q) hη hη' hτ hτ' hα' K,hnum,hcore,hrows,hfour,
    uniform_length hphys,uniform_length (short_square_density hε),
    uniform_length (rel_floor he (show 0<a/16 by positivity)),uniform_length (eventually_ge_atTop (2:ℕ)),
    uniform_length cross_model,eventually_ge_atTop (5:ℕ),
    tendsto_triple_nat.eventually ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)]
    with N sm sc sb₀ fs₀ physical rows fft hb₀ hs₀ hg₀ hH₀ hmodel hN hLlarge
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

  intro H T hBH hl hu hT hpoor
  have hH : 2≤H := hH₀ H hBH
  have hHB : H≤B := by dsimp only [B]; omega
  have hcut := short_cut hBH hH hα hα'
  have hwH := hcut.trans ((FareyBrun.cut_le_sqrt H 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self H))
  have hlog : α*Real.log ((H:ℝ)+3)≤Real.log (w:ℝ) := (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hHB) 3)) hα.le).trans sm.small_log
  have hZ : T-2*H+H+2<H^2 := (show T-2*H+H+2 ≤ B by omega).trans_lt (smaller hBH hH)
  have hV : 0≤density (forbidden T) w := density_nonneg _ _ (fun p hp => (admissible hT p hp).2)
  have hdebit := hb₀ H hBH T w b q (T-2*H) (strip H (T-2*H) T w) α δ hZ hT hw hcut
    (le_refl b) Subset.rfl hα hα₁ hlog hδ
  have hsquare := hs₀ H hBH T w B z hT hwH hHB hBH sb.z_min
  have ha' : a≤1 := (mul_le_of_le_one_left (sq_nonneg α) hc₀').trans (pow_le_one₀ hα.le hα₁)
  have hd := large_margin (N:=N) (B:=B) (T:=T) (H:=H) (w:=w) (z:=z) (b:=b) (K:=q) (D:=D)
    C C₀ G a δ α m hBplus hl hu hz hL hCp.le hG ha.le ha' hδ hm hV hdebit hsquare hbudget
    (hmodel H hBH N T w hcut hl hu hT) u
    (lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx) hpoor
  apply le_trans _ hd
  have hHp : 0<(H:ℝ) := Nat.cast_pos.mpr (by omega)
  change 1≤Real.log B at hLlarge
  rw [sub_eq_add_neg,Real.rpow_add hHp,Real.rpow_one]
  calc
    _ ≤ (H:ℝ)*(a/16*density (forbidden T) w) :=
      mul_le_mul_of_nonneg_left (hg₀ H hBH T w hT hwH) hHp.le
    _ = a/16*H*density (forbidden T) w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hLlarge) (Nat.cast_nonneg _)) hV

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Unified
section
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel SieveFourier ChenSieve
open scoped Classical Topology

namespace ChenMoving

theorem density_compare :
    ∃ K : ℝ, 0<K ∧ ∀ q N H T : ℕ, H≤N → 2≤H → (3*N)^4≤H^7 → T % 6=4 →
      density (forbidden T) (smallCut (3*H) q) ≤ K*density (forbidden T) (smallCut (3*N) q) := by
  obtain ⟨C,hC,hband⟩ := prime_product_band
  have hc : 0<C := zero_lt_one.trans_le hC
  refine ⟨(2*C)^20,by positivity,?_⟩
  intro q N H T hHN hH hBH hT
  let a := 2*rankAlpha q
  let z := smallCut (3*N) q
  let y := smallCut (3*H) q
  have ha : 0≤a := by unfold a rankAlpha; positivity
  have hyz : y≤z := Nat.floor_mono
    (Real.rpow_le_rpow (by positivity : (0:ℝ)≤(3*H:ℕ)) (Nat.cast_le.mpr (Nat.mul_le_mul_left 3 hHN)) ha)
  have hzy : (z:ℝ)+1 ≤ ((y:ℝ)+1)^2 := by
    have hpow : (3*N:ℕ) ≤ (3*H:ℕ)^2 := (smaller hBH hH).le.trans (Nat.pow_le_pow_left (by omega) _)
    have hz : (z:ℝ) < ((y:ℝ)+1)^2 := by
      calc
        _ ≤ ((3*N:ℕ):ℝ)^a := Nat.floor_le (by positivity)
        _ ≤ (((3*H:ℕ):ℝ)^2)^a := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) ha
        _ = (((3*H:ℕ):ℝ)^a)^2 := by
          rw [←Real.rpow_natCast_mul (by positivity : (0:ℝ)≤(3*H:ℕ)),←Real.rpow_mul_natCast (by positivity : (0:ℝ)≤(3*H:ℕ)),mul_comm _ a]
        _ < _ := pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by decide)
    have hz' : z+1≤(y+1)^2 := Nat.succ_le_of_lt (by exact_mod_cast hz)
    exact_mod_cast hz'
  have hp : primeProduct (z.primesLE \ y.primesLE) ≤ 2*C := by
    apply (hband z y hyz).trans
    have hy : 0≤Real.log ((y:ℝ)+1) := Real.log_nonneg (by simp)
    apply (div_le_iff₀ (by linarith only [hy])).mpr
    have hlo := Real.log_le_log (by positivity) hzy
    rw [Real.log_pow] at hlo
    push_cast at hlo
    linarith only [mul_le_mul_of_nonneg_left hlo hc.le,hc]
  have hh := product_one_le (z.primesLE \ y.primesLE) (fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hv := density_nonneg (forbidden T) z (fun p hp => (admissible hT p hp).2)
  apply (density_cut _ hyz (admissible hT)).trans
  rw [mul_comm ((2*C)^20)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hh) hp _) hv

theorem compare_counts {K c c' : ℝ} (hc : 0<c) (hc' : 0<c') (hcc : c*K≤c')
    {q N H T : ℕ} (hHN : H≤N) (hT : T % 6=4)
    (hr : density (forbidden T) (smallCut (3*H) q) ≤ K*density (forbidden T) (smallCut (3*N) q))
    (h : many (c'*(rankAlpha q)^2) H T (smallCut (3*N) q)) :
    rich c q H T := by
  let y := smallCut (3*H) q
  let z := smallCut (3*N) q
  have hyz : y≤z := Nat.floor_mono
    (Real.rpow_le_rpow (by positivity : (0:ℝ)≤(3*H:ℕ)) (Nat.cast_le.mpr (Nat.mul_le_mul_left 3 hHN))
      (by unfold rankAlpha; positivity : 0≤2*rankAlpha q))
  have hsub : candidates H T z ⊆ candidates H T y := by
    intro a ha
    obtain ⟨hi,h₁,⟨h₂,h₃⟩,h₄,h₅,h₆,h₇⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hi,h₁,⟨clean_mono hyz h₂,clean_mono hyz h₃⟩,h₄,h₅,
      clean_mono hyz h₆,clean_mono hyz h₇⟩
  have hV := density_nonneg (forbidden T) z (fun p hp => (admissible hT p hp).2)
  apply le_trans _ (h.trans (Nat.cast_le.mpr (card_le_card hsub)))
  change c*(rankAlpha q)^2/64*((3*H:ℕ):ℝ)*density (forbidden T) y ≤ _
  apply (mul_le_mul_of_nonneg_left hr (by positivity : 0≤c*(rankAlpha q)^2/64*((3*H:ℕ):ℝ))).trans
  change _ ≤ c'*(rankAlpha q)^2/8*H*density (forbidden T) z
  have hcc' : 3*(c*K)≤8*c' := by linarith only [hcc,hc']
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hcc'
    (show 0≤(rankAlpha q)^2*H*density (forbidden T) z by positivity)]

def detectsLarge (q : ℕ) (c k e : ℝ) (N : ℕ) (u : ℕ → ℝ) :=
  (∀ n ∉ Ioc N (2*N), u n = 0) ∧
  FourierBound (Ioc N (2*N)) u ((N:ℝ)^(1-k)) ∧
  ∀ H T : ℕ, (3*N)^4≤H^7 → N+2*H<T → T≤2*N+H → T % 6=4 →
    ¬rich c q H T → (H:ℝ)^(1-e) ≤ |pairValue T u (roughWeight (2*H) (smallCut (3*N) q))|

/-- Both estimates use the same rank and the same threshold. -/
theorem paired :
    ∃ (q : ℕ) (c k : ℝ), 0<c ∧ 0<k ∧ k≤1/4 ∧ goodBlock q c ∧
      ∀ e : ℝ, 0<e → ∀ᶠ N in atTop, ∃ u, detectsLarge q c k e N u := by
  obtain ⟨K,hK,hcomp⟩ := density_compare
  obtain ⟨a,ha,hA⟩ := large_side
  obtain ⟨b,hb,hB⟩ := small_side
  let c := min b (a/K)
  have hc : 0<c := lt_min hb (div_pos ha hK)
  have hca : c*K≤a := (le_div_iff₀ hK).mp (min_le_right ..)
  obtain ⟨q,hs,k,hk,hk',hl⟩ := ((hB c hc (min_le_left ..)).and (hA a ha le_rfl)).exists
  refine ⟨q,c,k,hc,hk,hk',hs,?_⟩
  intro e he
  filter_upwards [hl e he,uniform_length (eventually_ge_atTop (2:ℕ))] with N hn hN
  obtain ⟨u,hu,hf,hd⟩ := hn
  refine ⟨u,hu,hf,?_⟩
  intro H T hBH hl' hu' hT h
  have hHN : H≤N := by omega
  exact hd H T hBH hl' hu' hT fun hh => h (compare_counts hc ha hca hHN hT
    (hcomp q N H T hHN (hN H hBH) hBH hT) hh)

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.SupportEnergy
section
noncomputable section
open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor
open ChenSquareSample.RoughModel ChenLocal.Grid
open scoped Classical ComplexConjugate

namespace ChenMoving

def localized (q X N H : ℕ) (e d : ℝ) (u : ℕ → ℝ) :=
  (∑ t ∈ Icc X (2*X), |pairValue t u (roughWeight (2*H) (smallCut (3*N) q))|^2) ≤
    (X:ℝ)^(1-d)*((H:ℝ)^(1-e))^2

theorem support_energy {X N H : ℕ} {u g : ℕ → ℝ} {A : ℝ}
    (hu : ∀ n ∉ Ioc N (2*N), u n = 0)
    (hf : FourierBound (Ioc N (2*N)) u A) (hg : ∀ n, |g n| ≤ 1) (hsup : ∀ n ∉ Ioc H (2*H), g n = 0) :
    (∑ t ∈ Icc X (2*X), |pairValue t u g|^2) ≤
      A^2 * (H:ℝ) := by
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
  have he : (∑ k ∈ range M, ‖G k‖^2) ≤ (M:ℝ) * (H:ℝ) := by
    rw [show G = ft M (range (2*X+1)) (R g) by rfl,parseval hm' hv]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [← sum_filter_of_ne (p:=fun n => n ∈ Ioc H (2*H)) (by
      intro n _ hne
      by_contra h
      simp [R,hsup n h] at hne)]
    calc
      _ ≤ ∑ _n ∈ (range (2*X+1)).filter (fun n => n ∈ Ioc H (2*H)), (1:ℝ)^2 := by
        apply sum_le_sum
        intro n _
        rw [R,Complex.norm_real,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg _) _
      _ ≤ ∑ _n ∈ Ioc H (2*H), (1:ℝ)^2 := sum_le_sum_of_subset_of_nonneg
        (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => by norm_num)
      _ = _ := by simp [Nat.card_Ioc,show 2*H-H=H by omega]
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


/-- At polynomial separations controlled by the available Fourier exponent,
    Parseval alone supplies the localized second moment. -/
theorem peak_local {q X N H : ℕ} {k c : ℝ} {u : ℕ → ℝ} (hk : 0<k) (hk' : k≤1/4)
    (hx : 1≤X) (hn : N≤X) (hH : H≤X) (hh : (X:ℝ)^(1-k)≤H)
    (h : detectsLarge q c k (k/4) N u) :
    localized q X N H (k/4) (k/2) u := by
  let g := roughWeight (2*H) (smallCut (3*N) q)
  have hg (n : ℕ) : |g n|≤1 := (abs_of_nonneg (rough_weight_bounds _ _ n).1).trans_le
    (rough_weight_bounds _ _ n).2
  have hs (n : ℕ) (hn : n ∉ Ioc H (2*H)) : g n = 0 := by
    by_contra he
    exact hn (rough_spec he).1
  have hX : 0<(X:ℝ) := Nat.cast_pos.mpr hx
  have hHp : 0<(H:ℝ) := (Real.rpow_pos_of_pos hX _).trans_le hh
  apply (support_energy (X:=X) h.1 h.2.1 hg hs).trans
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hn)
    (show 0≤1-k by linarith)
  have h2 := Real.rpow_le_rpow hHp.le (Nat.cast_le.mpr hH) (show 0≤k/2 by positivity)
  calc
    _ ≤ ((X:ℝ)^(1-k))^2*H := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h1 _) hHp.le
    _ = (X:ℝ)^(1-k)*((X:ℝ)^(1-k)*H) := by ring
    _ ≤ (H:ℝ)*((X:ℝ)^(1-k)*H) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (X:ℝ)^(1-k)*(H:ℝ)^(k/2)*((H:ℝ)^(1-k/4))^2 := by
      rw [mul_assoc ((X:ℝ)^(1-k)),←Real.rpow_mul_natCast hHp.le,←Real.rpow_add hHp,
        show k/2+(1-k/4)*(↑(2:ℕ):ℝ)=2 by push_cast;ring,Real.rpow_two]
      ring
    _ ≤ (X:ℝ)^(1-k)*(X:ℝ)^(k/2)*((H:ℝ)^(1-k/4))^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (sq_nonneg _)
    _ = _ := by rw [←Real.rpow_add hX,show 1-k+k/2=1-k/2 by ring]

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Split
section
noncomputable section
open Finset Filter ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open scoped Classical

namespace ChenMoving


def missAt (H n : ℕ) := n % 6=4 ∧ ¬ ∃ p ∈ Ioc H (2*H), ∃ q : ℕ, IsChen p ∧ IsChen q ∧ p+q=n

theorem missAt_missing {H T : ℕ} (h : missAt H T) (w : ℕ) :
    missing H T (genuine (3*H) w) := by
  rintro ⟨p,hp,hc,hg⟩
  have hq := genuine_support hg
  exact h.2 ⟨p,hp,T-p,hc,hq.2.1,by have := hq.1; omega⟩

theorem upgrade_at {c : ℝ} {q : ℕ} (hb : goodBlock q c) :
    ∃ d C : ℝ, 0 < d ∧ d < 1 ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ N, X ≤ N^2 →
      (((Icc X (2*X)).filter (fun n => missAt N n ∧ rich c q N n)).card:ℝ) ≤
        C*(X:ℝ)^(1-d) := by
  obtain ⟨k,hk,hk1,h⟩ := hb
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h (k/4) (by positivity))
  refine ⟨k/2,3*(8/k)^2,by positivity,by linarith,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (M^2),eventually_ge_atTop (9:ℕ)] with X hx hx' N hn
  have ha : X ≤ N^2 := hn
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
  exact hd n hbad.1 g hgu (covered_of_rich hr) (missAt_missing hbad w)


def poorSet (q X H N : ℕ) (c : ℝ) := (Icc X (2*X)).filter fun n =>
  n % 6=4 ∧ N+2*H<n ∧ n≤2*N+H ∧ ¬rich c q H n

def ready (q X H N : ℕ) (c k e d : ℝ) :=
  ∃ u, detectsLarge q c k e N u ∧ localized q X N H e d u

theorem few_poor {X N H q : ℕ} {c k e d : ℝ} (hH : 2 ≤ H)
    (hBH : (3*N)^4≤H^7) (h : ready q X H N c k e d) :
    ((poorSet q X H N c).card:ℝ) ≤ (X:ℝ)^(1-d) := by
  obtain ⟨u,hu,hL⟩ := h
  let g := roughWeight (2*H) (smallCut (3*N) q)
  have hp : 0<(H:ℝ)^(1-e) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ hL
  calc
    _ ≤ ∑ t ∈ poorSet q X H N c, |pairValue t u g|^2 := by
      apply sum_le_sum
      intro t ht
      obtain ⟨_,ht₁,hl,hr,hn⟩ := mem_filter.mp ht
      exact pow_le_pow_left₀ hp.le (hu.2.2 H t hBH hl hr ht₁ hn) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)

def region (X H : ℕ) := 2≤H ∧ 8*H≤X ∧ (3*X)^4≤H^7

theorem region_left {X H : ℕ} (h : region X H) : X ≤ H^2 := by
  have := smaller h.2.2 h.1
  omega

theorem split_intervals {X H q : ℕ} {c k e d : ℝ} (h : region X H)
    (h₁ : ready q X H (2*X/3) c k e d) (h₂ : ready q X H X c k e d) :
    (((Icc X (2*X)).filter (fun n => n % 6=4 ∧ ¬rich c q H n)).card:ℝ) ≤ 2*(X:ℝ)^(1-d) := by
  have hA := few_poor h.1 ((Nat.pow_le_pow_left
    (show 3*(2*X/3) ≤ 3*X by omega) _).trans h.2.2) h₁
  have hB := few_poor h.1 h.2.2 h₂
  have hi : (Icc X (2*X)).filter (fun n => n % 6=4 ∧ ¬rich c q H n) ⊆
      poorSet q X H (2*X/3) c ∪ poorSet q X H X c := by
    intro n hn
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hn
    have := mem_Icc.mp ha
    have h₃ := h.1
    have h₄ := h.2.1
    by_cases hn' : n≤2*(2*X/3)+H
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,hb,by omega,hn',hc⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨ha,hb,by omega,by omega,hc⟩))
  have hcard := (card_le_card hi).trans (card_union_le ..)
  rw [two_mul ((X:ℝ)^(1-d))]
  apply le_trans _ (add_le_add hA hB)
  exact_mod_cast hcard

theorem combined {c k e d : ℝ} {q : ℕ} (hs : goodBlock q c) (hd : 0<d) :
    ∃ d' C : ℝ, 0<d' ∧ d'<1 ∧ 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ H, region X H →
      ready q X H (2*X/3) c k e d → ready q X H X c k e d →
      (((Icc X (2*X)).filter (missAt H)).card:ℝ) ≤ C*(X:ℝ)^(1-d') := by
  obtain ⟨s,C,hs,hs₁,hC,h⟩ := upgrade_at hs
  refine ⟨min s d,C+2,lt_min hs hd,(min_le_left _ _).trans_lt hs₁,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with X hx hx₁ H hr h₁ h₂
  let S := Icc X (2*X)
  let A := S.filter (fun n => missAt H n ∧ rich c q H n)
  let B := S.filter (fun n => n % 6=4 ∧ ¬ rich c q H n)
  have hi : S.filter (missAt H) ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hi,hm⟩ := mem_filter.mp hn
    apply mem_union.mpr
    by_cases hf : rich c q H n
    · exact Or.inl (mem_filter.mpr ⟨hi,hm,hf⟩)
    · exact Or.inr (mem_filter.mpr ⟨hi,hm.1,hf⟩)
  have hx' : 1≤(X:ℝ) := by exact_mod_cast hx₁
  calc
    _ ≤ (A.card:ℝ) + B.card := by exact_mod_cast (card_le_card hi).trans (card_union_le A B)
    _ ≤ C*(X:ℝ)^(1-s)+2*(X:ℝ)^(1-d) := add_le_add (hx H (region_left hr)) (split_intervals hr h₁ h₂)
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx'
        (sub_le_sub_left (min_le_left _ _) _)) hC.le)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx'
        (sub_le_sub_left (min_le_right _ _) _)) (by norm_num))

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Uniform
section
noncomputable section
open Finset Filter ChenSquareSample
open scoped Classical
namespace ChenMoving

theorem region_wide {X H : ℕ} {k : ℝ} (hx : 81≤X) (hk : k≤1/4)
    (hh : (X:ℝ)^(1-k) ≤ H) (hu : 8*H≤X) : region X H := by
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have hp : X^5≤H^7 := by
    have hh' := pow_le_pow_left₀ (by positivity : 0≤(X:ℝ)^(1-k)) hh 7
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg X)] at hh'
    have hr : (5:ℝ)≤(1-k)*(↑(7:ℕ):ℝ) := by push_cast; linarith
    have hh'' := (Real.rpow_le_rpow_of_exponent_le hx' hr).trans hh'
    norm_num at hh''
    exact_mod_cast hh''
  have hH : 2≤H := by
    by_contra! h
    have := Nat.pow_le_pow_left (show H≤1 by omega) 7
    have := Nat.le_self_pow (by decide : 5≠0) X
    omega
  refine ⟨hH,hu,?_⟩
  calc
    _ = 81*X^4 := by ring
    _ ≤ X*X^4 := Nat.mul_le_mul_right _ hx
    _ = X^5 := by ring
    _ ≤ _ := hp

theorem two_scales {P : ℕ → Prop} (h : ∀ᶠ N in atTop, P N) :
    ∀ᶠ X : ℕ in atTop, P (2*X/3) ∧ P X := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (3*M)] with X hx
  exact ⟨hm _ (by omega),hm _ (by omega)⟩

/-- A uniform polynomial separation of the two genuine Chen summands.
    The same exponent controls the number of missing targets on each scale. -/
theorem uniform :
    ∃ d : ℝ, 0<d ∧ d≤1/4 ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (X:ℝ)^(1-d) ≤ H →
      8*H≤X → (((Icc X (2*X)).filter (missAt H)).card:ℝ) ≤ (X:ℝ)^(1-d) := by
  obtain ⟨q,c,k,hc,hk,hk',hs,hl⟩ := paired
  obtain ⟨b,C,hb,hb',hC,h⟩ := combined (k:=k) (e:=k/4) hs (half_pos hk)
  let d := min k (b/2)
  have hd : 0<d := lt_min hk (half_pos hb)
  have hdk : d≤k := min_le_left ..
  have hbd : d≤b/2 := min_le_right ..
  have ht := (tendsto_rpow_atTop (half_pos hb)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop)
  refine ⟨d,hd,hdk.trans hk',?_⟩
  filter_upwards [h,two_scales (hl (k/4) (by positivity)),ht.eventually_ge_atTop C,
    eventually_ge_atTop (81:ℕ)] with X hx hu hlarge hx' H hh hle
  have hx1 : 1≤X := by omega
  have hx1' : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx1
  have hhk := (Real.rpow_le_rpow_of_exponent_le hx1' (sub_le_sub_left hdk 1)).trans hh
  have hr := region_wide hx' hk' hhk hle
  obtain ⟨⟨u,h₁⟩,v,h₂⟩ := hu
  apply (hx H hr ⟨u,h₁,peak_local hk hk' hx1 (by omega) (by omega) hhk h₁⟩
    ⟨v,h₂,peak_local hk hk' hx1 le_rfl (by omega) hhk h₂⟩).trans
  change C≤(X:ℝ)^(b/2) at hlarge
  apply (mul_le_mul_of_nonneg_right hlarge (by positivity : 0≤(X:ℝ)^(1-b))).trans
  rw [←Real.rpow_add (zero_lt_one.trans_le hx1')]
  apply Real.rpow_le_rpow_of_exponent_le hx1'
  linarith only [hbd]

def separatedMiss (a : ℝ) (n : ℕ) := n % 6=4 ∧ ¬∃ p q : ℕ,
  IsChen p ∧ IsChen q ∧ p+q=n ∧ (p:ℝ)≤(n:ℝ)^(1-a) ∧ n≤p^2

theorem separated :
    ∃ a : ℝ, 0<a ∧ a<1/4 ∧ ∀ᶠ X : ℕ in atTop,
      (((Icc X (2*X)).filter (separatedMiss a)).card:ℝ) ≤ (X:ℝ)^(1-a) := by
  obtain ⟨d,hd,hd',h⟩ := uniform
  let a := d/2
  have ha : 0<a := half_pos hd
  have ha' : a<1/4 := by unfold a; linarith only [hd']
  have ht := (tendsto_rpow_atTop ha).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop)
  refine ⟨a,ha,ha',?_⟩
  filter_upwards [h,ht.eventually_ge_atTop 16,eventually_ge_atTop (81:ℕ)] with X hx hlarge hx'
  have hx1' : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hxp := zero_lt_one.trans_le hx1'
  let H := ⌈(X:ℝ)^(1-d)⌉₊
  have hh : (X:ℝ)^(1-d) ≤ H := Nat.le_ceil _
  have hb : (H:ℝ) ≤ 2*(X:ℝ)^(1-d) := by
    have he := Nat.ceil_lt_add_one (by positivity : 0≤(X:ℝ)^(1-d))
    have hf := Real.one_le_rpow hx1' (show 0≤1-d by linarith)
    unfold H; linarith only [he,hf]
  have he : 8*(H:ℝ) ≤ (X:ℝ)^(1-a) := by
    change 16≤(X:ℝ)^a at hlarge
    conv_rhs => rw [show 1-a=a+(1-d) by unfold a; ring,Real.rpow_add hxp]
    linarith only [hb,mul_le_mul_of_nonneg_right hlarge (by positivity : 0≤(X:ℝ)^(1-d))]
  have hu : 8*H≤X := by
    have hh' := he.trans ((Real.rpow_le_rpow_of_exponent_le hx1' (show 1-a≤1 by linarith)).trans_eq (Real.rpow_one _))
    exact_mod_cast hh'
  have hr := region_wide hx' hd' hh hu
  have hs := smaller hr.2.2 hr.1
  have sub : (Icc X (2*X)).filter (separatedMiss a) ⊆ (Icc X (2*X)).filter (missAt H) := by
    intro n hn
    obtain ⟨hn,hmod,hm⟩ := mem_filter.mp hn
    obtain ⟨hl,hue⟩ := mem_Icc.mp hn
    refine mem_filter.mpr ⟨hn,hmod,?_⟩
    rintro ⟨p,hp,q,hpc,hqc,hpq⟩
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hp
    refine hm ⟨p,q,hpc,hqc,hpq,?_,(show n≤H^2 by omega).trans (Nat.pow_le_pow_left h₁.le _)⟩
    exact (show (p:ℝ)≤8*H by exact_mod_cast (show p≤8*H by omega)).trans
      (he.trans (Real.rpow_le_rpow hxp.le (Nat.cast_le.mpr hl) (by linarith)))
  exact (Nat.cast_le.mpr (card_le_card sub)).trans ((hx H hh hu).trans
    (Real.rpow_le_rpow_of_exponent_le hx1' (by unfold a; linarith)))

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.Moving
section
noncomputable section
open Finset Filter ChenSquareSample
open scoped Classical
namespace ChenMoving

def scale (X : ℕ) := Nat.findGreatest (fun n => (2*n)^3 ≤ X^2) X

theorem scale_allowed {X : ℕ} (hx : 32768 ≤ X) : allowed X (scale X) := by
  let m := (2*X).sqrt + 1
  have hu : m^2 ≤ 8*X := by
    have h := Nat.sqrt_le (2*X)
    have hp : 0 < (2*X).sqrt := Nat.sqrt_pos.mpr (by omega)
    unfold m
    nlinarith
  have hm : m ≤ X := by
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (hu.trans (by nlinarith : 8*X ≤ X^2))
  have hq : (2*m)^3 ≤ X^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 64 * (m^2)^3 := by ring
      _ ≤ 64 * (8*X)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ = 32768*X^3 := by ring
      _ ≤ X*X^3 := Nat.mul_le_mul_right _ hx
      _ = _ := by ring
  have hms : m ≤ scale X := Nat.le_findGreatest (P:=fun n => (2*n)^3 ≤ X^2) hm hq
  exact ⟨(Nat.lt_succ_sqrt' (2*X)).le.trans (Nat.pow_le_pow_left hms _),
    Nat.findGreatest_spec (P:=fun n => (2*n)^3 ≤ X^2) hm hq⟩

def supply (c : ℝ) (q : ℕ) :=
  ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∃ N : ℕ, allowed X N ∧
    (((Icc X (2*X)).filter (fun n => n % 6 = 4 ∧ ¬ rich c q N n)).card:ℝ) ≤
      C*(X:ℝ)^(1-d)

def claim : Prop :=
  let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2
  ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X →
    (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6=4 ∧ ¬ (∃ p q : ℕ, ch p ∧
    ch q ∧ p+q=n ∧ p^3≤n^2 ∧ n≤p^2))).card:ℝ)≤C*(X:ℝ)^(1-δ)

theorem of_supply {c : ℝ} {q : ℕ} (hb : goodBlock q c) (hs : supply c q) : claim := by
  obtain ⟨d,C,hd,hd₁,hC,h⟩ := upgrade hb
  obtain ⟨e,D,he,hD,hs⟩ := hs
  refine ⟨min d e,C+D,lt_min hd he,(min_le_left _ _).trans_lt hd₁,add_pos hC hD,
    eventually_atTop.mp ?_⟩
  filter_upwards [h,hs,eventually_ge_atTop (1:ℕ)] with X hx hy hx1
  obtain ⟨N,hn,hr⟩ := hy
  let S := Icc X (2*X)
  let A := S.filter (fun n => bad n ∧ rich c q N n)
  let B := S.filter (fun n => n % 6=4 ∧ ¬ rich c q N n)
  have hi : S.filter (fun n => n % 6=4 ∧ ¬(∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p+q=n ∧ p^3≤n^2 ∧ n≤p^2)) ⊆ A ∪ B := by
    intro n hn'
    obtain ⟨hi,hm⟩ := mem_filter.mp hn'
    apply mem_union.mpr
    by_cases hf : rich c q N n
    · exact Or.inl (mem_filter.mpr ⟨hi,hm,hf⟩)
    · exact Or.inr (mem_filter.mpr ⟨hi,hm.1,hf⟩)
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx1
  calc
    _ ≤ (A.card:ℝ) + B.card := by exact_mod_cast (card_le_card hi).trans (card_union_le A B)
    _ ≤ C*(X:ℝ)^(1-d)+D*(X:ℝ)^(1-e) := add_le_add (hx N hn) hr
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx'
        (sub_le_sub_left (min_le_left _ _) _)) hC.le)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx'
        (sub_le_sub_left (min_le_right _ _) _)) hD.le)

theorem reduction :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ →
      ∀ᶠ q : ℕ in atTop, supply c₀ q → claim := by
  obtain ⟨c,hc,h⟩ := small_side
  exact ⟨c,hc,fun a ha hb => (h a ha hb).mono fun _ hq => of_supply hq⟩

end ChenMoving
end
end

-- Conjectures.Goldbach.ChenMovingAsymmetricBand.AtScale
section
noncomputable section
open Finset Filter ChenSquareSample
open scoped Classical
namespace ChenMoving

theorem scale_region : ∀ᶠ X : ℕ in atTop, region X (scale X) := by
  filter_upwards [eventually_ge_atTop (331776^2:ℕ)] with X hx
  have ha := scale_allowed (by omega : 32768≤X)
  let H := scale X
  obtain ⟨hH,hH'⟩ := ha
  change 2*X≤H^2 at hH
  change (2*H)^3≤X^2 at hH'
  have hh : 331776≤H :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (show 331776^2≤H^2 by omega)
  have hu : 8*H≤X := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ = 64*(2*H)^3 := by ring
      _ ≤ 64*X^2 := Nat.mul_le_mul_left 64 hH'
      _ ≤ X*X^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hf : ¬ (2*(H+1))^3≤X^2 := Nat.findGreatest_is_greatest
    (P:=fun n => (2*n)^3≤X^2) (n:=X) (k:=H+1) (Nat.lt_succ_self H) (by omega)
  have hc : X^2≤(4*H)^3 := (le_of_not_ge hf).trans (Nat.pow_le_pow_left (by omega) _)
  refine ⟨by change 2≤H;omega,hu,?_⟩
  calc
    _ = 81*(X^2)^2 := by ring
    _ ≤ 81*((4*H)^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    _ = 331776*H^6 := by ring
    _ ≤ H*H^6 := Nat.mul_le_mul_right _ hh
    _ = H^7 := by ring

theorem exact_band {q : ℕ} {c k e d : ℝ} (hg : goodBlock q c) (hd : 0<d)
    (h : ∀ᶠ X : ℕ in atTop, ready q X (scale X) (2*X/3) c k e d ∧ ready q X (scale X) X c k e d) :
    claim := by
  obtain ⟨δ,C,hδ,hδ',hC,hP⟩ := combined (k:=k) (e:=e) hg hd
  refine ⟨δ,C,hδ,hδ',hC,eventually_atTop.mp ?_⟩
  filter_upwards [h,hP,scale_region,eventually_ge_atTop (32768:ℕ)] with X hx hp hr hx'
  apply le_trans _ (hp (scale X) hr hx.1 hx.2)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hi,hm,hbad⟩ := mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hi
  obtain ⟨h₁,h₂⟩ := scale_allowed hx'
  refine mem_filter.mpr ⟨hi,hm,?_⟩
  rintro ⟨p,hp,q,hpc,hqc,hpq⟩
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hp
  exact hbad ⟨p,q,hpc,hqc,hpq,(Nat.pow_le_pow_left hu _).trans
    (h₂.trans (Nat.pow_le_pow_left hlo _)),hhi.trans (h₁.trans (Nat.pow_le_pow_left hl.le _))⟩

/-- The only outstanding second moment here is at the X^(2/3) scale. -/
theorem bridge :
    ∃ (q : ℕ) (c k : ℝ), 0<c ∧ 0<k ∧ k≤1/4 ∧
      (∀ e : ℝ, 0<e → ∀ᶠ N in atTop, ∃ u, detectsLarge q c k e N u) ∧
      (∀ e d : ℝ, 0<d → (∀ᶠ X : ℕ in atTop,
        ready q X (scale X) (2*X/3) c k e d ∧ ready q X (scale X) X c k e d) → claim) := by
  obtain ⟨q,c,k,hc,hk,hk',hs,hl⟩ := paired
  exact ⟨q,c,k,hc,hk,hk',hl,fun _ _ hd => exact_band hs hd⟩

end ChenMoving
end
end
