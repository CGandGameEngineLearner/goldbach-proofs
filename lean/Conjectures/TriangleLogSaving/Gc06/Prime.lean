import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights
import Conjectures.TriangleLogSaving.Gv03.Progress

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights and
-- PrimeDensity provide the sieve and logarithmic comparison method.
-- Our GV03 Progress uses GRH by Levent Alpöge with Claude and the community AP estimate.
namespace TileC
noncomputable section
open GreenTao Finset Filter Real
open scoped Classical Topology

def inP (k w N b : ℕ) (x : ZMod N) : Prop :=
  50*N ≤ 100*x.val ∧ 100*x.val ≤ 51*N ∧ (gtW w*x.val + b).Prime ∧ gtR k N < gtW w*x.val + b

def pw (k w N b : ℕ) (x : ZMod N) : ℝ :=
  if inP k w N b x then selbergG (gtW w) (gtR k N) else 0

theorem pwDom (k w N b : ℕ) (x : ZMod N) : 0 ≤ pw k w N b x ∧ pw k w N b x ≤ gtNu k w N b x := by
  unfold pw gtNu
  split
  · rename_i h
    rw [selbergNu_of_prime _ _ _ _ h.2.2.1 h.2.2.2]
    exact ⟨selbergG_nonneg _ _, le_rfl⟩
  · exact ⟨le_rfl, selbergNu_nonneg _ _ _ _⟩

private lemma blk8_gtExpo_ge_four (k : ℕ) (hk : 3 ≤ k) : 4 ≤ gtExpo k := by
  unfold gtExpo
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  nlinarith

private lemma blk8_one_le_gtR (k N : ℕ) (hN : 1 ≤ N) : 1 ≤ gtR k N := by
  unfold gtR
  refine Nat.le_floor ?_
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hE : (0 : ℝ) ≤ (1 : ℝ) / (gtExpo k : ℝ) := by positivity
  exact_mod_cast Real.one_le_rpow hN1 hE

private lemma blk8_gtR_le_self (k N : ℕ) (hk : 3 ≤ k) (hN : 1 ≤ N) : gtR k N ≤ N := by
  have hE4 : 4 ≤ gtExpo k := blk8_gtExpo_ge_four k hk
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : (1 : ℝ) / (gtExpo k : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < gtExpo k by omega))]
    exact_mod_cast (show 1 ≤ gtExpo k by omega)
  have hrpow : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) ≤ (N : ℝ) := by
    calc (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ))
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = (N : ℝ) := Real.rpow_one (N : ℝ)
  have hfl : ((gtR k N : ℕ) : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans hrpow
  exact_mod_cast hfl
private lemma blk8_selbergG_lower (k w N X : ℕ) (hk : 3 ≤ k) (hNp : N.Prime) (hX4 : 4 ≤ X)
    (C_W : ℝ)
    (happrox : ∀ u : ℕ, 1 ≤ u →
      |selbergG (gtW w) u - (((gtW w).totient : ℝ) / (gtW w : ℝ)) * Real.log (u : ℝ)| ≤ C_W)
    (hNW : (X : ℝ) / (gtW w : ℝ) < (N : ℝ))
    (hlog1 : 2 * (Real.log (gtW w : ℝ) + (gtExpo k : ℝ) * Real.log 2) ≤ Real.log (X : ℝ))
    (hlog2 : 4 * (gtExpo k : ℝ) * C_W * ((gtW w : ℝ) / ((gtW w).totient : ℝ)) ≤ Real.log (X : ℝ)) :
    (((gtW w).totient : ℝ) / (gtW w : ℝ)) * (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ) ≤
      selbergG (gtW w) (gtR k N) := by
  have hW_pos : 0 < gtW w := TZPS.primorial_pos w
  have hWR_pos : (0 : ℝ) < (gtW w : ℝ) := by exact_mod_cast hW_pos
  have hφ_pos : (0 : ℝ) < ((gtW w).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hW_pos
  have hE4 : 4 ≤ gtExpo k := blk8_gtExpo_ge_four k hk
  have hE_pos : (0 : ℝ) < (gtExpo k : ℝ) := by exact_mod_cast (show 0 < gtExpo k by omega)
  have hR1 : 1 ≤ gtR k N := blk8_one_le_gtR k N hNp.one_le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp.pos
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have h2R : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) ≤ 2 * (gtR k N : ℝ) := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ)) < (gtR k N : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hR1R : (1 : ℝ) ≤ (gtR k N : ℝ) := by exact_mod_cast hR1
    linarith
  have hlogR1 : (1 / (gtExpo k : ℝ)) * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (gtR k N : ℝ) := by
    have h1 := Real.log_le_log hrpow_pos h2R
    rw [Real.log_rpow hN_pos,
      Real.log_mul (by norm_num) (by exact_mod_cast (show gtR k N ≠ 0 by omega))] at h1
    linarith
  have hlogN_ge : Real.log (X : ℝ) - Real.log (gtW w : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (div_pos hX_pos hWR_pos) hNW.le
    rw [Real.log_div hX_pos.ne' hWR_pos.ne'] at h1
    exact h1
  have hlogR2 : (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) ≤ Real.log (gtR k N : ℝ) := by
    have h1 : (1 / (gtExpo k : ℝ)) * (Real.log (X : ℝ) - Real.log (gtW w : ℝ)) ≤
        (1 / (gtExpo k : ℝ)) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogN_ge (by positivity)
    have h2 : (1 / (2 * (gtExpo k : ℝ))) * (2 * (Real.log (gtW w : ℝ) +
        (gtExpo k : ℝ) * Real.log 2)) ≤ (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_left hlog1 (by positivity)
    have hrew : (1 / (2 * (gtExpo k : ℝ))) * (2 * (Real.log (gtW w : ℝ) +
        (gtExpo k : ℝ) * Real.log 2)) =
        (1 / (gtExpo k : ℝ)) * Real.log (gtW w : ℝ) + Real.log 2 := by
      field_simp [hE_pos.ne']
    have hrew2 : (1 / (gtExpo k : ℝ)) * (Real.log (X : ℝ) - Real.log (gtW w : ℝ)) - Real.log 2 =
        (1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) +
        ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ) -
          ((1 / (gtExpo k : ℝ)) * Real.log (gtW w : ℝ) + Real.log 2)) := by
      field_simp [hE_pos.ne']
      ring
    linarith
  have hG_app := (abs_le.mp (happrox (gtR k N) hR1)).1
  have hphi_pos : (0 : ℝ) < ((gtW w).totient : ℝ) / (gtW w : ℝ) := div_pos hφ_pos hWR_pos
  have hG_main : (((gtW w).totient : ℝ) / (gtW w : ℝ)) *
      ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) - C_W ≤ selbergG (gtW w) (gtR k N) := by
    have hmul := mul_le_mul_of_nonneg_left hlogR2 hphi_pos.le
    linarith
  have hCW_le : C_W ≤ (((gtW w).totient : ℝ) / (gtW w : ℝ)) *
      (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ) := by
    have hfac_pos : (0 : ℝ) < (((gtW w).totient : ℝ) / (gtW w : ℝ)) *
        (1 / (4 * (gtExpo k : ℝ))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog2 hfac_pos.le
    have hrew : (((gtW w).totient : ℝ) / (gtW w : ℝ)) * (1 / (4 * (gtExpo k : ℝ))) *
        (4 * (gtExpo k : ℝ) * C_W * ((gtW w : ℝ) / ((gtW w).totient : ℝ))) = C_W := by
      field_simp [hE_pos.ne', hWR_pos.ne', hφ_pos.ne']
    linarith
  have hsplit : (((gtW w).totient : ℝ) / (gtW w : ℝ)) *
      ((1 / (2 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) =
      2 * ((((gtW w).totient : ℝ) / (gtW w : ℝ)) *
        (1 / (4 * (gtExpo k : ℝ))) * Real.log (X : ℝ)) := by
    field_simp [hE_pos.ne', hWR_pos.ne']
    ring
  linarith

private theorem theta (W b : ℕ) (hw : 0 < W) (hc : b.Coprime W)
    (a d : ℝ) (ha : 1/2 ≤ a) (had : a < d) (hd : d ≤ 51/100) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ,
      (∀ z ∈ S, a*n+b ≤ (z:ℝ) ∧ (z:ℝ) ≤ d*n ∧ z % W = b % W) ∧
      (d-a)*n/(4*W.totient) ≤ ∑ z ∈ S, CellP.tw z := by
  obtain ⟨C,hC,H⟩ := CellP.progress
  have ht : (0:ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  have he : 0 < (d-a)/(4*W.totient) := by have := sub_pos.mpr had; positivity
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1024, eventually_ge_atTop W,
    (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*(b+2:ℝ)/(d-a))),
    hl.eventually (((isLittleO_pow_exp_pos_mul_atTop 2 (show (0:ℝ)<1/2 by norm_num)).const_mul_left C).bound he)]
    with n hn hw' hb he'
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have err : C * CellP.tau n ^ 4 * √n ≤ (d-a)*n/(4*W.totient) := by
    simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _)] at he'
    rw [show (1:ℝ)/2 * log n = log n / 2 by ring, exp_half, exp_log hn0] at he'
    rw [CellP.tau, show 4 = 2*2 from rfl, pow_mul, sq_sqrt (log_nonneg hn')]
    calc
      _ ≤ ((d-a)/(4*W.totient)*√n)*√n :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans he') (by positivity)
      _ = _ := by rw [mul_assoc, mul_self_sqrt hn0.le]; ring
  let l := ⌈a*n⌉₊ + b
  let u := ⌊d*n⌋₊
  have hu : (u:ℝ) ≤ d*n := Nat.floor_le (mul_nonneg (by linarith) hn0.le)
  have hun : u ≤ n := by
    exact_mod_cast (hu.trans (show d*n ≤ (n:ℝ) by nlinarith))
  have hlen : (d-a)*n/2 ≤ (u:ℝ)-l := by
    have hb' := (div_le_iff₀ (sub_pos.mpr had)).mp hb
    unfold l u
    push_cast
    linarith [Nat.lt_floor_add_one (d*n), Nat.ceil_lt_add_one (show 0 ≤ a*n by nlinarith)]
  have hlu : l ≤ u := by
    exact_mod_cast (show (l:ℝ) ≤ u by nlinarith)
  refine ⟨(Ico l u).filter (fun z => z % W = b % W), ?_, ?_⟩
  · intro z hz
    obtain ⟨hz',hm⟩ := mem_filter.mp hz
    obtain ⟨hzl,hzu⟩ := mem_Ico.mp hz'
    refine ⟨?_, (Nat.cast_le.mpr hzu.le).trans hu, hm⟩
    exact (add_le_add_left (Nat.le_ceil _) _).trans (by exact_mod_cast hzl)
  · have h := (abs_le.mp (H n W b l u hn hw hw' hc hlu hun)).1
    rw [Nat.cast_sub hlu] at h
    have hm : 2*((d-a)*n/(4*W.totient)) ≤ ((u:ℝ)-l)/W.totient := by
      field_simp
      linarith
    linarith

private theorem convertBox (k w N b : ℕ) [NeZero N] (hk : 3 ≤ k) (hw : 3 ≤ gtW w)
    (hb : b < gtW w) (hn : N.Prime) (hnw : gtW w ≤ N)
    (a d c : ℝ) (ha : 1/2 ≤ a) (hd : d ≤ 51/100) (hc : 0 < c)
    (hg : c * log N ≤ selbergG (gtW w) (gtR k N))
    (S : Finset ℕ) (hs : ∀ z ∈ S, a*(↑(gtW w * N) : ℝ)+b ≤ (z:ℝ) ∧
      (z:ℝ) ≤ d*↑(gtW w*N) ∧ z % gtW w = b % gtW w) :
    c * (∑ z ∈ S, CellP.tw z) ≤ 2 * ∑ x : ZMod N,
      if a*N ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ d*N then pw k w N b x else 0 := by
  let W := gtW w
  have hw' : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have hn' : (0:ℝ) < N := by exact_mod_cast hn.pos
  let f (z : ℕ) : ZMod N := ↑(z/W)
  let g (x : ZMod N) := if a*N ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ d*N then pw k w N b x else 0
  have facts (z : ℕ) (hz : z ∈ S) :
      W*(f z).val+b = z ∧ a*N ≤ ((f z).val:ℝ) ∧ ((f z).val:ℝ) ≤ d*N := by
    obtain ⟨hl,hu,hm⟩ := hs z hz
    have eq : W*(z/W)+b = z := by
      rw [← Nat.mod_eq_of_lt hb, ← hm, add_comm]
      exact Nat.mod_add_div z W
    change a*(↑(W*N) : ℝ)+b ≤ (z:ℝ) at hl
    change (z:ℝ) ≤ d*↑(W*N) at hu
    rw [← eq] at hl hu
    push_cast at hl hu
    have low : a*N ≤ (↑(z/W) : ℝ) := by apply le_of_mul_le_mul_left _ hw'; linarith
    have high : (↑(z/W) : ℝ) ≤ d*N := by apply le_of_mul_le_mul_left _ hw'; linarith [Nat.cast_nonneg (α := ℝ) b]
    have hlt : z/W < N := by exact_mod_cast (high.trans_lt (show d*N < (N:ℝ) by nlinarith))
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact ⟨eq,low,high⟩
  have hf : Set.InjOn f S := by
    intro z hz y hy e
    exact (facts z hz).1.symm.trans (by rw [e, (facts y hy).1])
  rw [Finset.mul_sum, Finset.mul_sum]
  refine le_trans (b := ∑ x ∈ S.image f, 2 * g x) ?_ ?_
  · rw [sum_image hf]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨eq,hl,hu⟩ := facts z hz
    dsimp only [g]
    rw [ite_eq_left ⟨hl,hu⟩, CellP.tw]
    split
    · rename_i hp
      have h₁ : 50*N ≤ 100*(f z).val := by
        exact_mod_cast (show (50:ℝ)*N ≤ 100*(f z).val by nlinarith)
      have h₂ : 100*(f z).val ≤ 51*N := by
        exact_mod_cast (show (100:ℝ)*(f z).val ≤ 51*N by nlinarith)
      have hip : inP k w N b (f z) := by
        refine ⟨h₁,h₂,eq.symm ▸ hp, lt_of_le_of_lt (blk8_gtR_le_self k N hk hn.one_le) ?_⟩
        nlinarith [hn.pos, Nat.mul_le_mul_right (f z).val hw]
      rw [pw, ite_eq_left hip]
      have hzle : z ≤ N*N := by
        have sub := (hs z hz).2.1
        have hzz : z ≤ gtW w*N := by
          exact_mod_cast (sub.trans (show d*↑(gtW w*N) ≤ (↑(gtW w*N) : ℝ) by
            nlinarith [Nat.cast_nonneg (α := ℝ) (gtW w*N)]))
        exact hzz.trans (Nat.mul_le_mul_right N hnw)
      have hlog := log_le_log (show (0:ℝ)<z by exact_mod_cast hp.pos)
        (show (z:ℝ) ≤ (N:ℝ)*N by exact_mod_cast hzle)
      rw [log_mul hn'.ne' hn'.ne'] at hlog
      linarith [mul_le_mul_of_nonneg_left hlog hc.le]
    · rw [mul_zero]
      exact mul_nonneg (by norm_num) (pwDom _ _ _ _ _).1
  · apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro x _ _
    dsimp only [g]
    split
    · exact mul_nonneg (by norm_num) (pwDom _ _ _ _ _).1
    · simp

theorem pntBox (k : ℕ) (hk : 3 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ w : ℕ, 5 ≤ w → ∀ b : ℕ, b < gtW w → b.Coprime (gtW w) →
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, N.Prime →
        c * log N ≤ selbergG (gtW w) (gtR k N) ∧ selbergG (gtW w) (gtR k N) ≤ C * log N) ∧
      ∀ a b' : ℝ, 1/2 ≤ a → a < b' → b' ≤ 51/100 →
        ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N.Prime → N₀ ≤ N →
        δ * (b'-a) * N ≤ ∑ x : ZMod N, if a*N ≤ (x.val:ℝ) ∧ (x.val:ℝ) ≤ b'*N then pw k w N b x else 0 := by
  have he : (4:ℝ) ≤ gtExpo k := by exact_mod_cast blk8_gtExpo_ge_four k hk
  have he' : (0:ℝ) < gtExpo k := by linarith
  refine ⟨1/(32*(gtExpo k:ℝ)), by positivity, (div_le_one (by positivity)).mpr (by linarith), ?_⟩
  intro w hw b hb hcop
  let W := gtW w
  have hw0 : 0 < W := TZPS.primorial_pos w
  have hw3 : 3 ≤ W := Nat.le_of_dvd hw0 ((TZPS.prime_dvd_primorial_iff
    (show Nat.Prime 3 by decide)).mpr (by omega))
  have hwR : (3:ℝ) ≤ W := by exact_mod_cast hw3
  have hwP : (0:ℝ) < W := by positivity
  have ht : (0:ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hw0
  let c := ((W.totient:ℝ)/W)*(1/(4*(gtExpo k:ℝ)))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨D,_,app⟩ := TZPS.sqfHarmonic_approx hw0
  obtain ⟨B,_,upper⟩ := selbergG_le
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : ∀ᶠ N : ℕ in atTop, N.Prime →
      c * log N ≤ selbergG W (gtR k N) ∧ selbergG W (gtR k N) ≤ 2 * log N := by
    filter_upwards [eventually_ge_atTop 4, hl.eventually (eventually_ge_atTop B),
      hl.eventually (eventually_ge_atTop (2*(log W + (gtExpo k:ℝ)*log 2))),
      hl.eventually (eventually_ge_atTop (4*(gtExpo k:ℝ)*D*((W:ℝ)/W.totient)))]
      with N hn hlB hl1 hl2
    intro hp
    have hr := blk8_one_le_gtR k N hp.one_le
    have hn' : (0:ℝ) < N := by exact_mod_cast hp.pos
    constructor
    · exact blk8_selbergG_lower k w N N hk hp hn D app
        ((div_lt_iff₀ hwP).mpr (by nlinarith)) hl1 hl2
    · have hlog := log_le_log (show (0:ℝ) < gtR k N by exact_mod_cast (show 0 < gtR k N by omega))
        (show (gtR k N:ℝ) ≤ N by exact_mod_cast blk8_gtR_le_self k N hk hp.one_le)
      change B ≤ log N at hlB
      linarith [upper W (gtR k N) hr]
  refine ⟨⟨c,2,hc,by norm_num,hg⟩,?_⟩
  intro a d ha had hd
  obtain ⟨M,hm⟩ := eventually_atTop.1 (theta W b hw0 hcop a d ha had hd)
  obtain ⟨K,hK⟩ := eventually_atTop.1 hg
  refine ⟨max M (max K W), ?_⟩
  intro N inst hp hn
  obtain ⟨hmn,hkn,hwn⟩ := (show M ≤ N ∧ K ≤ N ∧ W ≤ N by simpa only [max_le_iff] using hn)
  obtain ⟨S,hs,hlow⟩ := hm (W*N) (hmn.trans (Nat.le_mul_of_pos_left N hw0))
  have hh := convertBox k w N b hk hw3 hb hp hwn a d c ha hd hc (hK N hkn hp).1 S hs
  have bound := (mul_le_mul_of_nonneg_left hlow hc.le).trans hh
  have eq : c * ((d-a)*↑(W*N)/(4*W.totient)) =
      2 * (1/(32*(gtExpo k:ℝ)) * (d-a) * N) := by
    unfold c
    push_cast
    field_simp
    ring
  rw [eq] at bound
  exact le_of_mul_le_mul_left bound (by norm_num)

end
end TileC
