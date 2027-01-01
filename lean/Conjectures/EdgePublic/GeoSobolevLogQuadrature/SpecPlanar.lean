import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecPointwise
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecFinish
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairConvRecover

noncomputable section
namespace GSQ
open GeoLogCrit Metric

structure PlanarData {n : ℕ} (x : Fin n → ℂ) (R K D C : ℝ) : Prop where
  hn : 2 ≤ n
  hn2 : (n:ℝ) = R^2
  hR : 0 < R
  hx : maximal R x
  hnear : ∀ (c : ℂ) (t : ℝ), 1 ≤ t → ((near x c t).card:ℝ) ≤ D*t^2
  hsq : ∀ (c : ℂ) (t : ℝ), 1 ≤ t → ‖c‖ + t ≤ (K-1)*R →
    LocalSq (pot x R (offset x R)) c t C
  hm : MicroMass x R D

theorem PlanarData.recover {n : ℕ} {x : Fin n → ℂ} {R K D C B T A E : ℝ}
    {J H : ℂ → ℂ → ℝ} (h : PlanarData x R K D C) (hD : 0 ≤ D)
    (hB : 1 ≤ B) (hK : 1+B/8 ≤ K) (hT : 1 ≤ T) (hT' : T ≤ R/8)
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hj : PairOK R J) (hh : PairOK R H)
    (hfar : ∀ p q, 2 ≤ ‖p-q‖ → J p q = H p q)
    (hz : ∀ p q, p ∉ ball 0 (B*T) → q ∉ ball 0 (B*T) → J p q = H p q)
    (hb : ∀ p q, p ≠ q → ‖p-q‖ < 2 → |J p q - H p q| ≤ A / T^2)
    (hg : GreenPairData H 0 (B*T))
    (hl : ∀ p q, |lapPair H p q| ≤ (E / T^2) * (1 + ‖p-q‖)^(-(3:ℝ))) :
    |pairVal x R J - ∑ i, (J (x i) (x i) - H (x i) (x i))| ≤
      36 * D^2 * B^2 * A + E * (pairConvCost * C * B^2 / (2 * Real.pi)^2) := by
  have ht := one_le_mul_of_one_le_of_one_le hB hT
  have hs : ‖(0:ℂ)‖ + B*T ≤ (K-1)*R := by
    rw [norm_zero,zero_add]
    linarith only [mul_le_mul_of_nonneg_left hT' (zero_le_one.trans hB),
      mul_le_mul_of_nonneg_right hK h.hR.le]
  exact pair_conv_recover h.hR h.hn2 h.hm h.hx.1 hD ht (zero_lt_one.trans_le hT)
    hA hE hj hh hfar hz hb hg (h.hsq _ _ ht hs) hl

theorem planar_data {K : ℝ} (hK : 1 ≤ K) :
    ∃ D C : ℝ, 0 < D ∧ 0 < C ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (a : S 2) (x : Fin n → ℂ),
      CapScale.Opt 0 (chart a (Real.sqrt n) ∘ x) → PlanarData x (Real.sqrt n) K D C := by
  obtain ⟨C,hC,hsq⟩ := pot_local_sq K hK
  obtain ⟨D,hD,hnear⟩ := near_bound
  obtain ⟨E,hE,hm⟩ := micro_mass
  refine ⟨D+E,C,by positivity,hC,?_⟩
  intro n hn a x ho
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR := Real.sqrt_pos.mpr hp
  refine ⟨hn,(Real.sq_sqrt hp.le).symm,hR,chart_maximal a hR ho,?_,hsq hn a x ho,?_⟩
  · intro c t ht
    exact (hnear hn a x ho c t ht).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hE.le) (sq_nonneg t))
  · intro c s hs M hM f hz hf
    exact (hm hn a x ho c s hs M hM f hz hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) hM) (sq_nonneg s))

def PlanarWindow (K : ℝ) : Prop :=
  ∀ D C : ℝ, 0 < D → 0 < C → ∃ A U : ℝ, 0 < A ∧ 1 ≤ U ∧
    ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R K D C →
      ∀ T : ℝ, U ≤ T → T ≤ R/8 → |nu x R (window T)| ≤ A * T ^ (-(1:ℝ)/16)

theorem planar_window_of_pow {K : ℝ}
    (h : ∀ D C : ℝ, 0 < D → 0 < C → ∃ A L₀ : ℝ, 0 < A ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (x : Fin n → ℂ) (R : ℝ), PlanarData x R K D C →
        ∀ L : ℝ, L₀ ≤ L → L^16 ≤ R/8 → |nu x R (window (L^16))| ≤ A / L) :
    PlanarWindow K := by
  intro D C hD hC
  obtain ⟨A,L₀,hA,hL₀,hh⟩ := h D C hD hC
  have hu := one_le_pow₀ hL₀ (n:=16)
  refine ⟨A,L₀^16,hA,hu,?_⟩
  intro n x R hx T hT hT'
  have ht := (zero_le_one.trans hu).trans hT
  let L := T ^ ((↑(16:ℕ):ℝ)⁻¹)
  have he : L^16 = T := Real.rpow_inv_natCast_pow ht (by norm_num)
  have hl : L₀ ≤ L := le_of_pow_le_pow_left₀ (n:=16) (by norm_num)
    (by unfold L; positivity) (hT.trans_eq he.symm)
  have hv := hh x R hx L hl (he.le.trans hT')
  rw [he,div_eq_mul_inv] at hv
  rw [show -(1:ℝ)/16 = -(↑(16:ℕ):ℝ)⁻¹ by norm_num,Real.rpow_neg ht]
  exact hv

theorem cap_pointwise_planar {K : ℝ} (hK : 1 ≤ K) (h : PlanarWindow K) : CapPointwise := by
  obtain ⟨D,C,hD,hC,hdata⟩ := planar_data hK
  obtain ⟨A,U,hA,hU,hbound⟩ := h D C hD hC
  exact cap_pointwise_chart hA hU (fun _ hn a x ho _ => hbound x _ (hdata hn a x ho))

theorem planar_qeb {K : ℝ} (hK : 1 ≤ K) (h : PlanarWindow K) : (by
  classical
  exact (let X := Fin 3 → ℝ
let dot := fun x y : X => ∑ i, x i*y i
let sphere := fun x => dot x x = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let good := fun (n : ℕ) (x : Fin n → X) => (∀ i, sphere (x i)) ∧ Function.Injective x
let kernel := fun s r : ℝ => if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let cost := fun (s : ℝ) (n : ℕ) (x : Fin n → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel s (chord (x i) (x j))
let opt := fun s n x => good n x ∧ ∀ y, good n y → cost s n x ≤ cost s n y

∀ P : ℕ → ℝ → ℝ, (∀ t, P 0 t = 1) → (∀ t, P 1 t = t) →
 (∀ (l : ℕ) t, ((l:ℝ)+2)*P (l+2) t = (2*(l:ℝ)+3)*t*P (l+1) t-((l:ℝ)+1)*P l t) →

let err := fun (c : ℕ → ℝ) (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ) =>
 c 0*((∑ i, w i)-1)^2 +
 ∑' l : ℕ, (2*(l:ℝ)+3)*c (l+1)*(∑ i, ∑ j, w i*w j*P (l+1) (dot (x i) (x j)))

∀ β : ℝ, 1 < β → β < 201/100 →
 ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ x, opt 0 n x →
 let e := err (fun l => (1+(l:ℝ)*((l:ℝ)+1))^(-β)) n x (fun _ => 1/(n:ℝ))
 c ≤ e*(n:ℝ)^β ∧ e*(n:ℝ)^β ≤ C)) :=
  spec_finish (cap_energy (cap_pointwise_planar hK h))

end GSQ
