import Mathlib
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.Defs
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.Analysis
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.Sound
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.Glue
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.Sched
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.RunLo0
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.RunLo1
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.RunLo2
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.RunLo3
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.RunHi0
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.RunHi1
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.RunHi2
import Conjectures.EdgePublic.GeoCompetitionShootingCertificate.RunHi3

namespace GeoShootAux

theorem asm_step {B H A N : ℕ} {st st' : St} {x : ℝ × ℝ × ℝ × ℝ}
    (h : stepI B H A N st = some st') (henc : EncSt B st x) :
    ∃ U U1 V V1 : ℝ → ℝ,
      (∀ τ : ℝ, |τ| < 2/(H:ℝ) → HasDerivAt U (U1 τ) τ ∧ HasDerivAt U1 (V τ ^ 2 * U τ) τ ∧
          HasDerivAt V (V1 τ) τ ∧ HasDerivAt V1 (U τ ^ 2 * V τ) τ) ∧
      U 0 = x.1 ∧ U1 0 = x.2.1 ∧ V 0 = x.2.2.1 ∧ V1 0 = x.2.2.2 ∧
      EncSt B st' (U (1/(H:ℝ)), U1 (1/(H:ℝ)), V (1/(H:ℝ)), V1 (1/(H:ℝ))) := by
  obtain ⟨u0, u1, v0, v1⟩ := x
  obtain ⟨hA, h2A, hu0, hv0, hu1, hv1, hsound⟩ := stepI_sound h henc
  obtain ⟨α, β, γ, hc⟩ := exists_isCoef (H:ℝ) u0 u1 v0 v1
  have hAr : (0:ℝ) < (A:ℝ) := by exact_mod_cast hA
  have h2Ar : 2 * (A:ℝ) ≤ (H:ℝ) := by exact_mod_cast h2A
  have hAH : (A:ℝ) < (H:ℝ) := by linarith
  have hH1 : (1:ℝ) ≤ (H:ℝ) := by
    have : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
    linarith
  have hb := coef_bound hc hAr hAH hu0 hv0 hu1 hv1
  obtain ⟨U, U1, V, V1, hd, e0, e1, e2, e3, htail⟩ := series_step hc hAr hAH hH1 hb
  refine ⟨U, U1, V, V1, ?_, e0, e1, e2, e3, ?_⟩
  · intro τ hτ
    apply hd τ
    have hHpos : (0:ℝ) < (H:ℝ) := by linarith
    have : 2 / (H:ℝ) ≤ 1 / (A:ℝ) := by
      rw [div_le_div_iff₀ hHpos hAr]; linarith
    linarith
  · obtain ⟨t1, t2, t3, t4⟩ := htail N
    exact hsound α β γ hc _ _ _ _ t1 t2 t3 t4

theorem asm_run {B H : ℕ} : ∀ (sched : List (ℕ × ℕ)) (st st' : St) (x : ℝ × ℝ × ℝ × ℝ),
    sched ≠ [] → runI B H sched st = some st' → EncSt B st x →
    ∃ U U1 V V1 : ℕ → ℝ → ℝ,
      (∀ k < sched.length, ∀ τ : ℝ, |τ| < 2/(H:ℝ) →
        HasDerivAt (U k) (U1 k τ) τ ∧ HasDerivAt (U1 k) (V k τ ^ 2 * U k τ) τ ∧
        HasDerivAt (V k) (V1 k τ) τ ∧ HasDerivAt (V1 k) (U k τ ^ 2 * V k τ) τ) ∧
      (∀ k, k + 1 < sched.length → U (k+1) 0 = U k (1/(H:ℝ)) ∧ U1 (k+1) 0 = U1 k (1/(H:ℝ)) ∧
        V (k+1) 0 = V k (1/(H:ℝ)) ∧ V1 (k+1) 0 = V1 k (1/(H:ℝ))) ∧
      U 0 0 = x.1 ∧ U1 0 0 = x.2.1 ∧ V 0 0 = x.2.2.1 ∧ V1 0 0 = x.2.2.2 ∧
      EncSt B st' (U (sched.length - 1) (1/(H:ℝ)), U1 (sched.length - 1) (1/(H:ℝ)),
        V (sched.length - 1) (1/(H:ℝ)), V1 (sched.length - 1) (1/(H:ℝ))) := by
  intro sched
  induction sched with
  | nil => intro st st' x h; exact absurd rfl h
  | cons a rest ih =>
    intro st st' x _ hrun henc
    obtain ⟨A, N⟩ := a
    simp only [runI] at hrun
    cases hs : stepI B H A N st with
    | none => rw [hs] at hrun; simp at hrun
    | some st1 =>
      rw [hs] at hrun
      simp only at hrun
      obtain ⟨P, P1, Q, Q1, hd0, e0, e1, e2, e3, henc1⟩ := asm_step hs henc
      by_cases hrest : rest = []
      · subst hrest
        simp only [runI, Option.some.injEq] at hrun
        subst hrun
        refine ⟨fun _ => P, fun _ => P1, fun _ => Q, fun _ => Q1, ?_, ?_, e0, e1, e2, e3, ?_⟩
        · intro k _ τ hτ; exact hd0 τ hτ
        · intro k hk; simp at hk
        · simpa using henc1
      · obtain ⟨U, U1, V, V1, hd, hm, f0, f1, f2, f3, hfin⟩ := ih st1 st' _ hrest hrun henc1
        refine ⟨fun k => Nat.casesOn k P U, fun k => Nat.casesOn k P1 U1,
          fun k => Nat.casesOn k Q V, fun k => Nat.casesOn k Q1 V1, ?_, ?_, e0, e1, e2, e3, ?_⟩
        · intro k hk τ hτ
          cases k with
          | zero => exact hd0 τ hτ
          | succ k =>
            have hk' : k < rest.length := by simpa using hk
            exact hd k hk' τ hτ
        · intro k hk
          cases k with
          | zero => exact ⟨f0, f1, f2, f3⟩
          | succ k =>
            have hk' : k + 1 < rest.length := by simpa using hk
            exact hm k hk'
        · have hpos : 0 < rest.length := List.length_pos_of_ne_nil hrest
          have hl : (A, N) :: rest = (A, N) :: rest := rfl
          have : ((A, N) :: rest).length - 1 = (rest.length - 1) + 1 := by
            simp only [List.length_cons]; omega
          rw [this]
          exact hfin


theorem lo_run : runI 320 64 schedAll loB0 = some loB4 := by
  unfold schedAll
  refine asm_runI_append _ _ _ _ _ lo_runF0 ?_
  refine asm_runI_append _ _ _ _ _ lo_runF1 ?_
  refine asm_runI_append _ _ _ _ _ lo_runF2 ?_
  exact lo_runF3

theorem hi_run : runI 320 64 schedAll hiB0 = some hiB4 := by
  unfold schedAll
  refine asm_runI_append _ _ _ _ _ hi_runF0 ?_
  refine asm_runI_append _ _ _ _ _ hi_runF1 ?_
  refine asm_runI_append _ _ _ _ _ hi_runF2 ?_
  exact hi_runF3

theorem asm_sched_len : schedAll.length = 544 := by decide +kernel

theorem asm_pow : (2:ℝ)^320 = 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576 := by
  rw [show (320:ℕ) = 160 + 160 from rfl, pow_add]
  norm_num

theorem asm_core (st0 stK : St) (s : ℝ) (hrun : runI 320 64 schedAll st0 = some stK)
    (hinit : EncSt 320 st0 (1, s, 1, -s)) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧ u 0 = 1 ∧ v 0 = 1 ∧
      deriv u 0 = s ∧ deriv v 0 = -s ∧
      (∀ t ∈ Set.Icc (0:ℝ) (17/2),
        deriv (deriv u) t = v t ^ 2 * u t ∧ deriv (deriv v) t = u t ^ 2 * v t) ∧
      EncSt 320 stK (u (17/2), deriv u (17/2), v (17/2), deriv v (17/2)) := by
  have hne : schedAll ≠ [] := by
    intro h
    have := asm_sched_len
    rw [h] at this
    simp at this
  obtain ⟨U, U1, V, V1, hd, hm, e0, e1, e2, e3, hfin⟩ := asm_run schedAll st0 stK _ hne hrun hinit
  rw [asm_sched_len] at hd hm hfin
  obtain ⟨u, v, hu, hv, u0, v0, du0, dv0, hode, uT, vT, duT, dvT⟩ :=
    glue_ode 544 (by norm_num) ((64:ℕ):ℝ) (by norm_num) U U1 V V1 hd hm
  have hT : ((544:ℕ):ℝ) / ((64:ℕ):ℝ) = 17/2 := by norm_num
  rw [hT] at hode uT vT duT dvT
  refine ⟨u, v, hu, hv, ?_, ?_, ?_, ?_, hode, ?_⟩
  · rw [u0, e0]
  · rw [v0, e2]
  · rw [du0, e1]
  · rw [dv0, e3]
  · rw [uT, vT, duT, dvT]
    exact hfin

theorem asm_lo_init : EncSt 320 loB0 (1, (1509990676945072089152775061290982570554915320883075459898188:ℝ)/10^60 + -1*2/10^60, 1, -((1509990676945072089152775061290982570554915320883075459898188:ℝ)/10^60 + -1*2/10^60)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Enc, loB0, asm_pow] <;> rw [abs_le] <;> constructor <;> norm_num

theorem asm_hi_init : EncSt 320 hiB0 (1, (1509990676945072089152775061290982570554915320883075459898188:ℝ)/10^60 + 1*2/10^60, 1, -((1509990676945072089152775061290982570554915320883075459898188:ℝ)/10^60 + 1*2/10^60)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Enc, hiB0, asm_pow] <;> rw [abs_le] <;> constructor <;> norm_num

theorem asm_lo_fin (y : ℝ × ℝ × ℝ × ℝ) (h : EncSt 320 loB4 y) : 0 < y.2.2.2 := by
  obtain ⟨-, -, -, h⟩ := h
  simp only [Enc, loB4] at h
  rw [abs_le] at h
  by_contra hneg
  have h1 : y.2.2.2 * (2:ℝ)^320 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (by positivity)
  rw [asm_pow] at h h1
  have h2 := h.1
  norm_num at h2
  linarith

theorem asm_hi_fin (y : ℝ × ℝ × ℝ × ℝ) (h : EncSt 320 hiB4 y) : y.2.2.1 < 0 := by
  obtain ⟨-, -, h, -⟩ := h
  simp only [Enc, hiB4] at h
  rw [abs_le] at h
  by_contra hneg
  have h1 : 0 ≤ y.2.2.1 * (2:ℝ)^320 := mul_nonneg (not_lt.mp hneg) (by positivity)
  rw [asm_pow] at h h1
  have h2 := h.2
  norm_num at h2
  linarith


end GeoShootAux

theorem Conjectures.EdgePublic.GeoCompetitionShootingCertificate : (by
  classical
  exact (let p := (1509990676945072089152775061290982570554915320883075459898188:ℝ)/10^60
let T := (17:ℝ)/2
∀ i : ℝ, i = -1 ∨ i = 1 →
 ∃ u v : ℝ → ℝ, ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
 u 0 = 1 ∧ v 0 = 1 ∧ deriv u 0 = p+i*2/10^60 ∧ deriv v 0 = -deriv u 0 ∧
 (∀ t ∈ Set.Icc 0 T, deriv (deriv u) t = v t^2*u t ∧ deriv (deriv v) t = u t^2*v t) ∧
 (i = -1 → 0 < deriv v T) ∧ (i = 1 → v T < 0))) := by
  classical
  intro p T i hi
  rcases hi with rfl | rfl
  · obtain ⟨u, v, hu, hv, u0, v0, du0, dv0, hode, hfin⟩ :=
      GeoShootAux.asm_core _ _ _ GeoShootAux.lo_run GeoShootAux.asm_lo_init
    refine ⟨u, v, hu, hv, u0, v0, du0, ?_, hode, ?_, ?_⟩
    · rw [dv0, du0]
    · intro _
      exact GeoShootAux.asm_lo_fin _ hfin
    · intro h
      norm_num at h
  · obtain ⟨u, v, hu, hv, u0, v0, du0, dv0, hode, hfin⟩ :=
      GeoShootAux.asm_core _ _ _ GeoShootAux.hi_run GeoShootAux.asm_hi_init
    refine ⟨u, v, hu, hv, u0, v0, du0, ?_, hode, ?_, ?_⟩
    · rw [dv0, du0]
    · intro h
      norm_num at h
    · intro _
      exact GeoShootAux.asm_hi_fin _ hfin
