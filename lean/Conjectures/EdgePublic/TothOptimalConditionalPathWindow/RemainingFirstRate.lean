import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingSchur
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCutFlow

namespace TothOCW.GoodTraj
noncomputable section
open Finset Matrix
open scoped Classical Matrix

lemma absorb_first_rate {d : ℕ} {β L q m r D B Y a c x f t z : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (hq : 0 < q) (hm : 0 < m)
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hY : 0 ≤ Y) (hc : 0 ≤ c)
    (hn : q*Y ≤ D) (he : m*r = x + f + t - D)
    (hx : x ≤ m*(a+z))
    (hf : f ≤ m*a + Real.sqrt (B*m*(96*D/β)) + c*m*L^(-(d:ℝ)/2)*Real.sqrt Y)
    (ht : t ≤ m*a + Real.sqrt (B*m*(96*D/β)) + c*m*L^(-(d:ℝ)/2)*Real.sqrt Y) :
    r ≤ 3*a + z + 192*B/β + 2*c^2*m*L^(-(d:ℝ))/q := by
  have h1 : Real.sqrt (B*m*(96*D/β)) ≤ D/4 + 96*B*m/β := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have hsq := sq_nonneg (D/4 - 96*B*m/β)
    simp only [div_eq_mul_inv] at hsq ⊢
    linarith only [hsq]
  have h2 : c*m*L^(-(d:ℝ)/2)*Real.sqrt Y ≤ D/4 + c^2*m^2*L^(-(d:ℝ))/q := by
    let u := c*m*L^(-(d:ℝ)/2)
    have hs : u^2 = c^2*m^2*L^(-(d:ℝ)) := by
      unfold u
      rw [mul_pow,mul_pow,sq (L^_),← Real.rpow_add hL,add_halves]
    rw [← hs]
    apply le_of_mul_le_mul_left _ hq
    rw [mul_add,mul_div_cancel₀ _ hq.ne']
    change q*(u*Real.sqrt Y) ≤ _
    have ht' := sq_nonneg (q * Real.sqrt Y / 2 - u)
    have hh := mul_le_mul_of_nonneg_left hn hq.le
    have hsq := Real.sq_sqrt hY
    nlinarith only [ht',hh,congrArg (fun z => q^2*z) hsq]
  apply le_of_mul_le_mul_left _ hm
  simp only [div_eq_mul_inv] at h1 h2 hf ht ⊢
  linarith only [he,hx,hf,ht,h1,h2]

variable {d L N j M K : ℕ} [NeZero L] {hd3 : 3 ≤ d} {hN : 0 < N} {hL : Even L}
  {x y : Tor d L} {β q A p : ℝ}
  (γ : GoodTraj d L N j hL (by omega) hN x y M K)

set_option maxHeartbeats 900000 in
lemma rem_step1_bound {rf : RemFlowConsts d} {A₀ C : ℝ}
    (hNash : RemNash hd3 rf.M_nash A₀ C) (hflow : RemFlow hd3 rf)
    (hC : 0 < C) (hrf : rf.C₀_rem = max 1 (C * (12:ℝ)^((d:ℝ)/2)))
    (hM : rf.M_sep ≤ M) (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hA₀ : A₀ ≤ A) (hA : rf.A₀_rem ≤ A) (hA' : Real.sqrt β ≤ A) (hLA : 100 * (A+1) ≤ (L:ℝ))
    (hNb : 8 * (d:ℝ) * β ≤ (N:ℝ)) (hN12 : 12 ∣ N) (hN24 : 24 ≤ N)
    (hK : (K:ℝ) ≤ (N:ℝ)/240)
    (hp : 0 ≤ p) (hp' : p ≤ rf.p₀_rem)
    (hboot : γ.RemSparse β q p (6*(rf.M_sp:ℝ)))
    (s : Fin (numLayers d N)) (F : Finset (Tor d L))
    (hF : F.Nonempty) (hs : sparseT (6*(rf.M_sp:ℝ)) F)
    (hdis : Disjoint (testPins s F) γ.step1BasePins) (hf : Disjoint F (γ.occAt s)) :
    let ex := (2:ℝ)^K * Real.exp (4*(d:ℝ)*Real.exp 1*β + (K:ℝ) - A)
    let jp := (d:ℝ)*(L:ℝ)^d*β/(N:ℝ)
    let reg := cutRegular rf A p
    γ.remReturnRateStep1 β q s F ≤
      3*(ex+21*(jp+reg)) +
        6*(rf.M_sp:ℝ)*(1+A)^((1:ℝ)/100)*(rf.C₀_rem*(Real.sqrt β)^(-(d:ℝ))) +
        192 * cutCost rf A β / β + 2*rf.C_dual^2*(F.card:ℝ)*(L:ℝ)^(-(d:ℝ))/q := by
  intro ex jp reg
  have hd : 0 < d := by omega
  have hβ := zero_lt_one.trans_le hβ1
  have hA1 := rf.hA₀_rem.trans hA
  have hA0 := zero_le_one.trans hA1
  have hL0 : (0:ℝ) < L := by linarith
  have hc := rf.hC_dual
  have hc0 := rf.hC₀_rem
  have hreg0 : 0 ≤ reg := by unfold reg cutRegular; have := rf.hC_rem; positivity
  have hjp : 0 ≤ jp := by unfold jp; positivity
  let P := γ.remPinP true s F
  have hP : softPins d L N ⊆ P := Finset.subset_union_left.trans Finset.subset_union_left
  let U := fun ω => γ.cutMat β q P ω s (numLayers d N)
  let g := fun ω => γ.remKilledF true hβ hq0 hq1 s F ω - etaT F
  have hg (ω : SwCfg d L N hd) (z : Tor d L) : |g ω z| ≤ 1 := by
    have hk := (γ.remKilledF_spec true hβ hq0 hq1 s F ω).2.1 z
    unfold g etaT
    simp only [Pi.sub_apply]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  let D := γ.remExp β q (fun ω => remDirichlet (U ω) (g ω))
  let Y := γ.remExp β q (fun ω => normSqT (g ω))
  have hY : 0 ≤ Y := γ.remExp_nonneg hβ hq0.le hq1.le (fun ω _ => normSqT_nonneg _)
  have hn : q*Y ≤ D := by
    unfold Y D U P
    rw [← γ.remExp_const_mul]
    simp_rw [γ.cutMat_full]
    exact γ.remExp_mono hβ hq0.le hq1.le (fun ω _ => (γ.remKilledF_spec true hβ hq0 hq1 s F ω).1 (g ω))
  have hD := (mul_nonneg hq0.le hY).trans hn
  have hB : 0 ≤ cutCost rf A β := by unfold cutCost; positivity
  have hreg (z : Fin d → ℤ) (r : Fin (numLayers d N)) :
      γ.remProb β q (fun ω => ¬ regSliceZ rf.Mstar
        (liftBlocked (L := L) z (γ.cutObstacles P ω r)) z A) ≤ reg := by
    exact (hflow γ hM hβ hq0.le hq1.le hA (Real.one_le_sqrt.mpr hβ1) hA' hLA hp hp'
      r (fun ω => remBlockedAtLayer hL hd hN (Equiv.swap x y) P r ω)
      (γ.cut_blocked_sub s r F) (hboot r) (fun _ : Fin 1 => z) (fun _ _ _ => 0)
      (fun _ _ _ h => absurd rfl h)
      (fun _ _ => ⟨by simp,fun _ => ⟨le_rfl,by positivity⟩,by simp⟩)
      (fun _ _ => 0)).1 0
  obtain ⟨m,hm⟩ := hN12
  have hm2 : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  obtain ⟨l,a,t,ha,hse,hfull⟩ := cut_middle hm0 hm s
  let e := cycLayer s l
  have hng (r : Fin (numLayers d N)) (R : ℕ) (hR : m ≤ R)
      (hh : r.val + 2*d*R < numLayers d N) (u : Tor d L) :
      γ.remProb β q (fun ω => ¬ γ.remNashGood P (liftT 0 u) A rf.M_nash r R ω) ≤
        20*(jp+reg) := by
    refine γ.remProb_not_remNashGood_le hβ hq0.le hq1.le P _ _ rf.hMstar_nash r
      (by omega) hh.le ?_ (fun _ => hreg _ _)
    have hle : (N:ℝ) ≤ 12*(R:ℝ) := by exact_mod_cast (show N ≤ 12*R by omega)
    linarith only [hK,hle]


  let cross := fun b : Bool => γ.remExp β q (fun ω => ipT
    ((if b then (U ω)ᵀ else U ω) *ᵥ etaT F) (g ω))
  let direct := γ.remExp β q (fun ω => ipT (U ω *ᵥ etaT F) (etaT F))
  have hmass : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have heq : (F.card:ℝ)*γ.remReturnRateStep1 β q s F = direct + cross false + cross true - D := by
    unfold remReturnRateStep1 direct cross D U P
    rw [mul_div_cancel₀ _ hmass.ne']
    simp only [γ.cutMat_full,ite_true,Bool.false_eq_true,ite_false]
    exact γ.rem_energy_identity_eq6 true hβ hq0 hq1 s F hdis
  have hx : direct ≤ (F.card:ℝ)*((ex+21*(jp+reg)) +
      6*(rf.M_sp:ℝ)*(1+A)^((1:ℝ)/100)*(rf.C₀_rem*(Real.sqrt β)^(-(d:ℝ)))) := by
    unfold direct U P
    simp_rw [γ.cutMat_full]
    have hm3 : m ≤ 3*m := by omega
    refine (γ.cut_direct hβ hq0.le hq1.le hs s hA0
      (fun ω u => γ.remNashGood P (liftT 0 u) A rf.M_nash e (3*m) ω)
      (c := rf.C₀_rem*(Real.sqrt β)^(-(d:ℝ))) (by positivity)
      (fun u _ => hng e (3*m) hm3 hse u) ?_).trans ?_
    · intro ω hω u hu hgu v
      have h1 := γ.cut_nash_peak (hd3 := hd3) hNash hC hrf hβ hq0.le hq1.le hNb hA₀ hA1 hLA hP hω s l
        (3*m) t (by omega) (by omega) hse (liftT 0 u) hgu v u (Or.inl (γ.cut_free hf ω hu))
      rwa [hfull] at h1
    · exact mul_le_mul_of_nonneg_left (sum_mono_pair (sum_mono_pair le_rfl
        (by linarith only [hjp,hreg0])) le_rfl) hmass.le
  have hb : ∀ b : Bool, cross b ≤ (F.card:ℝ)*(ex+21*(jp+reg)) +
        Real.sqrt (cutCost rf A β * (F.card:ℝ) * (96*D/β)) +
        rf.C_dual * (F.card:ℝ) * (L:ℝ)^(-(d:ℝ)/2) * Real.sqrt Y := by
    intro b
    let E := fun i : Fin m => γ.remExp β q (γ.cutEnergy β q P s l t (3*m) (m+i.val) b g)
    have hE (i : Fin m) : 0 ≤ E i := by
      apply γ.remExp_nonneg hβ hq0.le hq1.le
      intro ω _
      unfold cutEnergy
      dsimp only
      split_ifs <;> first | exact dirAll_nonneg _ _ | exact le_rfl
    have he : ∑ i, E i ≤ 4*(N:ℝ)/β * D := by
      unfold E
      rw [← γ.remExp_sum_fin]
      exact (γ.remExp_mono hβ hq0.le hq1.le
        (fun ω hω => γ.cut_energy_sum hβ hq0.le hq1.le hNb P hω s hm0 hfull hse g b)).trans_eq
        (γ.remExp_const_mul β q _ _)
    let r := fun i : Fin m => if b then m+i.val else m+i.val-1
    have hr (i : Fin m) : r i < 3*m := by unfold r; split <;> omega
    have hi : Function.Injective r := by
      intro i u h
      apply Fin.ext
      unfold r at h
      split at h <;> omega
    have hk : 2*K ≤ m := by
      have hcK : K * 240 ≤ N := by exact_mod_cast (show (K:ℝ) * 240 ≤ (N:ℝ) by linarith)
      omega
    obtain ⟨u,hEu,hJu⟩ := γ.cut_choose hβ hq0.le hq1.le P hm0 hm hk e ha hse r hr hi E hE hD he
    let i := m+u.val
    have hi0 : 0 < i := by unfold i; omega
    have hi1 : i < 3*m := by unfold i; omega
    let mid := cycLayer e (2*d*i)
    have hj' : γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound P ω
        (if b then mid else cycLayer e (2*d*(i-1)))) ≤ jp := by
      unfold mid i
      by_cases hh : b = true <;> simpa only [r,hh,Bool.false_eq_true,ite_true,ite_false] using hJu
    have hcMid : mid.val + 2*d*(3*m-i) < numLayers d N := by
      unfold mid
      rw [cut_round_val e hse hi1.le,Nat.add_assoc,← Nat.mul_add,Nat.add_sub_of_le hi1.le]
      exact hse
    have hce : e.val + 2*d*i < numLayers d N := by
      have := Nat.mul_le_mul_left (2*d) hi1.le
      unfold e
      omega
    let G := fun (ω : SwCfg d L N hd) (z : Tor d L) => γ.remNashGood P (liftT 0 z) A rf.M_nash
      (if b then mid else e) (if b then 3*m-i else i) ω
    have hbad (z : Tor d L) (_ : z ∈ F) : γ.remProb β q (fun ω => ¬ G ω z) ≤ 20*(jp+reg) := by
      have hi2 : m ≤ i ∧ m ≤ 3*m-i := by unfold i; omega
      unfold G
      by_cases hb : b = true
      · simp only [hb,ite_true]; exact hng mid _ hi2.2 hcMid z
      · simp only [hb,Bool.false_eq_true,ite_false]; exact hng e _ hi2.1 hce z
    refine (γ.cut_cross (hd3 := hd3) hflow hM hβ1 hq0.le hq1.le hA hA' hLA hp hp' hboot hs hf g hg b
      hi0 hi1 hfull G hbad ?_ hj' (fun z => hreg _ _)).trans ?_
    · intro ω hω z hz hgz v
      by_cases hb : b = true
      · simp only [hb,ite_true]
        simp only [G,hb,ite_true] at hgz
        have hend : cycLayer mid (0+2*d*(3*m-i)+t) = s := by
          unfold mid e
          rw [Nat.zero_add,cycLayer_add_val,cycLayer_add_val,← Nat.add_assoc (2*d*i),
            ← Nat.mul_add,Nat.add_sub_of_le hi1.le,← Nat.add_assoc,hfull]
          apply Fin.ext
          simp [cycLayer,Nat.mod_eq_of_lt s.isLt]
        have hi2 : m ≤ 3*m-i := by unfold i; omega
        have hr' : (cycLayer mid 0).val + 2*d*(3*m-i) < numLayers d N := by
          rw [cycLayer_zero]; exact hcMid
        have h1 := γ.cut_nash_peak (hd3 := hd3) hNash hC hrf hβ hq0.le hq1.le hNb hA₀ hA1 hLA hP hω mid
          0 (3*m-i) t (by omega) (by omega) hr' (liftT 0 z) (by rw [cycLayer_zero]; exact hgz)
          z v (Or.inr (by rw [hend]; exact γ.cut_free hf ω hz))
        rwa [Nat.zero_add] at h1
      · simp only [hb,Bool.false_eq_true,ite_false]
        simp only [G,hb,Bool.false_eq_true,ite_false] at hgz
        have hi2 : m ≤ i := by unfold i; omega
        have h1 := γ.cut_nash_peak (hd3 := hd3) hNash hC hrf hβ hq0.le hq1.le hNb hA₀ hA1 hLA hP hω s l
          i 0 (by omega) (by omega) hce (liftT 0 z) hgz v z (Or.inl (γ.cut_free hf ω hz))
        rwa [Nat.add_zero] at h1
    · exact sum_mono_pair (sum_mono_pair
        (mul_le_mul_of_nonneg_left (le_of_eq (by unfold jp; ring)) hmass.le)
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEu (mul_nonneg hB hmass.le)))) le_rfl
  exact absorb_first_rate (d := d) hβ hL0 hq0 hmass hD hB hY hc.le hn heq hx (hb false) (hb true)
end
end TothOCW.GoodTraj
