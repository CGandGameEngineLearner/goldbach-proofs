import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCutEnergy
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingCutExit
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingSparse

namespace TothOCW.GoodTraj
noncomputable section

open Finset Matrix
open scoped Classical Matrix


set_option maxHeartbeats 700000 in
def RemFlow {d : ℕ} (hd3 : 3 ≤ d) (rf : RemFlowConsts d) : Prop :=
    ∀ {L' N' j' : ℕ} [NeZero L'] {hL' : Even L'} {hN' : 0 < N'} {xp yp : Tor d L'} {M'' Kj : ℕ}
        (γ' : GoodTraj d L' N' j' hL' (by omega) hN' xp yp M'' Kj), rf.M_sep ≤ M'' →
        ∀ {β q : ℝ}, 0 < β → 0 ≤ q → q ≤ 1 → ∀ {A s p' : ℝ}, rf.A₀_rem ≤ A → 1 ≤ s → s ≤ A →
        100 * (A + 1) ≤ (L' : ℝ) → 0 ≤ p' → p' ≤ rf.p₀_rem →
        ∀ (s_mid : Fin (numLayers d N')) (B_rem : SwCfg d L' N' (by omega) → Finset (Tor d L')),
        (∀ ω, B_rem ω ⊆ γ'.remBlockedEAt s_mid ω) →
        (∀ F : Finset (Tor d L'), F.Nonempty → sparseT (6 * (rf.M_sp : ℝ)) F →
          γ'.remProb β q (fun ω => F ⊆ γ'.remBlockedEAt s_mid ω) ≤ p' ^ F.card) →
        ∀ {m : ℕ} (x : Fin m → (Fin d → ℤ))
        (sourceMass : SwCfg d L' N' (by omega) → Fin m → (Fin d → ℤ) → ℝ),
        (∀ ω i y, sourceMass ω i y ≠ 0 →
          regSliceZ rf.Mstar (liftBlocked (L := L') (x i) (γ'.occAt s_mid ∪ B_rem ω)) (x i) A ∧
          rhoZ y (x i) ≤ A ∧ redT (L := L') y ∉ γ'.occAt s_mid ∪ B_rem ω) →
        (∀ ω i, (Function.support (sourceMass ω i)).Finite ∧
          (∀ y : Fin d → ℤ, 0 ≤ sourceMass ω i y ∧ sourceMass ω i y ≤ rf.C₀_rem * s ^ (-(d : ℝ))) ∧
          (∑' y : Fin d → ℤ, sourceMass ω i y) ≤ 1) →
        ∀ (Y : SwCfg d L' N' (by omega) → Tor d L' → ℝ),
        let B_tot := fun ω => γ'.occAt s_mid ∪ B_rem ω
        let Λ := fun (ω : SwCfg d L' N' (by omega)) (i : Fin m) (v : Tor d L') =>
          ∑' y : Fin d → ℤ, if redT (L := L') y = v then sourceMass ω i y else 0
        (∀ i : Fin m, γ'.remProb β q (fun ω => ¬ regSliceZ rf.Mstar (liftBlocked (L := L') (x i) (B_tot ω)) (x i) A) ≤
          rf.C_rem * A ^ d * p' ^ (2 * d - 1) + rf.C_rem * Real.exp (-rf.c_rem * A ^ rf.ξ_rem)) ∧
        (γ'.remExp β q (fun ω => |∑ v : Tor d L', (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
          Real.sqrt ((m : ℝ) ^ 2 * rf.C_dual * s ^ ((2 : ℝ) - (d : ℝ)) *
            γ'.remExp β q (fun ω => dirAll (B_tot ω) (Y ω))) +
          rf.C_dual * (m : ℝ) * (L' : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (γ'.remExp β q (fun ω => normSqT (Y ω)))) ∧
        (Function.Injective (fun i => redT (L := L') (x i)) →
          (∀ z : Tor d L', ∀ r : ℝ, 0 ≤ r →
            ((Finset.univ.filter (fun i : Fin m => rhoT (redT (L := L') (x i)) z ≤ r)).card : ℝ) ≤
              (6 * (rf.M_sp : ℝ)) * (1 + r) ^ ((1 : ℝ) / 100)) →
          γ'.remExp β q (fun ω => |∑ v : Tor d L', (∑ i : Fin m, Λ ω i v) * Y ω v|) ≤
          Real.sqrt (200 * rf.C_dual * (6 * (rf.M_sp : ℝ)) * (m : ℝ) *
            (A ^ ((1 : ℝ) / 100) * s ^ ((2 : ℝ) - (d : ℝ)) +
             A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) +
             A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100)) *
            γ'.remExp β q (fun ω => dirAll (B_tot ω) (Y ω))) +
          rf.C_dual * (m : ℝ) * (L' : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (γ'.remExp β q (fun ω => normSqT (Y ω))))

set_option maxHeartbeats 700000 in
def RemNash {d : ℕ} (hd3 : 3 ≤ d) (M_nash : ℕ) (A₀_nash C_pt : ℝ) : Prop :=
    ∀ {L N j : ℕ} [NeZero L] {hL : Even L} {hN : 0 < N} {x y : Tor d L} {M' K_jump : ℕ}
      (γ : GoodTraj d L N j hL (by omega) hN x y M' K_jump)
      {β : ℝ}, 0 < β → 8 * (d : ℝ) * β ≤ (N : ℝ) →
      ∀ (P : Finset (VNet d L N)) {ω : SwCfg d L N (by omega)}, γ.isRemCfg ω →
      ∀ (x₀ : Fin d → ℤ) {A : ℝ}, A₀_nash ≤ A → ∀ {R_lift : ℕ},
      A + 2 ≤ (R_lift : ℝ) → (R_lift : ℝ) < (L : ℝ) / 2 →
      ∀ (s_start : Fin (numLayers d N)) {R : ℕ} (_ : 2 ≤ R) (hno_seam : s_start.val + 2 * d * R < numLayers d N),
      let B_at := fun s : Fin (numLayers d N) =>
        γ.occAt s ∪ remBlockedAtLayer hL (by omega) hN (Equiv.swap x y) P s ω
      ((Finset.univ.filter (fun r : Fin R =>
        ¬ (γ.RemJumpFreeRound P ω (cycLayer s_start (2 * d * r.val)) ∧
           nashSparseT (B_at (cycLayer s_start (2 * d * r.val))) x₀ A M_nash R_lift))).card : ℝ) ≤ (R : ℝ) / 10 →
      ∀ u ∈ boxT x₀ A, ∀ v ∈ boxT x₀ A, u ∉ B_at s_start →
        v ∉ B_at ⟨s_start.val + 2 * d * R, hno_seam⟩ →
        γ.remSegBoxSeq β P ω x₀ A (cycLayer s_start) (2 * d * R) v u ≤
          C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)

variable {d L N j M K : ℕ} [NeZero L] {hd3 : 3 ≤ d} {hN : 0 < N} {hL : Even L}
  {x y : Tor d L} {β q A p : ℝ}
  (γ : GoodTraj d L N j hL (by omega) hN x y M K)

set_option maxHeartbeats 700000 in
lemma cut_nash_peak {rf : RemFlowConsts d} {A₀ C : ℝ}
    (hNash : RemNash hd3 rf.M_nash A₀ C)
    (hC : 0 < C) (hrf : rf.C₀_rem = max 1 (C * (12:ℝ)^((d:ℝ)/2)))
    (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hNb : 8 * (d:ℝ) * β ≤ (N:ℝ))
    (hA₀ : A₀ ≤ A) (hA : 1 ≤ A) (hLA : 100 * (A+1) ≤ (L:ℝ))
    {P : Finset (VNet d L N)} (hP : softPins d L N ⊆ P)
    {ω : SwCfg d L N (by omega)} (hω : γ.isRemCfg ω)
    (s : Fin (numLayers d N)) (l R t : ℕ)
    (hR : 2 ≤ R) (hN12 : N ≤ 12*R) (hs : (cycLayer s l).val + 2*d*R < numLayers d N)
    (x₀ : Fin d → ℤ) (hg : γ.remNashGood P x₀ A rf.M_nash (cycLayer s l) R ω)
    (v u : Tor d L)
    (hf : u ∉ γ.cutObstacles P ω s ∨ v ∉ γ.cutObstacles P ω (cycLayer s (l+2*d*R+t))) :
    γ.cutBox β q P ω x₀ A s (l+2*d*R+t) v u ≤ rf.C₀_rem * (Real.sqrt β) ^ (-(d:ℝ)) := by
  have hd : 0 < d := by omega
  have hc := rf.hC₀_rem
  refine γ.cutBox_peak hβ hq0 hq1 hP hω x₀ A s l (2*d*R) t
    (by have hRpos : 0 < R := by omega
        positivity) (by positivity) ?_ v u hf
  intro w hw z hz hw' hz'
  have hRL : ((L / 4 + 2 : ℕ) : ℝ) < (L:ℝ)/2 := by
    have he : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L:ℝ) := by exact_mod_cast Nat.mul_div_le L 4
    push_cast
    linarith
  have hAR : A+2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have he : (L:ℝ) < 4*((L / 4 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show L < 4 * (L / 4 + 1) by omega)
    push_cast at he ⊢
    linarith
  have ht : cycLayer s (l+2*d*R) = ⟨(cycLayer s l).val+2*d*R, hs⟩ := by
    rw [← cycLayer_add_val]
    exact Fin.ext (Nat.mod_eq_of_lt hs)
  rw [ht] at hz'
  refine (hNash γ hβ hNb P hω x₀ hA₀ hAR hRL _ hR hs hg w hw z hz hw' hz').trans ?_
  have hR_ge : (N : ℝ) ≤ 12 * (R : ℝ) := by exact_mod_cast hN12
  have hrat : β / 12 ≤ (R : ℝ) * β / (N : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hN)]
    linarith only [mul_le_mul_of_nonneg_left hR_ge hβ.le]
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hrat
    (show -(d : ℝ) / 2 ≤ 0 by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  rw [Real.div_rpow hβ.le (by norm_num : (0 : ℝ) ≤ 12), neg_div,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 12), div_inv_eq_mul] at hpow
  rw [neg_div, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ.le,
    show ((1 : ℝ) / 2) * -(d : ℝ) = -((d : ℝ) / 2) by ring]
  have hC' : C * (12 : ℝ) ^ ((d : ℝ) / 2) ≤ rf.C₀_rem := by rw [hrf]; exact le_max_right _ _
  exact (mul_le_mul_of_nonneg_left hpow hC.le).trans (by
    rw [mul_comm (β ^ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC' (by positivity))

set_option maxHeartbeats 700000 in
lemma cut_cross {rf : RemFlowConsts d} (hflow : RemFlow hd3 rf)
    (hM : rf.M_sep ≤ M) (hβ1 : 1 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hA : rf.A₀_rem ≤ A) (hA' : Real.sqrt β ≤ A) (hLA : 100 * (A+1) ≤ (L:ℝ))
    (hp : 0 ≤ p) (hp' : p ≤ rf.p₀_rem)
    (hboot : γ.RemSparse β q p (6*(rf.M_sp:ℝ)))
    {s : Fin (numLayers d N)} {F : Finset (Tor d L)} (hs : sparseT (6*(rf.M_sp:ℝ)) F)
    (hf : Disjoint F (γ.occAt s))
    (g : SwCfg d L N (by omega) → Tor d L → ℝ) (hg : ∀ ω v, |g ω v| ≤ 1)
    (back : Bool) {l R i t : ℕ} (hi : 0 < i) (hi' : i < R)
    (h : l + 2*d*R + t = numLayers d N)
    (G : SwCfg d L N (by omega) → Tor d L → Prop) {bad : ℝ}
    (hbad : ∀ u ∈ F, γ.remProb β q (fun ω => ¬ G ω u) ≤ bad)
    (hpeak : ∀ ω, γ.isRemCfg ω → ∀ u ∈ F, G ω u → ∀ v,
      let P := γ.remPinP true s F
      let mid := cycLayer (cycLayer s l) (2*d*i)
      (if back then γ.cutBox β q P ω (liftT 0 u) A mid (2*d*(R-i)+t) u v
       else γ.cutBox β q P ω (liftT 0 u) A s (l+2*d*i) v u) ≤ rf.C₀_rem * (Real.sqrt β) ^ (-(d:ℝ)))
    (hJF : γ.remProb β q (fun ω => ¬ γ.RemJumpFreeRound (γ.remPinP true s F) ω
      (if back then cycLayer (cycLayer s l) (2*d*i) else cycLayer (cycLayer s l) (2*d*(i-1)))) ≤
      (d:ℝ) * (L:ℝ)^d * β / (N:ℝ))
    (hreg : ∀ u : Tor d L, γ.remProb β q (fun ω => ¬ regSliceZ rf.Mstar
      (liftBlocked (L := L) (liftT 0 u) (γ.cutObstacles (γ.remPinP true s F) ω
        (cycLayer (cycLayer s l) (2*d*i)))) (liftT 0 u) A) ≤ cutRegular rf A p) :
    let P := γ.remPinP true s F
    let E := γ.remExp β q (γ.cutEnergy β q P s l t R i back g)
    let U := fun ω => γ.cutMat β q P ω s (numLayers d N)
    γ.remExp β q (fun ω => ipT ((if back then (U ω)ᵀ else U ω) *ᵥ etaT F) (g ω)) ≤
      (F.card : ℝ) * ((2:ℝ)^K * Real.exp (4*(d:ℝ)*Real.exp 1*β + (K:ℝ) - A) +
        (bad + ((d:ℝ)*(L:ℝ)^d*β/(N:ℝ) + cutRegular rf A p))) +
      Real.sqrt (cutCost rf A β * (F.card:ℝ) * E) +
      rf.C_dual * (F.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (γ.remExp β q (fun ω => normSqT (g ω))) := by
  intro P E U
  have hd : 0 < d := by omega
  have hβ := zero_lt_one.trans_le hβ1
  have hA0 := zero_le_one.trans (rf.hA₀_rem.trans hA)
  let k := l+2*d*i
  let n := 2*d*(R-i)+t
  have hk : 0 < k := by unfold k; positivity
  have hn : 0 < n := by
    unfold n
    have hRi : 0 < R-i := by omega
    positivity
  have hkn : k+n = numLayers d N := by
    unfold k n
    rw [← h,← Nat.add_assoc,Nat.add_assoc l,← Nat.mul_add,Nat.add_sub_of_le hi'.le]
  let mid := cycLayer (cycLayer s l) (2*d*i)
  have hmid : cycLayer s k = mid := (cycLayer_add_val s l (2*d*i)).symm
  have hend : cycLayer mid n = s := by
    rw [← hmid,cycLayer_add_val,hkn]
    apply Fin.ext
    simp [cycLayer,Nat.mod_eq_of_lt s.isLt]
  let Aseg := fun ω => γ.cutMat β q P ω s k
  let Bseg := fun ω => γ.cutMat β q P ω mid n
  let X := fun ω => if back then (Bseg ω)ᵀ else Aseg ω
  let Y := fun ω => (if back then Aseg ω else (Bseg ω)ᵀ) *ᵥ g ω
  let Z := fun ω (u : Tor d L) => if back then (γ.cutBox β q P ω (liftT 0 u) A mid n)ᵀ
    else γ.cutBox β q P ω (liftT 0 u) A s k
  let J := fun ω => γ.RemJumpFreeRound P ω (if back then mid else cycLayer (cycLayer s l) (2*d*(i-1)))
  let B := fun ω => remBlockedAtLayer hL hd hN (Equiv.swap x y) P mid ω
  let Reg := fun ω (u : Tor d L) => regSliceZ rf.Mstar (liftBlocked (L := L) (liftT 0 u)
    (γ.cutObstacles P ω mid)) (liftT 0 u) A
  let Good := fun ω u => G ω u ∧ (J ω ∧ Reg ω u)
  have hprob (u : Tor d L) (hu : u ∈ F) : γ.remProb β q (fun ω => ¬ Good ω u) ≤
      bad + ((d:ℝ)*(L:ℝ)^d*β/(N:ℝ) + cutRegular rf A p) := by
    refine (γ.remProb_not_and_le hβ hq0 hq1 (fun ω => G ω u) (fun ω => J ω ∧ Reg ω u)).trans
      (sum_mono_pair (hbad u hu) ?_)
    exact (γ.remProb_not_and_le hβ hq0 hq1 J (fun ω => Reg ω u)).trans
      (sum_mono_pair hJF (hreg u))


  have hX (ω : SwCfg d L N hd) :
      (∀ v u, 0 ≤ X ω v u) ∧ (∀ u, ∑ v, X ω v u ≤ 1) := by
    unfold X
    split
    · obtain ⟨h1,h2,_⟩ := γ.cut_substoch hβ hq0 hq1 P ω mid n
      exact ⟨fun v u => h1 u v,h2⟩
    · obtain ⟨h1,_,h3⟩ := γ.cut_substoch hβ hq0 hq1 P ω s k
      exact ⟨h1,h3⟩
  have hZ (ω : SwCfg d L N hd) (u v : Tor d L) :
      0 ≤ Z ω u v u ∧ Z ω u v u ≤ X ω v u := by
    unfold X Z
    split
    · have h1 := γ.cut_estimates hβ hq0 hq1 P ω (liftT 0 u) A mid n u v
      exact ⟨h1.1,h1.2.1⟩
    · have h1 := γ.cut_estimates hβ hq0 hq1 P ω (liftT 0 u) A s k v u
      exact ⟨h1.1,h1.2.1⟩
  have hP : softPins d L N ⊆ P := Finset.subset_union_left.trans Finset.subset_union_left
  have hsupp (ω : SwCfg d L N hd) (hω : γ.isRemCfg ω) (u : Tor d L) (hu : u ∈ F)
      (v : Tor d L) (hz : Z ω u v u ≠ 0) :
      v ∈ boxT (liftT 0 u) A ∧ v ∉ γ.cutObstacles P ω mid := by
    have hfree := γ.cut_free hf ω hu
    unfold Z at hz
    split at hz
    · rw [Matrix.transpose_apply] at hz
      have ho := γ.cutBox_support hP hω hz
      rw [hend] at ho
      exact ⟨(γ.cutBox_inside hn hz).2,fun h => hfree (ho.mpr h)⟩
    · have ho := γ.cutBox_support hP hω hz
      rw [hmid] at ho
      exact ⟨(γ.cutBox_inside hk hz).1,fun h => hfree (ho.mp h)⟩
  have hY (ω : SwCfg d L N hd) (v : Tor d L) : |Y ω v| ≤ 1 := by
    let W := if back then Aseg ω else (Bseg ω)ᵀ
    have hw : (∀ v u, 0 ≤ W v u) ∧ (∀ v, ∑ u, W v u ≤ 1) := by
      unfold W
      split
      · obtain ⟨h1,h2,_⟩ := γ.cut_substoch hβ hq0 hq1 P ω s k
        exact ⟨h1,h2⟩
      · obtain ⟨h1,_,h3⟩ := γ.cut_substoch hβ hq0 hq1 P ω mid n
        exact ⟨fun v u => h1 u v,h3⟩
    refine (cut_abs_mulVec (B := W) hw.1 (fun _ _ => le_rfl) (g ω) v).trans ?_
    exact (Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (hw.1 v u) (hg ω u)).trans (hw.2 v)
  have hY2 : γ.remExp β q (fun ω => normSqT (Y ω)) ≤ γ.remExp β q (fun ω => normSqT (g ω)) := by
    apply γ.remExp_mono hβ hq0 hq1
    intro ω _
    unfold Y
    split
    · exact (γ.cut_norm hβ hq0 hq1 P ω s k (g ω)).1
    · exact (γ.cut_norm hβ hq0 hq1 P ω mid n (g ω)).2
  have hx (u : Tor d L) (_ : u ∈ F) :
      γ.remExp β q (fun ω => ∑ v, (X ω v u - Z ω u v u)) ≤
        (2:ℝ)^K * Real.exp (4*(d:ℝ)*Real.exp 1*β + (K:ℝ) - A) := by
    by_cases hback : back = true
    · simp only [X,Z,hback,ite_true,Matrix.transpose_apply]
      exact γ.cut_exit_reverse hβ hq0 hq1 P u hA0 mid (k := n) (by omega)
    · simp only [X,Z,hback,ite_false]
      exact γ.cut_exit_forward hβ hq0 hq1 P u hA0 s (k := k) (by omega)
  have hb := (remExp_cross_slice_le (hd3 := hd3) γ rf hflow hM hβ1 hq0 hq1 hA hA' hLA hp hp'
    mid B (γ.cut_blocked_sub s mid F) (hboot mid) F X (fun ω _ => (hX ω).1)
    (fun ω _ u _ => (hX ω).2 u) Z (fun ω _ u _ v => (hZ ω u v).1)
    (fun ω _ u _ v => (hZ ω u v).2)
    (fun ω hω u hu v hv => by by_contra hz; exact hv (hsupp ω hω u hu v hz).1)
    (fun ω hω u hu v hv => by by_contra hz; exact (hsupp ω hω u hu v hz).2 hv)
    Good J (fun ω hω u hu hg' => ⟨hg'.2.1,hg'.2.2,fun v => by
      have hh := hpeak ω hω u hu hg'.1 v
      unfold Z
      by_cases hback : back = true <;> simpa only [hback,Bool.false_eq_true,ite_true,ite_false,Matrix.transpose_apply,mid,k,n,P] using hh⟩)
    Y (fun ω _ => hY ω) hx hprob).2 hs
  have he1 (ω : SwCfg d L N hd) :
      ipT ((if back then (U ω)ᵀ else U ω) *ᵥ etaT F) (g ω) =
        ipT (X ω *ᵥ etaT F) (Y ω) := by
    have hub : U ω = Bseg ω * Aseg ω := by
      unfold U
      rw [← hkn,γ.cutMat_add,hmid]
    unfold X Y
    split
    · rw [hub,Matrix.transpose_mul,← Matrix.mulVec_mulVec,ipT_mulVec,Matrix.transpose_transpose]
    · rw [hub,← Matrix.mulVec_mulVec,ipT_mulVec]
  have he2 (ω : SwCfg d L N hd) : γ.cutEnergy β q P s l t R i back g ω =
      if J ω then dirAll (γ.occAt mid ∪ B ω) (Y ω) else 0 := by
    unfold cutEnergy Y
    by_cases hback : back = true <;> simp only [hback,ite_true,ite_false,J] <;> rfl
  simp_rw [he1]
  unfold E
  rw [funext he2]
  refine hb.trans (sum_mono_pair (sum_mono_pair le_rfl (Real.sqrt_le_sqrt ?_)) ?_)
  · unfold cutCost
    exact le_of_eq (congrArg (fun t : ℝ => t * γ.remExp β q (fun ω =>
        if J ω then dirAll (γ.occAt mid ∪ B ω) (Y ω) else 0)) (mul_right_comm _ _ _))
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY2)
      (mul_nonneg (mul_nonneg rf.hC_dual.le (Nat.cast_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg L) _))
end
end TothOCW.GoodTraj
