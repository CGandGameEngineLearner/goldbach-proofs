import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Profiles
-- SPDX-License-Identifier: Apache-2.0

/-! ### BendTerm -/

/-! An estimate of the Fourier transform at each pair of levels. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Folding


def sheetCost (η T U V : ℝ) :=
  (720*MovingPlane.Weight.constant*T^6*curveCost p.W (p.box.X^η))^2 *
    (p.k*(2*p.R)) * ((8*traceSize p.C p.R p.S p.k)/((U/p.expand η)*V)) *
    (p.expand η*dualSize p.C p.D p.S p.k) * jointFare (levelSize p.R p.S p.k) U V

lemma sheetCost_nn (hη : 0 < η) (hu : 0 < U) (hv : 0 < V) (T : ℝ) :
    0 ≤ p.sheetCost η T U V := by
  have h₁ := p.rp
  have h₂ := p.trace_pos
  have h₃ := p.dual_pos
  have h₄ := p.level_pos
  have h₅ := zero_lt_one.trans_le (p.expand_one hη)
  unfold sheetCost jointFare
  positivity

set_option maxHeartbeats 400000 in
lemma sheet_bound (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η) (hη' : η ≤ 1)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys)
    (h : FoldCaps p.C p.D p.N p.R p.S p.a p.k d U V) (ht : WattEnergy.Allowance p.room T) :
    ‖p.transform η σ b d r s z‖^2 ≤
      (p.sheetCost η T U V*gfac (p.mult d) (p.modulus r s))*p.norm2 d b := by
  let f := p.sheet hr hs hη hσ hd b hz
  have hf := p.fits_sheet hr hs hη hη' hσ hd b hz h
  have he : f.Z^2=p.height r s := p.level_height hr hs
  have hco : f.C=curveCost p.W (p.box.X^η) := rfl
  have hm : f.M = p.expand η*dualSize p.C p.D p.S p.k := p.expanded η
  have h₁ := p.rp
  have h₂ := p.trace_pos
  have h₃ := p.dual_pos
  have h₄ := p.level_pos
  have h₅ := zero_lt_one.trans_le (p.expand_one hη)
  have h₆ := h.up
  have h₇ := h.vp
  have h₈ := f.energy_nn
  have h₉ := f.fee_nn (U/p.expand η) hf.vp
  have h₁₀ : 0 ≤ p.height r s := h₂.le.trans (p.height_range hr hs).1
  have hfr : (f.L.r:ℝ) ≤ p.k*(2*p.R) := by
    change ((p.k*r:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (band_range p.rp hr).2 (by positivity)
  have hc : f.fee (U/p.expand η) V ≤ gfac (p.mult d) (p.modulus r s) *
      jointFare (levelSize p.R p.S p.k) U V := p.sheet_fee hr hs hη hσ hd b hz h.up h.vp
  have hf' := f.folded hf ht
  rw [p.sheet_eq hr hs hη hσ hd b hz]
  refine hf'.trans ?_
  rw [he,hm,hco]
  calc
    _ ≤ (720*MovingPlane.Weight.constant*T^6*curveCost p.W (p.box.X^η))^2 *
         (p.k*(2*p.R)) * ((8*traceSize p.C p.R p.S p.k)/((U/p.expand η)*V)) *
         (p.expand η*dualSize p.C p.D p.S p.k*f.energy) *
         (gfac (p.mult d) (p.modulus r s) * jointFare (levelSize p.R p.S p.k) U V) := by
         have hi := (p.height_range hr hs).2
         gcongr
    _ = _ := by rw [sheetCost, show p.norm2 d b = f.energy by rfl]; ring


end MovingKloosterman.Trial
end

/-! ### BendMass -/

/-! The product estimate summed over the levels and extended to all frequencies. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Folding


def bendScalar (W : ℕ → ℝ) :=
  9216 * (720 * MovingPlane.Weight.constant * curveCost W 1)^2

set_option maxHeartbeats 800000 in
lemma sheet_eq_cost (η T U V : ℝ) :
    4*(p.D/p.k)^2 * (p.sheetCost η T U V * (4*T^2*p.k*(p.R*p.S))) =
      bendScalar p.W*(T^14*(p.box.X^η)^6)*foldCost p.C p.D p.R p.S p.k U V := by
  have hk := p.kpos
  have hh : 0 < p.expand η := mul_pos (by norm_num) (Real.rpow_pos_of_pos p.box.xp _)
  have he : (8*traceSize p.C p.R p.S p.k)/((U/p.expand η)*V) =
      (8*(traceSize p.C p.R p.S p.k/(U*V)))*p.expand η := by
    rw [div_mul_eq_mul_div,div_div_eq_mul_div]; ring
  rw [sheetCost,he,bendScalar,foldCost,curveCost,curveCost]
  generalize smoothCost p.W = L
  generalize Sep.growth 1024 = G
  generalize MovingPlane.Weight.constant = K
  unfold expand
  rw [div_pow,←mul_div_assoc, div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero 2 hk.ne')).mpr
  ring

theorem joint_bound (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : FoldCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (ht : WattEnergy.Allowance p.room T) :
    p.totalMass d (p.side η σ) ≤
      bendScalar p.W*(T^14*(p.box.X^η)^6)*foldCost p.C p.D p.R p.S p.k U V := by
  have hl : WattEnergy.Allowance p.large T :=
    ⟨ht.one, fun k hk hu => ht.divisors _ hk (hu.trans p.room_large),
      fun k hk hu => ht.logarithms _ hk (hu.trans p.room_large)⟩
  exact (p.total_bound hd hl (p.sheetCost_nn hη h.up h.vp T)
    (fun _ hr _ hs b _ hz => p.sheet_bound hr hs hη hη' hσ hd b hz h ht)).trans_eq
      (p.sheet_eq_cost η T U V)

def foldConstant (W : ℕ → ℝ) (η : ℝ) :=
  4*(128*(W 0)^2 + 2*(bendScalar W*64) + 4*(tailCost W η)^2) + 1

lemma bend_nonneg (W : ℕ → ℝ) : 0 ≤ bendScalar W := by unfold bendScalar; positivity
lemma fold_pos (W : ℕ → ℝ) (η : ℝ) : 0 < foldConstant W η := by
  have := bend_nonneg W
  unfold foldConstant
  positivity

theorem fold_fit (hη : 0 < η) (hη' : η ≤ 1) (hd : d ∈ partA p.N p.a.natAbs)
    (h : FoldFits p.C p.D p.N p.R p.S p.a p.k d) (ht : WattEnergy.Allowance p.room T) :
    p.totalMass d p.original ≤ foldConstant p.W η * (T^16*(p.box.X^η)^6) * p.budget d := by
  have hh := p.large_enough.trans p.room_large
  have hs : Allowance (4*p.box.X) T :=
    ⟨ht.one,fun _ h₁ h₂ => ht.divisors _ h₁ (h₂.trans hh),
      fun _ h₁ h₂ => ht.logarithms _ h₁ (h₂.trans hh)⟩
  obtain ⟨U,V,hc,h⟩ := h
  let L := T^16*(p.box.X^η)^6
  have h₁ := one_le_pow₀ (Real.one_le_rpow p.box.hX hη.le) (n:=6)
  have h₂ : 1 ≤ L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht.one) h₁
  have h₃ : T^5 ≤ L := (pow_le_pow_right₀ ht.one (by decide : (5:ℕ) ≤ 16)).trans
    (le_mul_of_one_le_right (by positivity) h₁)
  have hp := one_pos.trans_le h₂
  have ht' := ht.pos
  have hq := p.box.xp
  have hpn := bend_nonneg p.W
  have hz : ∀ σ : ℤ, |σ| = 1 → p.totalMass d (p.side η σ) ≤ bendScalar p.W*64*L*p.budget d := by
    intro σ hσ
    refine (p.joint_bound hη hη' hσ hd hc ht).trans ?_
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have hl : T^14*(p.box.X^η)^6 ≤ L :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht.one (by decide)) (by positivity)
    rw [←mul_assoc _ _ (prize ..)]
    refine mul_le_mul_of_nonneg_right ?_ (prize_nn p.e d)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  refine (p.settle hη hs hd hz).trans (mul_le_mul_of_nonneg_right ?_ (prize_nn p.e d))
  unfold foldConstant
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (p.W 0)),hp,
    le_mul_of_one_le_right (sq_nonneg (tailCost p.W η)) h₂]


end MovingKloosterman.Trial
end

/-! ### BendBlocks -/

/-! The folded product bound as a third scale criterion for the moving residue sum. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma bend_power {X ε η T K : ℝ} (hx : 1 ≤ X) (hη : η ≤ ε/6)
    (ht : T^4 = K*(6*X^3)^(ε/12)) :
    T^16*(X^η)^6 ≤ ((K*6^(ε/12))^2*X^ε)^2 := by
  have hxp := zero_lt_one.trans_le hx
  have hh : T^16 = (K*6^(ε/12))^4*X^ε := by
    rw [show T^16=(T^4)^4 by ring,ht,Real.mul_rpow (by norm_num) (by positivity),
      ←mul_assoc,mul_pow,←Real.rpow_natCast_mul hxp.le,←Real.rpow_mul_natCast hxp.le,
      show (((3:ℕ):ℝ)*(ε/12))*((4:ℕ):ℝ)=ε by push_cast; ring]
  have h1 : (X^η)^6 ≤ X^ε := by
    rw [←Real.rpow_mul_natCast hxp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ T^16)).trans_eq
    (by rw [hh]; ring)

theorem fold_blocks : Blocks FoldFits := by
  intro ε he W hw
  let η := min 1 (ε/6)
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/12 by positivity)
  have hc := Trial.fold_pos W η
  refine ⟨Real.sqrt (Trial.foldConstant W η)*(K*6^(ε/12))^2,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg.separate⟩
  obtain ⟨T,ht,ht'⟩ := hb (6*p.box.X^3) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ p.box.hX))
  refine (p.fold_fit hη (min_le_left ..) hd hp ht).trans ?_
  have hu := bend_power p.box.hX (min_le_right (1:ℝ) (ε/6)) ht'
  refine mul_le_mul_of_nonneg_right ?_ (prize_nn e d)
  rw [mul_assoc (Real.sqrt _),mul_pow (Real.sqrt _),Real.sq_sqrt hc.le]
  rw [p.box_X] at hu ⊢
  exact mul_le_mul_of_nonneg_left hu hc.le

def ResidualFold (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ResidualMove C D N R S a k d ∧ ¬FoldFits C D N R S a k d

theorem fold_residual : First ↔ Blocks ResidualFold := by
  rw [move_residual]
  constructor
  · exact fun h => h.restrict (fun _ _ hh => hh.1)
  intro h
  apply (fold_blocks.join h).restrict
  intro C D N R S a k d _ _ hu
  exact (Classical.em _).imp_right (fun hh => ⟨hu,hh⟩)


end MovingKloosterman
end

/-! ### BendRegion -/

/-! The first ABL inequality for short products, with arbitrary progression restrictions. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


lemma folded_area (e : Params C D N R S a k) (_hd : d ∈ partA N a.natAbs)
    (hh : C*(N/d) ≤ 4*R*D)
    (ha : ((a*d:ℤ).natAbs:ℝ) ≤ 4*C^2*S) :
    FoldCaps C D N R S a k d (traceSize C R S k / levelSize R S k) (levelSize R S k) := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,_,ht,hqx,_,hZ⟩ := geom_sizes e
  have hq' := one_pos.trans_le hq
  have hk' := one_pos.trans_le hk
  have h₁ := div_pos ht hq'
  refine ⟨h₁,hq',(div_le_self ht.le hq).trans hZ,
    hqx.trans (le_self_pow₀ e.scale_lower.1 (by decide)),?_,?_,?_⟩
  · rw [div_mul_cancel₀ _ hq'.ne']
    linarith
  · refine (mul_le_mul_of_nonneg_right ha hq'.le).trans_eq ?_
    unfold levelSize traceSize
    ring
  have hH : dualSize C D S k*(N/d) ≤ 4 * levelSize R S k := by
    unfold dualSize levelSize
    rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ k*S)]
  exact (mul_le_mul_of_nonneg_right hH h₁.le).trans_eq (by rw [mul_assoc,mul_div_cancel₀ _ hq'.ne'])

lemma fold_pay (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    foldCost C D R S k (traceSize C R S k / levelSize R S k) (levelSize R S k) ≤
      2*prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,hH,hZ,_⟩ := geom_sizes e
  have hq' := one_pos.trans_le hq
  have hk' := one_pos.trans_le hk
  let L := levelSize R S k
  let Z := traceSize C R S k
  let J := D^2*R*(R*S)*dualSize C D S k
  have hj : 0 ≤ J := by unfold J; positivity
  have hm : J ≤ mainTerm C D N R S k d := by
    have hh : 1 ≤ wideArea N R S k d/L := (one_le_div hq').mpr (le_max_left ..)
    exact (le_mul_of_one_le_right hj hh).trans (main_pay e d)
  have hsqr : Real.sqrt (Z/L)/L = Real.sqrt (Z*L)/L^2 := by
    have hr' : 0 < L := hq'
    rw [sq,←div_div,show Z/L=Z*L/L^2 by field_simp, Real.sqrt_div (by unfold Z L; positivity),
      Real.sqrt_sq hr'.le]
  have hz : Real.sqrt (Z*L) ≤ k*S*C*Real.sqrt (R*(R*S+N)) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_left ..) hZ.le)).trans (trace_root e hd)
  have he : J*(Real.sqrt (Z/L)/L) ≤ errorTerm C D N R S k := by
    rw [hsqr]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz (sq_nonneg L)) hj).trans ?_
    unfold J dualSize L levelSize
    calc
      _ = 1 * (C^2*D*S*Real.sqrt (R*(R*S+N))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n:=4)) (by positivity)
  unfold foldCost jointFare
  rw [div_mul_cancel₀ _ hq'.ne',div_self hZ.ne',mul_one,div_self hq'.ne']
  change J*((1+Real.sqrt (Z/L)/L)*(1+1)) ≤ _
  linarith only [hm,he,terms_le e hd]

theorem short_product : Claim (fun C D N R S a _ =>
    C*N ≤ 4*R*D ∧ (a.natAbs:ℝ)*N ≤ 4*C^2*S) := by
  apply claim_of_blocks
  apply fold_blocks.restrict
  intro C D N R S a k d e hd hp
  have h1 := (mul_le_mul_of_nonneg_left (part_range e.basic.2.2.1 hd).2 e.basic.1.le).trans hp.1
  have h2 : ((a*d:ℤ).natAbs:ℝ) ≤ 4*C^2*S := by
    rw [Int.natAbs_mul, Int.natAbs_natCast,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd).1).2).trans
      (Nat.floor_le e.basic.2.2.1.le)) (by positivity)).trans hp.2
  exact ⟨_,_,folded_area e hd h1 h2,(fold_pay e hd).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (prize_nn e d))⟩


end MovingKloosterman
end

/-! ### FlipApply -/

/-! The three scale criteria with separate derivative assumptions. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}


def PairBound (P : BlockRegion) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ W : ℕ → ℝ, (∀ j, 0 < W j) →
  ∃ K : ℝ, 0 < K ∧ ∀ {C D N R S : ℝ} {a : ℤ} {k u v d : ℕ} {g : Weight},
    Params C D N R S a k → (u*v).Coprime k → d ∈ partA N a.natAbs →
    P C D N R S a k d → OnBox C D N R S g → Separate C D W g →
    mass N R S a.natAbs d (kernel C D a k u v g) ≤
      (K * (scale C D N R S a k)^ε)^2 * prize C D N R S a k d

theorem plane_pair : PairBound PlaneFits := by
  intro ε he W hw
  let η := ε/7
  have he' : 0 < η := div_pos he (by norm_num)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/4 by positivity)
  have hc := Trial.total_pos W η
  refine ⟨Real.sqrt (Trial.totalConstant W η)*K,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg⟩
  obtain ⟨T,ht,ht'⟩ := hb (p.box.X^2) (one_le_pow₀ p.box.hX)
  refine (p.plane_fit he' hd hp ht).trans_eq ?_
  rw [show T^8*(p.box.X^η)^7=(K*p.box.X^ε)^2 from powers_charge p.box.xp ht',p.box_X]
  rw [mul_assoc (Real.sqrt _),mul_pow (Real.sqrt _),Real.sq_sqrt hc.le]
  rfl

theorem trial_pair {P : BlockRegion}
    (h : ∀ (p : Trial) {d : ℕ} {η T : ℝ}, 0 < η → d ∈ partA p.N p.a.natAbs →
      P p.C p.D p.N p.R p.S p.a p.k d → WattEnergy.Allowance p.large T →
      p.totalMass d p.original ≤
        Trial.totalConstant p.W η * ((T^2)^8*(p.box.X^η)^7) * p.budget d) :
    PairBound P := by
  intro ε he W hw
  let η := ε/7
  have he' : 0 < η := div_pos he (by norm_num)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/8 by positivity)
  have hc := Trial.total_pos W η
  refine ⟨Real.sqrt (Trial.totalConstant W η)*K^2,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg⟩
  obtain ⟨T,ht,ht'⟩ := hb (p.box.X^2) (one_le_pow₀ p.box.hX)
  have ht'' : (T^2)^4 = K^2*(p.box.X^2)^(ε/4) := by
    rw [show (T^2)^4=(T^4)^2 by ring,ht',mul_pow,
      ←Real.rpow_mul_natCast (sq_nonneg p.box.X),show ε/8*↑(2:ℕ)=ε/4 by push_cast; ring]
  refine (h p he' hd hp ht).trans_eq ?_
  rw [show (T^2)^8*(p.box.X^η)^7=(K^2*p.box.X^ε)^2 from powers_charge p.box.xp ht'',p.box_X]
  rw [mul_assoc (Real.sqrt _),mul_pow (Real.sqrt _),Real.sq_sqrt hc.le]
  rfl

theorem move_pair : PairBound MoveFits :=
  trial_pair fun p _ _ _ hη hd h ht => p.move_fit hη hd h ht

theorem fold_pair : PairBound FoldFits := by
  intro ε he W hw
  let η := min 1 (ε/6)
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/12 by positivity)
  have hc := Trial.fold_pos W η
  refine ⟨Real.sqrt (Trial.foldConstant W η)*(K*6^(ε/12))^2,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg⟩
  obtain ⟨T,ht,ht'⟩ := hb (6*p.box.X^3) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ p.box.hX))
  refine (p.fold_fit hη (min_le_left ..) hd hp ht).trans ?_
  have hu := bend_power p.box.hX (min_le_right (1:ℝ) (ε/6)) ht'
  refine mul_le_mul_of_nonneg_right ?_ (prize_nn e d)
  rw [mul_assoc (Real.sqrt _),mul_pow (Real.sqrt _),Real.sq_sqrt hc.le]
  rw [p.box_X] at hu ⊢
  exact mul_le_mul_of_nonneg_left hu hc.le

lemma PairBound.join {U₀ V : BlockRegion} (h : PairBound U₀) (h' : PairBound V) :
    PairBound (fun C D N R S a k d => U₀ C D N R S a k d ∨ V C D N R S a k d) := by
  intro ε he W hw
  obtain ⟨K,hK,hh⟩ := h ε he W hw
  obtain ⟨L,hL,hh'⟩ := h' ε he W hw
  refine ⟨max K L,hK.trans_le (le_max_left ..),?_⟩
  intro C D N R S a k u v d g e hcop hd hs hbox hg
  have hz := zero_lt_one.trans_le e.scale_lower.1
  rcases hs with hp | hp
  · exact (hh e hcop hd hp hbox hg).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) 2) (prize_nn e d))
  · exact (hh' e hcop hd hp hbox hg).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) 2) (prize_nn e d))


end MovingKloosterman
end

/-! ### FlipArch -/

/-! Separate derivative bounds after the extra phase from reciprocity. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

open scoped ContDiff Topology
open BettinChandee
variable {W : ℕ → ℝ} {g : Weight} {u v r s c l m n : ℕ} {w x : ℝ}

def reciprocalWave (u x : ℝ) := eC (u/x)

lemma deriv_smooth (j : ℕ) (p : ℝ × ℝ) (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => iteratedDeriv j (reciprocalWave w.1) w.2) p := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero,reciprocalWave,eC]
    have := hp.ne'
    have hh : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => ((z.1 / z.2:ℝ):ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => z.1/z.2) p by fun_prop)
    exact (contDiffAt_const.mul hh).cexp
  | succ j ih =>
    let F (w : ℝ × ℝ) := iteratedDeriv j (reciprocalWave w.1)
    have hh : ContDiffAt ℝ ∞ (Function.uncurry F) (p,p.2) :=
      ContDiffAt.comp (g:=fun z : ℝ × ℝ => iteratedDeriv j (reciprocalWave z.1) z.2) (p,p.2) ih (show ContDiffAt ℝ ∞
        (fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) (p,p.2) by fun_prop)
    have he := ContDiffAt.fderiv (f:=F) (g:=Prod.snd) hh
      (show ContDiffAt ℝ ∞ (@Prod.snd ℝ ℝ) p from contDiffAt_snd) (by simp)
    simp only [iteratedDeriv_succ]
    exact he.clm_apply (contDiffAt_const (c:=(1:ℝ)))

lemma wave_bounded (j : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, |u| ≤ 4 →
    ∀ x ∈ Set.Icc (1:ℝ) 2, ‖iteratedDeriv j (reciprocalWave u) x‖ ≤ B := by
  let S := Set.Icc (-4:ℝ) 4 ×ˢ Set.Icc (1:ℝ) 2
  have h : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv j (reciprocalWave p.1) p.2) S :=
    fun p hp => (deriv_smooth j p (one_pos.trans_le hp.2.1)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
  exact ⟨max 1 B,one_pos.trans_le (le_max_left ..),fun u hu x hx =>
    (hB (u,x) ⟨abs_le.mp hu,hx⟩).trans (le_max_right ..)⟩

def waveBound (j : ℕ) := (wave_bounded j).choose

def wavePrice (W : ℕ → ℝ) (j : ℕ) :=
  1 + ∑ i ∈ range (j+1), (j.choose i:ℝ) * W i * waveBound (j-i)

lemma wave_pos (j : ℕ) : 0 < waveBound j := (wave_bounded j).choose_spec.1

lemma wave_price_pos (hw : ∀ j, 0 < W j) (j : ℕ) : 0 < wavePrice W j := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw i).le) (wave_pos _).le)

lemma wave_smooth (u : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) :
    ContDiffAt ℝ ∞ (reciprocalWave u) x := by
  have := (one_pos.trans_le hx.1).ne'
  unfold reciprocalWave eC
  have hh : ContDiffAt ℝ ∞ (fun t => ((u/t:ℝ):ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (show ContDiffAt ℝ ∞ (fun t => u/t) x by fun_prop)
  exact (contDiffAt_const.mul hh).cexp

theorem RegularLine.wave {f : ℝ → ℂ} (hf : RegularLine W f) (hw : ∀ j, 0 < W j)
    (hs : ∀ x, x ∉ Set.Icc (1:ℝ) 2 → f x = 0) (hu : |w| ≤ 4) :
    RegularLine (wavePrice W) (fun x => f x * reciprocalWave w x) := by
  have hc : ContDiff ℝ ∞ f := contDiff_of_differentiable_iteratedDeriv fun j _ => hf.1 j
  have hcut (x : ℝ) (hx : x ∉ Set.Icc (1:ℝ) 2) : (f * reciprocalWave w) x = 0 := by
    rw [Pi.mul_apply,hs x hx,zero_mul]
  have h : ContDiff ℝ ∞ (f * reciprocalWave w) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Set.Icc (1:ℝ) 2
    · exact hc.contDiffAt.mul (wave_smooth _ hx)
    refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hx) hcut
  refine ⟨fun j => h.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _ ),fun j x => ?_⟩
  change ‖iteratedDeriv j (f * reciprocalWave w) x‖ ≤ _
  by_cases hx : x ∈ Set.Icc (1:ℝ) 2
  · rw [iteratedDeriv_mul (hc.contDiffAt.of_le (by simp)) ((wave_smooth _ hx).of_le (by simp))]
    refine (norm_sum_le ..).trans ((sum_le_sum fun i hi => ?_).trans
      (le_add_of_nonneg_left zero_le_one : _ ≤ wavePrice W j))
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 _ _) (Nat.cast_nonneg _))
      ((wave_bounded _).choose_spec.2 w hu x hx) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hw i).le)
  rw [WattSum.deriv_outside isClosed_Icc hcut j x hx,norm_zero]
  exact (wave_price_pos hw j).le


end MovingKloosterman
end

/-! ### FlipTest -/

/-! Transposition of the support and the bounded auxiliary parameter. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

open scoped ContDiff Topology
open BettinChandee
variable {W : ℕ → ℝ} {g : Weight} {u v r s c l m n : ℕ} {w x : ℝ}

def chosenBox (X R S n r s : ℝ) :=
  1 ≤ n ∧ n ≤ X ∧ R < r ∧ r ≤ 2*R ∧ S < s ∧ s ≤ 2*S

def transposed (N R S : ℝ) (a : ℤ) (d : ℕ) (g : Weight) : Weight :=
  fun y x n s r => if chosenBox (N/d) R S n r s then
    g x y (n*d) r s * eC ((a:ℝ)*(n*d)/(r*s*x*y)) else 0

lemma transpose_supp (e : Params C D N R S a k) (hb : OnBox C D N R S g) (d : ℕ) :
    OnBox D C (N/d) S R (transposed N R S a d g) := by
  obtain ⟨_,_,hn,hr,hs,_⟩ := e.basic
  intro y x n s r he
  rw [transposed]
  split_ifs with hh
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hh
    rw [hb x y (n*d) r s,zero_mul]
    rcases he with h|h|h|h|h|h|h|h|h|h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inl h
    · exact .inr (.inl h)
    all_goals exfalso; linarith
  rfl

lemma RegularLine.zero (hw : ∀ i, 0 < W i) : RegularLine W (fun _ => 0) := by
  change RegularLine W (0 : ℝ → ℂ)
  refine ⟨fun j => ?_,fun j x => ?_⟩
  · have hz : iteratedDeriv j (0:ℝ → ℂ) = fun _ => 0 := by ext y; simp only [iteratedDeriv_const_zero]
    rw [hz]; exact differentiable_const _
  rw [iteratedDeriv_const_zero,norm_zero]; exact (hw j).le

lemma line_small (hc : 0 < C) (hx : x ∉ Set.Icc (1:ℝ) 2) :
    C*x ≤ C ∨ 2*C < C*x := by
  by_cases h : 1 ≤ x
  · have hx' := lt_of_not_ge fun he => hx ⟨h,he⟩
    exact .inr ((mul_comm ..).trans_lt (mul_lt_mul_of_pos_left hx' hc))
  exact .inl (mul_le_of_le_one_right hc.le (le_of_not_ge h))

lemma angle_short {z r s n : ℝ} (e : Params C D N R S a k)
    (ht : a.natAbs*N ≤ 4*C*D*R*S)
    (h : chosenBox (N/d) R S n r s) (hz : C*D ≤ z) :
    |(a:ℝ)*(n*d)/(r*s*z)| ≤ 4 := by
  obtain ⟨hc,hD,hN,hr,hs,_⟩ := e.basic
  obtain ⟨hn,hx,hr',_,hs',_⟩ := h
  have hZ := (mul_pos hc hD).trans_le hz
  have h₀ := one_pos.trans_le hn
  have h₁ := hr.trans hr'
  have h₂ := hs.trans hs'
  have hy : n*d ≤ N := by
    have hd : 0 < (d:ℝ) := by
      apply lt_of_le_of_ne (Nat.cast_nonneg _)
      intro h; rw [←h,div_zero] at hx; exact h₀.not_ge hx
    exact (le_div_iff₀ hd).mp hx
  rw [abs_div,abs_mul,abs_of_nonneg (show 0 ≤ n*d by positivity),
    ←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,abs_of_pos (by positivity : 0 < r*s*z),
    div_le_iff₀ (by positivity : 0 < r*s*z)]
  refine (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans (ht.trans ?_)
  rw [show 4*C*D*R*S = 4*(R*S*(C*D)) by ring]
  gcongr


end MovingKloosterman
end

/-! ### FlipLines -/

/-! Pure derivatives suffice in both orders of summation. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

open scoped ContDiff Topology
open BettinChandee
variable {W : ℕ → ℝ} {g : Weight} {u v r s c l m n : ℕ} {w x : ℝ}

lemma transpose_test (e : Params C D N R S a k) (hw : ∀ j, 0 < W j)
    (hb : OnBox C D N R S g) (hg : Separate C D W g) (d : ℕ)
    (ht : a.natAbs*N ≤ 4*C*D*R*S) :
    Separate D C (wavePrice W) (transposed N R S a d g) := by
  obtain ⟨hc,hD,_⟩ := e.basic
  have hz := RegularLine.zero (wave_price_pos hw)
  constructor
  · intro _ x n s r
    by_cases hp : chosenBox (N/d) R S n r s
    · by_cases hx : C < x
      · have hs (y : ℝ) (hy : y ∉ Set.Icc (1:ℝ) 2) : g x (D*y) (n*d) r s = 0 :=
          hb _ _ _ _ _ (.inr (.inr ((line_small hD hy).imp_right fun h => .inl h)))
        have ht' := angle_short e ht hp (mul_le_mul_of_nonneg_right hx.le hD.le)
        refine Eq.mpr (congrArg (RegularLine (wavePrice W)) ?_)
          ((hg.d_norm hD x (n*d) r s).wave hw hs ht')
        funext y
        rw [transposed,ite_eq_left hp,reciprocalWave,div_div]
        congr 3
        ring
      simp only [transposed,ite_eq_left hp,hb x _ _ _ _ (.inl (le_of_not_gt hx)),zero_mul]
      exact hz
    simp only [transposed,ite_eq_right hp]
    exact hz
  intro _ y n s r
  by_cases hp : chosenBox (N/d) R S n r s
  · by_cases hy : D < y
    · have hs (x : ℝ) (hx : x ∉ Set.Icc (1:ℝ) 2) : g (C*x) y (n*d) r s = 0 :=
        hb _ _ _ _ _ ((line_small hc hx).imp_right fun h => .inl h)
      have ht' := angle_short e ht hp (mul_le_mul_of_nonneg_left hy.le hc.le)
      refine Eq.mpr (congrArg (RegularLine (wavePrice W)) ?_)
        ((hg.c_norm hc y (n*d) r s).wave hw hs ht')
      funext x
      rw [transposed,ite_eq_left hp,reciprocalWave,div_div]
      congr 3
      ring
    simp only [transposed,ite_eq_left hp,hb _ y _ _ _ (.inr (.inr (.inl (le_of_not_gt hy)))),zero_mul]
    exact hz
  simp only [transposed,ite_eq_right hp]
  exact hz


end MovingKloosterman
end

/-! ### FlipSum -/

/-! Reciprocity with an unchanged size parameter and an enlarged coefficient block. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

open scoped ContDiff Topology
open BettinChandee
variable {W : ℕ → ℝ} {g : Weight} {u v r s c l m n : ℕ} {w x : ℝ}

lemma flip_params (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    Params D C (N/d) S R (-(a*d)) k :=
  ⟨e.hd,e.hc,(part_range e.basic.2.2.1 hd).1,e.hs,e.hr,
    neg_ne_zero.mpr (e.numerator (mem_filter.mp hd).1).1,e.hk⟩

lemma flip_part (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    1 ∈ partA (N/d) (-(a*d):ℤ).natAbs := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,?_⟩
  · simpa using (flip_params e hd).hn
  exact fun p hp h => (hp.not_dvd_one h).elim

lemma flip_scale (C D R S : ℝ) (k : ℕ) (hd : d ∈ partA N a.natAbs) :
    scale D C (N/d) S R (-(a*d)) k = scale C D N R S a k := by
  have hl : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [scale,scale,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  field_simp

lemma flip_filter (hd : d ∈ partA N a.natAbs) :
    partB N a.natAbs d ⊆ partB (N/d) (-(a*d):ℤ).natAbs 1 := by
  intro n hn
  obtain ⟨h,h'⟩ := mem_filter.mp hn
  rw [partB,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_one,div_one]
  exact mem_filter.mpr ⟨h,h'.mul_right
    ((show supported a.natAbs d from (mem_filter.mp hd).2).coprime h').symm⟩

lemma flip_phase (a : ℤ) (m d : ℕ) (hr : 0 < r*l) (hs : 0 < s*c)
    (hh : (r*l).Coprime (s*c)) :
    osc (a*(↑(m*d:ℕ):ℤ)) (s*c) r l =
      eC ((a:ℝ)*(m*d)/(r*s*c*l))*osc (-(a*d)*m) (r*l) s c := by
  rw [osc,osc,eC_reciprocity_two _ hr hs hh,mul_comm]
  push_cast
  ring_nf

lemma flip_kernel (e : Params C D N R S a k)
    (hcop : (u*v).Coprime k) (hh : k.Coprime r) (hm : m ∈ partB N a.natAbs d)
    (hr : r ∈ band R) (hs : s ∈ band S) (g : Weight) :
    ‖kernel C D a k u v g (m*d) r s‖ ≤
      ‖kernel D C (-(a*d)) k v u (transposed N R S a d g) m s r‖ := by
  by_cases hk : k.Coprime s
  · have ha : chosenBox (N/d) R S m r s := by
      obtain ⟨_,_,hn,hR,hS,_⟩ := e.basic
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hm).1
      obtain ⟨h₃,h₄⟩ := band_range hR hr
      exact ⟨by exact_mod_cast h₁,(Nat.cast_le.mpr h₂).trans
        (Nat.floor_le (div_nonneg hn.le (Nat.cast_nonneg _))),h₃,h₄,band_range hS hs⟩
    refine le_of_eq (congrArg norm ?_)
    unfold kernel lineSum
    rw [sum_comm]
    refine sum_congr rfl fun l hl => sum_congr rfl fun c hc => ?_
    obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp hcop
    have hf : (k*r*l).Coprime (s*c) ↔ (r*l).Coprime (s*c) := by
      rw [mul_assoc,Nat.coprime_mul_iff_left,and_iff_right
        (Nat.coprime_mul_iff_right.mpr ⟨hk,(coprime_residue hu hc).symm⟩)]
    have hb : (k*s*c).Coprime (r*l) ↔ (r*l).Coprime (s*c) := by
      rw [mul_assoc,Nat.coprime_mul_iff_left,and_iff_right
        (Nat.coprime_mul_iff_right.mpr ⟨hh,(coprime_residue hv hl).symm⟩),Nat.coprime_comm]
    rw [if_congr hf rfl rfl,if_congr hb rfl rfl]
    split_ifs with he
    · have hr' := Nat.mul_pos (mem_Icc.mp (band_sub R hr)).1 (mem_Icc.mp (mem_filter.mp hl).1).1
      have hs' := Nat.mul_pos (mem_Icc.mp (band_sub S hs)).1 (mem_Icc.mp (mem_filter.mp hc).1).1
      rw [flip_phase a m d hr' hs' he]
      simp only [transposed,ha,ite_true,Nat.cast_mul,mul_assoc]
    rfl
  have he (c l : ℕ) : ¬(k*r*l).Coprime (s*c) :=
    fun h => hk (Nat.coprime_mul_iff_right.mp
      (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp h).1).1).1
  simp only [kernel,lineSum,he,ite_false,sum_const_zero,norm_zero,norm_nonneg]

theorem flip_mass (e : Params C D N R S a k)
    (hcop : (u*v).Coprime k) (hk : ∀ r ∈ band R, k.Coprime r)
    (hd : d ∈ partA N a.natAbs) (g : Weight) :
    mass N R S a.natAbs d (kernel C D a k u v g) ≤
    mass (N/d) S R (-(a*d):ℤ).natAbs 1
      (kernel D C (-(a*d)) k v u (transposed N R S a d g)) := by
  unfold mass
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (flip_filter hd)
    (fun _ _ _ => slice_nn ..))
  refine sum_le_sum fun m hm => ?_
  rw [Nat.mul_one,slice,slice,sum_comm]
  exact sum_le_sum fun s hs => sum_le_sum fun r hr =>
    pow_le_pow_left₀ (norm_nonneg _) (flip_kernel e hcop (hk _ hr) hm hr hs g) 2


end MovingKloosterman
end

/-! ### FlipPrice -/

/-! Price comparison in the favourable direction. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

open scoped ContDiff Topology
open BettinChandee
variable {W : ℕ → ℝ} {g : Weight} {u v r s c l m n : ℕ} {w x : ℝ}

lemma factor_lower (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    1 ≤ (k:ℝ)*(a.natAbs:ℝ)^theta*(d:ℝ)^theta := by
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := e.basic
  have h₃ : 1 ≤ (d:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have ht : 0 ≤ theta := by norm_num [theta]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h₂ (Real.one_le_rpow h₁ ht)) (Real.one_le_rpow h₃ ht)

lemma flip_error (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hsq : D^2*R ≤ C^2*S) :
    D^2*C*R*Real.sqrt (S*(S*R+N/d)) ≤ C^2*D*S*Real.sqrt (R*(R*S+N)) := by
  obtain ⟨hc,hD,hn,hr,hs,_⟩ := e.basic
  have hz := mul_le_mul hsq
    (show S*R+N/d ≤ R*S+N by rw [mul_comm S];exact add_le_add le_rfl (part_range hn hd).2)
    (by positivity) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (_ * R),mul_pow (_ * S),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linear_combination (C^2*D^2*R*S) * hz

lemma flip_main (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hsq : D^2*R ≤ C^2*S) :
    D*R*(S*R+N/d)*(D+S*C) + (a*d:ℤ).natAbs*R*(N/d)*S ≤
    C*S*(R*S+N/d)*(C+R*D) + a.natAbs*S*N*R := by
  obtain ⟨_,_,hn,hr,hs,_⟩ := e.basic
  have hl : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  refine add_le_add ?_ (le_of_eq ?_)
  · linear_combination (R*S+N/d)*hsq
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  field_simp

lemma flip_prize (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hsq : D^2*R ≤ C^2*S) :
    prize D C (N/d) S R (-(a*d)) k 1 ≤ 4 * prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  let H := C*S*(R*S+N/d)*(C+R*D) + a.natAbs*S*N*R
  have hp : 0 ≤ H := by unfold H; positivity
  have h₁ : C^2*(N/d)*S ≤ H := by
    unfold H
    linarith only [show 0 ≤ C*S*(R*S)*(C+R*D) by positivity,
      show 0 ≤ C*S*(N/d)*(R*D) by positivity,show 0 ≤ a.natAbs*S*N*R by positivity]
  have h₂ : (k:ℝ)^4*(C^2*(N/d)*S) ≤
      (k:ℝ)^5*(a.natAbs:ℝ)^theta*partTerm C D N R S a.natAbs d := by
    refine (mul_le_mul_of_nonneg_left (h₁.trans (le_mul_of_one_le_left hp (factor_lower e hd)))
      (by positivity : 0 ≤ (k:ℝ)^4)).trans_eq ?_
    unfold H partTerm
    ring
  have h₃ : (k:ℝ)^5*((-(a*d):ℤ).natAbs:ℝ)^theta*partTerm D C (N/d) S R (-(a*d):ℤ).natAbs 1 ≤
      (k:ℝ)^5*(a.natAbs:ℝ)^theta*partTerm C D N R S a.natAbs d := by
    rw [partTerm,partTerm,Nat.cast_one,Real.one_rpow,div_one,one_mul,Int.natAbs_neg]
    rw [show ((a*d:ℤ).natAbs:ℝ)^theta = (a.natAbs:ℝ)^theta * (d:ℝ)^theta by
      rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]]
    refine (mul_le_mul_of_nonneg_left (flip_main e hd hsq) (by positivity)).trans_eq ?_
    ring
  have hnn := prize_nn e d
  have herr := mul_le_mul_of_nonneg_left (flip_error e hd hsq)
    (by positivity : 0 ≤ (k:ℝ)^4)
  unfold prize diagonal at hnn ⊢
  linarith only [h₂,h₃,herr,hnn,show 0 ≤ (k:ℝ)^4*(D^2*N*R) by positivity,
    show 0 ≤ (k:ℝ)^4*(C^2*D*S*Real.sqrt (R*(R*S+N))) by positivity]


end MovingKloosterman
end

/-! ### FlipBlocks -/

/-! Criteria in the reciprocal orientation with sharp dependence on the coefficient block. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

open scoped ContDiff Topology
open BettinChandee
variable {W : ℕ → ℝ} {g : Weight} {u v r s c l m n : ℕ} {w x : ℝ}

def FlipFits (P : BlockRegion) (C D N R S : ℝ) (a : ℤ) (k d : ℕ) : Prop :=
  (∀ r ∈ band R, k.Coprime r) ∧ a.natAbs*N ≤ 4*C*D*R*S ∧
  prize D C (N/d) S R (-(a*d)) k 1 ≤ 64 * prize C D N R S a k d ∧
  P D C (N/d) S R (-(a*d)) k 1

theorem PairBound.reverse {P : BlockRegion} (h : PairBound P) :
    Blocks (FlipFits P) := by
  intro ε he W hw
  obtain ⟨K,hK,hf⟩ := h ε he (wavePrice W) (wave_price_pos hw)
  refine ⟨8*K,by positivity,?_⟩
  intro C D N R S a k u v d g e hu hd hh hb hg
  obtain ⟨hk,ht,h₀,h₁⟩ := hh
  have hc : (v*u).Coprime k := by rwa [mul_comm]
  have hr := hf (flip_params e hd) hc (flip_part e hd) h₁ (transpose_supp e hb d)
    (transpose_test e hw hb hg.separate d ht)
  rw [flip_scale C D R S k hd] at hr
  refine (flip_mass e hu hk hd g).trans (hr.trans ?_)
  refine (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans_eq ?_
  ring

def AnyGeom (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  PlaneFits C D N R S a k d ∨ MoveFits C D N R S a k d ∨ FoldFits C D N R S a k d

theorem flip_blocks : Blocks (FlipFits AnyGeom) :=
  (plane_pair.join (move_pair.join fold_pair)).reverse

def ResidualFlip (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ResidualFold C D N R S a k d ∧ ¬FlipFits AnyGeom C D N R S a k d

theorem flip_residual : First ↔ Blocks ResidualFlip := by
  rw [fold_residual]
  constructor
  · exact fun h => h.restrict (fun _ _ hh => hh.1)
  intro h
  apply (flip_blocks.join h).restrict
  intro C D N R S a k d _ _ hu
  exact (Classical.em _).imp_right (fun hh => ⟨hu,hh⟩)


end MovingKloosterman
end

/-! ### LaneBlocks -/

/-! The averaged bound applies in either orientation, with every positive epsilon. -/

noncomputable section
namespace MovingKloosterman
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable  {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}


variable {ε J : ℝ}

lemma supply_one (he : 0 < ε) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ X, 2 ≤ X → Line.Supply X (J*X^ε) := by
  obtain ⟨C,hC,h⟩ := Line.supply_exists he
  refine ⟨1+C,by linarith,?_⟩
  intro X hX l Q U b hk ha hm hq hQ hu hU hb hr
  refine (h X hX _ _ _ _ hk ha hm hq hQ hu hU hb hr).mono ?_
  have hp := l.mp
  have hh : 0 < X := by linarith
  gcongr
  linarith

def multCost (K J ε : ℝ) := (K*6^(ε/12))^2 * (J*24^(ε/6))

lemma avg_power (hx : 1 ≤ X) (hη : η ≤ ε/39) (hj : 1 ≤ J)
    (ht : T^4 = K*(6*X^3)^(ε/12)) :
    T^8*(J*(4*(6*X^3))^(ε/6))*(X^η)^39 ≤ multCost K J ε*(X^ε)^2 := by
  have hp := one_pos.trans_le hx
  have h1 : T^8 = (K*6^(ε/12))^2 * X^(ε/2) := by
    rw [show T^8=(T^4)^2 by ring,ht,Real.mul_rpow (by norm_num) (by positivity),
      ←mul_assoc,mul_pow,←Real.rpow_natCast_mul hp.le,←Real.rpow_mul_natCast hp.le,
      show (((3:ℕ):ℝ)*(ε/12))*((2:ℕ):ℝ)=ε/2 by push_cast; ring]
  have h2 : J*(4*(6*X^3))^(ε/6) = J*24^(ε/6) * X^(ε/2) := by
    rw [←mul_assoc,show (4:ℝ)*6=24 by norm_num, Real.mul_rpow (by norm_num) (by positivity),
      ←Real.rpow_natCast_mul hp.le,show ((3:ℕ):ℝ)*(ε/6)=ε/2 by push_cast; ring, mul_assoc]
  have h3 : (X^η)^39 ≤ X^ε := by
    rw [←Real.rpow_mul_natCast hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  rw [h1,h2,mul_mul_mul_comm _ (X^(ε/2)),←Real.rpow_add hp,add_halves,multCost,
    mul_assoc _ (X^ε),sq (X^ε)]

theorem avg_pair : PairBound AvgFits := by
  intro ε he W hw
  let η := min 1 (ε/39)
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/12 by positivity)
  obtain ⟨D₀,hD₀,hD⟩ := decay_exists W
  obtain ⟨J,hJ,hj⟩ := supply_one (show 0 < ε/6 by positivity)
  have hc := Trial.mix_pos W D₀ η
  have hp : 0 < multCost K J ε := by unfold multCost; positivity
  refine ⟨Real.sqrt (Trial.mixC W D₀ η * multCost K J ε),by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd ha hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg⟩
  obtain ⟨T,ht,ht'⟩ := hb (6*p.box.X^3) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ p.box.hX))
  have hq := hj p.room p.room_two
  have h₁ : 1 ≤ J*p.room^(ε/6) := one_le_mul_of_one_le_of_one_le hJ
    (Real.one_le_rpow (one_le_two.trans p.room_two) (by positivity))
  refine (p.averaged_fit hη (min_le_left ..) hd ha ht hD₀ hD h₁ hq).trans ?_
  have hu := avg_power p.box.hX (min_le_right (1:ℝ) (ε/39)) hJ ht'
  refine mul_le_mul_of_nonneg_right ?_ (prize_nn e d)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (mul_pos hc hp).le,mul_assoc (Trial.mixC ..)]
  rw [←p.box_X]
  exact mul_le_mul_of_nonneg_left hu hc.le

theorem PairBound.blocks {P : BlockRegion} (h : PairBound P) : Blocks P := by
  intro ε he W hw
  obtain ⟨K,hK,hh⟩ := h ε he W hw
  exact ⟨K,hK,fun e h₀ hd hp hb hg =>
    hh e h₀ hd hp hb hg.separate⟩

theorem avg_blocks : Blocks AvgFits := avg_pair.blocks
theorem avg_reverse : Blocks (FlipFits AvgFits) := avg_pair.reverse


end MovingKloosterman
end

/-! ### BareSupply -/

/-! With the multiplier on the arbitrary coefficients, the interval edge has unit frequency. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}


def plainLine (hσ : |σ| = 1) (hw : 1 ≤ p.box.window η) : Line where
  k := p.k
  σ := σ
  M := p.box.window η
  kp := p.e.hk
  nz := Int.natAbs_pos.mp (by rw [sig_abs hσ]; decide)
  one := hw

lemma plain_eq (hσ : |σ| = 1) (hm : 1 ≤ p.box.window η)
    (w : Windows U V Z) {L : Strip} (hL : w.left = L) (hh : 2*L.W ≤ L.P) (s : ℕ) :
    p.leftEdge w s η hσ =
      (p.plainLine hσ hm).edge (Line.simple (p.angle s 1 σ)) L hh := by
  subst L
  have heq := funext (p.coefficient (p.plainLine hσ hm) rfl s 1 σ)
  simp only [one_mul] at heq
  rw [Line.edge,heq]
  rfl

def BareRates (η : ℝ) (σ : ℤ) (U : ℝ) (F : ℕ → ℝ) :=
  ∀ r (hr : r ∈ band p.R) s (hs : s ∈ band p.S) (hσ : |σ| = 1),
    ∀ {V Z : ℝ} (w : Windows U V Z) (hu : 0 < U), w.left = anchor hu →
        Rate (p.leftEdge w s η hσ) (p.level hr hs) (F (r*s))

lemma plain_rates (hη' : η ≤ 1) (hσ : |σ| = 1) (hm : 1 ≤ p.box.window η)
    (hu : 0 < U) (hU : U ≤ p.box.X^2)
    (hg : 0 < G) (hl : Line.Supply p.room G) (ht : WattEnergy.Allowance p.room T) :
    ∃ F, (∀ u, 0 ≤ F u) ∧
      (∑ r ∈ band p.R, ∑ s ∈ band p.S, F (r*s) ≤ T*p.ledger η G 1 U) ∧
      p.BareRates η σ U F := by
  let l := p.plainLine hσ hm
  have h₁ : (l.A:ℝ) = 1 := by
    change (σ.natAbs:ℝ) = 1
    rw [sig_abs hσ,Nat.cast_one]
  have h₂ : l.M = p.box.window η := rfl
  have hh := hl l (p.R*p.S) U 1 (p.k_X.trans p.fit_room)
    (h₁.le.trans (by linarith only [p.room_two])) (p.win_room hη') p.rs_pos (p.rs_X.trans p.fit_room)
    hu (hU.trans (pow_le_pow_left₀ p.box.xp.le p.fit_room 2)) le_rfl
    (by rw [h₁,h₂,one_pow,mul_one]; exact hm)
  have hp : 0 < G*(l.k:ℝ)^2*(p.R*p.S+l.M+1*Real.sqrt U) := by
    have := l.kp
    have := l.mp
    have := p.rs_pos
    positivity
  have h₃ := anchor_half hu
  nth_rw 1 [←anchor_area hu] at hh
  obtain ⟨F,hF,hF',hf⟩ := hh.pool hp h₃
  refine ⟨F,hF,(p.rs_sum ht hF).trans (mul_le_mul_of_nonneg_left hF' ht.pos.le),?_⟩
  intro r hr s hs hσ' V Z w hu' hw
  rw [p.plain_eq hσ' hm w hw (anchor_half _) s]
  have he : (l.stage (r*s)).straight = (p.level hr hs).straight :=
    l.link (span_iff.mp (p.rs_span hr hs)).1 rfl (by rw [←mul_assoc]; rfl)
  exact moveRate he (hf _ (p.rs_span hr hs) (p.angle s 1 σ) (ZMod.val_lt _))


end MovingKloosterman.Trial
end

/-! ### BareRow -/

/-! The original progression transform with a free local majorant for the arbitrary edge. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}


def lineCharge (η T K U V : ℝ) :=
  (p.k*(2*p.R)) * (p.taper η T K*(8*traceSize p.C p.R p.S p.k/(U*(V/p.expand η))) *
    p.box.window η)

lemma charge_nn (hη : 0 < η) (ht : WattEnergy.Allowance p.large T) (K : ℝ)
    (hu : 0 < U) (hv : 0 < V) : 0 ≤ p.lineCharge η T K U V := by
  have h₁ := one_pos.trans_le (p.expand_one hη)
  have h₂ := p.rp
  have h₃ := p.trace_pos
  have h₄ := p.taper_nn η K ht
  have h₅ := p.box.window_pos η
  unfold lineCharge
  positivity

variable {F : ℕ → ℝ} {B : ℝ}
set_option maxHeartbeats 600000 in
theorem plain_bound (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (v : ℕ → ℂ) (hz : z ∈ ys) (h : Caps p.C p.D p.N p.R p.S p.a p.k U V)
    (ht : WattEnergy.Allowance p.large T) (hk : 0 < K) (hK : Decays p.W K)
    (hn : 0 ≤ F (r*s)) (hf : p.BareRates η σ U F)
    (hb : price (p.modulus r s) (p.mult d) (p.N/d) (V/p.expand η) ≤ B) :
    ‖p.transform η σ v d r s z‖^2 ≤
      p.lineCharge η T K U V * (F (r*s)*B) * p.norm2 d v := by
  let L := p.level hr hs
  let Y : ℝ := s*p.C
  have hy : 0 < Y := mul_pos (p.sp.trans (band_range p.sp hs).1) p.cp
  have hq : (Y*L.root)^2 = p.height r s := p.level_height hr hs
  have hv₀ := p.valid_all hη h r hr s hs
  obtain ⟨w,hw⟩ := windows_fixed hv₀.up hv₀.vp (mul_pos hy L.root_pos)
    (by rw [hq]; exact hv₀.prod)
  let i := p.leftEdge w s η hσ
  let j := p.rightEdge w hd v
  have hu : i.U.area = U := w.one
  have hv : j.U.area = V/p.expand η := w.two
  have hj : j.Fits p.large := ⟨((p.e.numerator (mem_filter.mp hd).1).2.trans
    (by rw [←p.box_X]; exact hv₀.upper)),by rw [hv]; exact hv₀.vx⟩
  have hm : Match i j (Y*L.root) := p.compatible w s hσ hd v
    (by rw [hq]; exact hv₀.pos) (by rw [hq]; exact hv₀.neg)
  rw [p.transform_eq w hr hs hη hσ hd v hz]
  have hg : Rate i L (F (r*s)) := hf r hr s hs hσ w h.up hw
  have hh := (p.smoothPlain w r hs hη hσ hd v hz).arithmetic (H:=L) (L:=L)
    rfl hg hy hm (p.res s) ht hj hk hK
  refine hh.trans ?_
  change (L.r:ℝ)*(p.taper η T K*((Y*L.root)^2/(i.U.area*j.U.area))*
      (p.box.window η*j.energy)*(F (r*s)*j.cost L)) ≤ _
  rw [hu,hv,hq]
  have h₀ := p.taper_nn η K ht
  have h₁ := h.up
  have h₂ := hv₀.vp
  have h₃ := p.box.window_pos η
  have h₄ := j.energy_nn
  have h₅ := j.cost_pos L
  have h₆ := p.trace_pos
  have h₇ := p.rp
  have h₈ : j.cost L ≤ B := by rw [price_eq,hv]; exact hb
  have h₉ : (L.r:ℝ) ≤ p.k * (2*p.R) := by
    change (↑(p.k*r:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (band_range p.rp hr).2 (Nat.cast_nonneg _)
  calc
    _ ≤ (p.k*(2*p.R))*(p.taper η T K*(8*traceSize p.C p.R p.S p.k/(U*(V/p.expand η)))*
      (p.box.window η*j.energy)*(F (r*s)*B)) := by
          have hf' := (p.height_range hr hs).2
          have hvv := p.trace_pos.trans_le (p.height_range hr hs).1
          have := h₅.trans_le h₈
          gcongr
    _ = _ := by
      rw [lineCharge,show j.energy = p.norm2 d v from rfl]
      ring


end MovingKloosterman.Trial
end

/-! ### BarePool -/

/-! Summation with the exact common divisor retained inside the sum over levels. -/

noncomputable section
namespace MovingKloosterman.Trial
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable (p : Trial) {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}


variable {B : ℝ}

def localRate (d : ℕ) (V : ℝ) (r s : ℕ) :=
  price (p.modulus r s) (p.mult d) (p.N/d) V

lemma localRate_one (d : ℕ) (hv : 0 ≤ V) (r s : ℕ) :
    1 ≤ p.localRate d V r s := price_one _ _ (div_nonneg p.np.le (Nat.cast_nonneg _)) hv

lemma bare_one (hη : 0 < η) (d : ℕ) (hv : 0 ≤ V) (r s : ℕ) :
    price (p.modulus r s) (p.mult d) (p.N/d) (V/p.expand η) ≤ p.localRate d V r s := by
  have := p.np
  have hh := div_le_self hv (p.expand_one hη)
  unfold localRate price
  gcongr

def Pooled (η T G : ℝ) (σ : ℤ) (d : ℕ) (U V B : ℝ) :=
  ∃ F, (∀ u, 0 ≤ F u) ∧ p.BareRates η σ U F ∧
    (∑ r ∈ band p.R, ∑ s ∈ band p.S, F (r*s)*p.localRate d V r s ≤
      T^5*p.ledger η G 1 U * B)

lemma pool_simple (hη' : η ≤ 1) (hσ : |σ| = 1) (hm : 1 ≤ p.box.window η)
    (hu : 0 < U) (hU : U ≤ p.box.X^2) (hg : 0 < G)
    (hl : Line.Supply p.room G) (ht : WattEnergy.Allowance p.room T)
    (hb : 0 ≤ B) (h : ∀ r ∈ band p.R, ∀ s ∈ band p.S, p.localRate d V r s ≤ B) :
    p.Pooled η T G σ d U V B := by
  obtain ⟨F,hF,hh,hf⟩ := p.plain_rates hη' hσ hm hu hU hg hl ht
  refine ⟨F,hF,hf,?_⟩
  have he := hh.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ ht.one
    (by decide : (5:ℕ) ≠ 0)) (p.ledger_nn η U hg.le le_rfl))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hb)
  simp only [sum_mul]
  exact sum_le_sum fun r hr => sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (h r hr s hs) (hF _)

theorem pooled_bound (hη : 0 < η) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : Caps p.C p.D p.N p.R p.S p.a p.k U V)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 0 < G) (hb : 0 ≤ B) (hf : 1 ≤ p.box.window η → p.Pooled η T G σ d U V B) :
    p.totalMass d (p.side η σ) ≤
      4*(p.D/p.k)^2 * p.lineCharge η T K U V * (T^5*p.ledger η G 1 U*B) := by
  have ht' := p.restriction ht
  have hp := p.charge_nn hη ht' K h.up h.vp
  rw [p.rows_eq]
  by_cases hm : 1 ≤ p.box.window η
  swap
  · have hem : small (p.box.window η) = ∅ := eq_empty_of_forall_notMem fun m h₀ =>
      hm ((by exact_mod_cast (mem_block.mp h₀).1 : (1:ℝ) ≤ m).trans (mem_block.mp h₀).2)
    have := p.ledger_nn η U hg.le le_rfl
    have := ht.pos
    simp only [row,side,hem,sum_empty,sum_const_zero,norm_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    positivity
  obtain ⟨F,hF,hf',hsum⟩ := hf hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  simp only [mul_sum]
  refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
  rw [mul_assoc (4*_)]
  have hh := hF (r*s)
  have ha := one_pos.trans_le (p.localRate_one d h.vp.le r s)
  exact p.row_bound hs (by positivity) fun v z hz =>
    p.plain_bound hr hs hη hσ hd v hz h ht' hk hK hh hf' (p.bare_one hη d h.vp.le r s)


end MovingKloosterman.Trial
end

/-! ### BareCost -/

/-! The unshifted level average with a free right-side estimate. -/

noncomputable section
namespace MovingKloosterman
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable  {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}


def bareCost (C D R S : ℝ) (k : ℕ) (U V B : ℝ) :=
  (k:ℝ)^2 * D^2 * R * dualSize C D S k * (traceSize C R S k/(U*V)) *
    (R*S + dualSize C D S k + 1*Real.sqrt U) * B

def PlainFits (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ∃ U V B, Caps C D N R S a k U V ∧ 0 ≤ B ∧
    (∀ r ∈ band R, ∀ s ∈ band S, price (k*r*s) (a*d:ℤ).natAbs (N/d) V ≤ B) ∧
    bareCost C D R S k U V B ≤ 256 * prize C D N R S a k d

namespace Trial
variable (p : Trial) {B : ℝ}

set_option maxHeartbeats 650000 in
theorem bare_bound (hη : 0 < η) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : Caps p.C p.D p.N p.R p.S p.a p.k U V)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 0 < G) (hb : 0 ≤ B) (hf : 1 ≤ p.box.window η → p.Pooled η T G σ d U V B) :
    p.totalMass d (p.side η σ) ≤ avgFactor K * (T^8*G*(p.box.X^η)^39) *
      bareCost p.C p.D p.R p.S p.k U V B := by
  have ht' := ht.pos
  have hh := p.charge_nn hη (p.restriction ht) K h.up h.vp
  refine (p.pooled_bound hη hσ hd h ht hk hK hg hb hf).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (p.ledger_le hη hg le_rfl U)
      (pow_nonneg ht'.le 5)) hb) (by positivity)).trans_eq ?_)
  have he : 8*traceSize p.C p.R p.S p.k/(U*(V/p.expand η)) =
      8*(traceSize p.C p.R p.S p.k/(U*V))*p.expand η := by
    rw [←mul_div_assoc,div_div_eq_mul_div]
    ring
  rw [lineCharge,taper,bareCost,avgFactor,he,p.expanded]
  have hkp := p.kpos
  generalize dualSize p.C p.D p.S p.k = H
  generalize traceSize p.C p.R p.S p.k/(U*V) = Y
  unfold expand
  rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero 2 hkp.ne')).mpr
  ring

end Trial


end MovingKloosterman
end

/-! ### BarePair -/

/-! A common passage from the two signs to the original progression estimate. -/

noncomputable section
namespace MovingKloosterman
open Finset MovingPlane.Progression
open scoped Classical FourierTransform SchwartzMap

variable  {n r s c d : ℕ} {η T : ℝ}

open WattSum MovingPlane
variable {σ : ℤ} {z X U V Z : ℝ} 

open MovingPlane.Transfer
variable {e : ℕ}

open MovingPlane.Average
variable {K G δ b : ℝ}


def SideBound (P : BlockRegion) :=
  ∀ (p : Trial) {η T K G : ℝ} {σ : ℤ} {d : ℕ},
    0 < η → η ≤ 1 → |σ| = 1 → d ∈ partA p.N p.a.natAbs →
    P p.C p.D p.N p.R p.S p.a p.k d →
    WattEnergy.Allowance p.room T → 0 < K → Decays p.W K →
    1 ≤ G → Line.Supply p.room G →
    p.totalMass d (p.side η σ) ≤ avgFactor K*256*(T^8*G*(p.box.X^η)^39)*p.budget d

open Trial WattEnergy

variable {P : BlockRegion}

theorem SideBound.original (hbound : SideBound P) (p : Trial) (hη : 0 < η) (hη' : η ≤ 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : P p.C p.D p.N p.R p.S p.a p.k d)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 1 ≤ G) (hl : Line.Supply p.room G) :
    p.totalMass d p.original ≤ mixC p.W K η * (T^8*G*(p.box.X^η)^39) * p.budget d := by
  have hh := p.large_enough.trans p.room_large
  have hs : Allowance (4*p.box.X) T :=
    ⟨ht.one,fun _ h₁ h₂ => ht.divisors _ h₁ (h₂.trans hh),
      fun _ h₁ h₂ => ht.logarithms _ h₁ (h₂.trans hh)⟩
  let F := T^8*G*(p.box.X^η)^39
  have h₁ := one_le_pow₀ (Real.one_le_rpow p.box.hX hη.le) (n:=39)
  have h₂ : 1 ≤ F := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht.one) hg) h₁
  have ht' := ht.pos
  have h₃ : T^5 ≤ F := (pow_le_pow_right₀ ht.one (by decide : (5:ℕ) ≤ 8)).trans
    ((le_mul_of_one_le_right (by positivity) hg).trans
      (le_mul_of_one_le_right (by positivity) h₁))
  have hp := one_pos.trans_le h₂
  have hpn := avg_nonneg K
  have hz : ∀ σ : ℤ, |σ| = 1 → p.totalMass d (p.side η σ) ≤ avgFactor K*256*F*p.budget d := by
    intro σ hσ
    exact hbound p hη hη' hσ hd h ht hk hK hg hl
  refine (p.settle hη hs hd hz).trans (mul_le_mul_of_nonneg_right ?_ (prize_nn p.e d))
  unfold mixC
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (p.W 0)),hp,
    le_mul_of_one_le_right (sq_nonneg (tailCost p.W η)) h₂]



theorem SideBound.pair (hbound : SideBound P) : PairBound P := by
  intro ε he W hw
  let η := min 1 (ε/39)
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/12 by positivity)
  obtain ⟨D₀,hD₀,hD⟩ := decay_exists W
  obtain ⟨J,hJ,hj⟩ := supply_one (show 0 < ε/6 by positivity)
  have hc := Trial.mix_pos W D₀ η
  have hp : 0 < multCost K J ε := by unfold multCost; positivity
  refine ⟨Real.sqrt (Trial.mixC W D₀ η * multCost K J ε),by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd ha hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg⟩
  obtain ⟨T,ht,ht'⟩ := hb (6*p.box.X^3) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ p.box.hX))
  have hq := hj p.room p.room_two
  have h₁ : 1 ≤ J*p.room^(ε/6) := one_le_mul_of_one_le_of_one_le hJ
    (Real.one_le_rpow (one_le_two.trans p.room_two) (by positivity))
  refine (hbound.original p hη (min_le_left ..) hd ha ht hD₀ hD h₁ hq).trans ?_
  have hu := avg_power p.box.hX (min_le_right (1:ℝ) (ε/39)) hJ ht'
  refine mul_le_mul_of_nonneg_right ?_ (prize_nn e d)
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (mul_pos hc hp).le,mul_assoc (Trial.mixC ..)]
  rw [←p.box_X]
  exact mul_le_mul_of_nonneg_left hu hc.le


theorem plain_side : SideBound PlainFits := by
  intro p η T K G σ d hη hη' hσ hd h ht hk hK hg hl
  obtain ⟨U,V,B,hc,hb,hf,h⟩ := h
  have hg' := one_pos.trans_le hg
  have hU := hc.ux
  rw [←p.box_X] at hU
  refine (p.bare_bound hη hσ hd hc ht hk hK hg' hb
    (fun hm => p.pool_simple hη' hσ hm hc.up hU hg' hl ht hb hf)).trans ?_
  have := avg_nonneg K
  have hp := p.box.xp
  have ht₁ := ht.pos
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold Trial.budget
  ring

theorem plain_pair : PairBound PlainFits := plain_side.pair
theorem plain_blocks : Blocks PlainFits := plain_pair.blocks
theorem plain_reverse : Blocks (FlipFits PlainFits) := plain_pair.reverse


end MovingKloosterman
end
