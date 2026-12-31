import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Residual
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.First.Weighted
-- SPDX-License-Identifier: Apache-2.0

/-! ### LaneShape -/

/-! The profiles for both placements of the shift satisfy the uniform Fourier estimate. -/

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


lemma profile (r s n : ℕ) (z : ℝ) : Profile p.W (p.amplitude r s n z) := by
  have h := p.hg.c_norm p.cp (p.D*z) n r s
  exact ⟨contDiff_of_differentiable_iteratedDeriv (fun j _ => h.1 _),h.2,p.amp_supp r s n z⟩

def frequency (s : ℕ) (σ : ℤ) (η z : ℝ) :=
  -((σ:ℝ)*p.box.window η*(p.D/p.k)/(s*p.C))*z

lemma freq_le (hs : s ∈ band p.S) (hz : z ∈ ys) (hσ : |σ| = 1) (η : ℝ) :
    |p.frequency s σ η z| ≤ 15*p.box.X^η := by
  have h₁ := p.kpos
  have h₂ := p.cp
  have h₃ := p.dp
  have h₄ := p.sp
  have h₅ := (band_range p.sp hs).1
  have h₆ := p.box.xp
  have h₇ := h₄.trans h₅
  rw [frequency,abs_mul,abs_neg,abs_div,abs_mul,abs_of_pos (div_pos h₃ h₁),
    abs_of_pos (mul_pos h₇ h₂),abs_mul,←Int.cast_abs,hσ,Int.cast_one,one_mul,
    abs_of_pos (p.box.window_pos η),abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hz.1)]
  calc
    _ ≤ p.box.window η*(p.D/p.k)/(p.S*p.C)*(5/2) := by
      have hz' : 0 ≤ z := (by norm_num : (0:ℝ) ≤ 1/2).trans hz.1
      have hh := hz.2
      have hw := p.box.window_pos η
      gcongr
    _ = _ := by
      change 6*(p.k*p.S*p.C/p.D)*p.box.X^η*(p.D/p.k)/(p.S*p.C)*(5/2) = _
      field_simp
      ring

def smoothMoved (w : Windows U V Z) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r)
    (v : ℕ → ℂ) (hz : z ∈ ys) :
    MovingPlane.Average.Smooth (p.movedWeight w hs hη hσ hd he v hz) p.W where
  profile _ := p.profile ..
  c := p.frequency s σ η z
  range := p.freq_le hs hz hσ η
  phase m _ := by
    have hw := p.box.window_pos η
    have hp : 0 < (e:ℝ) := Nat.cast_pos.mpr (divisors_pos he)
    change p.phase s (σ*(↑(e*m:ℕ):ℤ)) z = p.frequency s σ η z*(m/(p.box.window η/e))
    rw [phase,frequency]
    push_cast
    field_simp

def smoothPlain (w : Windows U V Z) (r : ℕ) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (v : ℕ → ℂ) (hz : z ∈ ys) :
    MovingPlane.Average.Smooth (p.weight w r hs hη hσ hd v hz) p.W where
  profile _ := p.profile ..
  c := p.frequency s σ η z
  range := p.freq_le hs hz hσ η
  phase m _ := by
    have hw := p.box.window_pos η
    change p.phase s (σ*m) z = p.frequency s σ η z*(m/p.box.window η)
    rw [phase,frequency]
    push_cast
    field_simp


end MovingKloosterman.Trial
end

/-! ### MixPack -/

/-! Collect the reduced levels under their original indices, allowing every divisor of a fixed integer. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


variable {U : Strip} {Q G : ℝ} {e : ℕ} {hU : 2*U.W ≤ U.P}

def Broad (l : Line) (Q : ℝ) (U : Strip) (hU : 2*U.W ≤ U.P)
    (e : ℕ) (w : ℕ → ℝ) (G : ℝ) :=
  (∀ u, 0 ≤ w u) ∧ (∑ u ∈ span Q, w u ≤ G) ∧
    ∀ u ∈ span Q, ∀ g ∈ e.divisors, ∀ v : ℕ, u = g*v →
      ∀ y < l.k, Rate (l.edge (simple y) U hU) (l.stage v) (w u)

lemma down {u g v : ℕ} (hu : u ∈ span Q) (hg : 0 < g) (h : u = g*v) :
    v ∈ span (Q/g) := by
  subst u
  have hp : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
  obtain ⟨h₀,h₁,h₂⟩ := span_iff.mp hu
  rw [Nat.cast_mul] at h₁ h₂
  exact span_iff.mpr ⟨Nat.pos_of_mul_pos_left h₀, (div_le_iff₀' hp).mpr h₁,
    by rw [←mul_div_assoc]; exact (le_div_iff₀' hp).mpr h₂⟩

def charges (Q : ℝ) (z : ℕ → ℕ → ℝ) (g u : ℕ) :=
  ∑ v ∈ span (Q/g), if u = g*v then z g v else 0

lemma charges_nn {z : ℕ → ℕ → ℝ} {g : ℕ} (hn : ∀ v, 0 ≤ z g v) (u : ℕ) :
    0 ≤ charges Q z g u := sum_nonneg fun v _ => ite_nonneg (hn v) le_rfl

theorem broad (h : ∀ g ∈ e.divisors, ∃ z, l.Pool (Q/g) U hU z G) :
    ∃ z, l.Broad Q U hU e z (e.divisors.card * G) := by
  choose! z hz using h
  let w (u : ℕ) := ∑ g ∈ e.divisors, charges Q z g u
  have hw (u : ℕ) (g : ℕ) (hg : g ∈ e.divisors) : 0 ≤ charges Q z g u :=
    charges_nn (hz g hg).1 u
  refine ⟨w,fun u => sum_nonneg (hw u),?_,?_⟩
  · unfold w
    rw [sum_comm, ←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun g hg => ?_
    unfold charges
    rw [sum_comm]
    refine le_trans ?_ (hz _ hg).2.1
    refine sum_le_sum fun v _ => ?_
    rw [sum_ite_eq']
    split
    · exact le_rfl
    exact (hz _ hg).1 _
  intro u hu g hg v hv y hy f hf
  have hm := down hu (Nat.pos_of_mem_divisors hg) hv
  have hh : z g v ≤ charges Q z g u := by
    have hx (i : ℕ) (_ : i ∈ span (Q/g)) : 0 ≤ (if u = g*i then z g i else 0) :=
      ite_nonneg ((hz g hg).1 i) le_rfl
    simpa only [ite_eq_left hv, charges] using! single_le_sum hx hm
  exact ((hz _ hg).2.2 v hm y hy f hf).trans (mul_le_mul_of_nonneg_left
    (hh.trans (single_le_sum (hw u) hg)) (mul_nonneg U.area_pos.le l.mp.le))

end Line
end MovingPlane.Average
end

/-! ### MixSupply -/

/-! A uniform bound on the capacities associated with all divisor-reduced levels. -/

noncomputable section
namespace MovingPlane.Average

open Finset MeasureTheory Filter
open scoped Classical FourierTransform SchwartzMap ContDiff RealInnerProductSpace ComplexConjugate

open WattEnergy
namespace Line
variable {l : Line}


def Supply (X G : ℝ) :=
  ∀ (l : Line) (Q U b : ℝ), (l.k:ℝ) ≤ X → (l.A:ℝ) ≤ X → l.M ≤ X →
    0 < Q → Q ≤ X → 0 < U → U ≤ X^2 → 1 ≤ b → (l.A:ℝ) ≤ l.M*b^2 →
    l.Grade Q U (G*l.k^2*(Q+l.M+b*Real.sqrt U))

lemma supply_exists {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X, 2 ≤ X → Supply X (C*X^ε) := by
  obtain ⟨C,hc,h⟩ := uniform he
  exact ⟨C,hc,fun X hx l Q U b => h l X Q U b hx⟩

variable {X G Q U b : ℝ} {e : ℕ}

def share (k : ℕ) (G Q M b U : ℝ) :=
  (k:ℝ)*(2*fadeCost^2*(G*k^2*(Q+M+b*Real.sqrt U)))

lemma share_nn (k : ℕ) {G Q M b : ℝ} (U : ℝ)
    (hg : 0 ≤ G) (hq : 0 ≤ Q) (hm : 0 ≤ M) (hb : 0 ≤ b) :
    0 ≤ share k G Q M b U := by unfold share; positivity

lemma Supply.broad {M Y : ℝ} (h : Supply X G) (hg : 0 < G)
    (hk : (l.k:ℝ) ≤ X) (ha : (l.A:ℝ) ≤ X) (hm : l.M ≤ X)
    (hq : 0 < Q) (hQ : Q ≤ X) (hu : 0 < U) (hU : U ≤ X^2)
    (hb : 1 ≤ b) (hr : (l.A:ℝ) ≤ l.M*b^2) (e : ℕ) (hM : l.M ≤ M) (hY : U ≤ Y) :
    ∃ z, l.Broad Q (anchor hu) (anchor_half hu) e z
      (e.divisors.card * share l.k G Q M b Y) := by
  refine Line.broad fun g hmem => ?_
  have hp : (1:ℝ) ≤ g := by exact_mod_cast Nat.pos_of_mem_divisors hmem
  have hv := div_le_self hq.le hp
  have hh := h l (Q/g) U b hk ha hm (by positivity) (hv.trans hQ) hu hU hb hr
  have hg' : 0 < G*l.k^2*(Q+M+b*Real.sqrt Y) := by
    have := l.kp
    have := l.mp
    have := l.mp.trans_le hM
    positivity
  have hh' : l.Grade (Q/g) (anchor hu).area (G*l.k^2*(Q+M+b*Real.sqrt Y)) := by
    rw [anchor_area]
    exact hh.mono (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv hM)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY) (zero_le_one.trans hb))) (by positivity))
  exact hh'.pool hg' (anchor_half hu)

end Line
end MovingPlane.Average
end

/-! ### BendProd -/

/-! Modulating a smooth test while retaining two derivatives on the normalized band. -/

noncomputable section
namespace MovingPlane.Sep
open scoped Classical

variable {C D E A : ℝ}


lemma mul_diff {x y z t : ℂ} (hc : 0 ≤ C) (_hd : 0 ≤ D) (hx : ‖x‖ ≤ C) (ht : ‖t‖ ≤ D)
    (hy : ‖x-y‖ ≤ C*E) (hz : ‖z-t‖ ≤ D*E) :
    ‖x*z-y*t‖ ≤ 2*C*D*E := by
  rw [show x*z-y*t=x*(z-t)+(x-y)*t by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hx hz (norm_nonneg _) hc)
    (mul_le_mul hy ht (norm_nonneg _) ((norm_nonneg _).trans hy))).trans_eq (by ring)

lemma Twice.widen {g : ℝ → ℂ} (h : Twice g C) (hu : C ≤ D) : Twice g D := by
  obtain ⟨hn,hb,d,hd,he,hf⟩ := h
  exact ⟨hn.trans hu,fun x hx => (hb x hx).trans hu,d,hd,fun x hx => (he x hx).trans hu,
    fun x hx y hy => (hf x hx y hy).trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))⟩

lemma Twice.product {g h : ℝ → ℂ} (hg : Twice g C) (hh : Twice h D) :
    Twice (fun x => g x*h x) (4*C*D) := by
  obtain ⟨hc,hb,f,hf,hf',hl⟩ := hg
  obtain ⟨hd,hd',i,hi,hi',hk⟩ := hh
  have hu : C*D ≤ 4*C*D := by linarith only [mul_nonneg hc hd]
  refine ⟨by positivity,fun x hx => ?_,fun x => f x*h x + g x*i x,
    fun x hx => (hf x hx).mul (hi x hx),fun x hx => ?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul (hb x hx) (hd' x hx) (norm_nonneg _) hc).trans hu
  · refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul (hf' x hx) (hd' x hx) (norm_nonneg _) hc)
      (mul_le_mul (hb x hx) (hi' x hx) (norm_nonneg _) hc)).trans
        (by linarith only [mul_nonneg hc hd])
  intro x hx y hy
  simp only [add_sub_add_comm]
  refine (norm_add_le ..).trans ?_
  exact (add_le_add (mul_diff hc hd (hf' x hx) (hd' y hy) (hl x hx y hy)
    (mean_le hi hi' hx hy)) (mul_diff hc hd (hb x hx) (hi' y hy) (mean_le hf hf' hx hy)
      (hk x hx y hy))).trans_eq (by ring)

lemma Twice.scale {f : ℝ → ℝ} (hf : Twice f C) (h : |A| ≤ D) :
    Twice (fun x => A*f x) (D*C) := by
  have hd := (abs_nonneg A).trans h
  obtain ⟨hc,hb,g,hg,hg',hl⟩ := hf
  refine ⟨by positivity,fun x hx => ?_,fun x => A*g x,
    fun x hx => (hg x hx).const_mul _,fun x hx => ?_,?_⟩
  · rw [norm_mul]; exact mul_le_mul h (hb x hx) (norm_nonneg _) hd
  · rw [norm_mul]; exact mul_le_mul h (hg' x hx) (norm_nonneg _) hd
  intro x hx y hy
  rw [←mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul h (hl x hx y hy) (norm_nonneg _) hd

lemma Twice.wave {f : ℝ → ℝ} (hf : Twice f C) :
    Twice (fun x => osc (f x)) (growth C) := by
  obtain ⟨hc,hb,g,hg,hg',hl⟩ := hf
  let c : ℂ := 2*Real.pi*Complex.I
  have hn : ‖c‖ ≤ 8 := by
    unfold c
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      Complex.norm_I,mul_one]
    norm_num
    linarith only [Real.pi_lt_four]
  have hd (x : ℝ) (hx : x ∈ band) :
      HasDerivAt (fun x => osc (f x)) (osc (f x)*(c*g x)) x :=
    ((hg x hx).ofReal_comp.const_mul c).cexp
  have h8 : 8*C ≤ growth C := by unfold growth; linarith only [sq_nonneg C]
  refine ⟨zero_le_one.trans (growth_one hc),fun x _ => by rw [osc_norm]; exact growth_one hc,
    _,hd,fun x hx => ?_,?_⟩
  · rw [norm_mul,osc_norm,one_mul,norm_mul,Complex.norm_real]
    exact (mul_le_mul hn (hg' x hx) (norm_nonneg _) (by norm_num)).trans h8
  intro x hx y hy
  let a (x : ℝ) := osc (f x)
  have ha : ‖a x-a y‖ ≤ 8*C*|x-y| :=
    (osc_diff ..).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mean_le hg hg' hx hy) (by norm_num))
  rw [show a x*(c*g x)-a y*(c*g y)=a x*(c*((g x:ℂ)-g y))+(a x-a y)*(c*g y) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul (a x),norm_mul c,norm_mul (a x-a y),norm_mul c,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,show ‖a x‖ = 1 from osc_norm _,one_mul]
  refine (add_le_add (mul_le_mul hn (hl x hx y hy) (norm_nonneg _) (by norm_num))
    (mul_le_mul ha (mul_le_mul hn (hg' y hy) (norm_nonneg _) (by norm_num))
      (by positivity) (by positivity))).trans ?_
  unfold growth
  linarith only [abs_nonneg (x-y)]

end MovingPlane.Sep
end

/-! ### MoveBlocks -/

/-! The geometric estimate with either placement of the multiplier. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

theorem trial_blocks {P : BlockRegion}
    (h : ∀ (p : Trial) {d : ℕ} {η T : ℝ}, 0 < η → d ∈ partA p.N p.a.natAbs →
      P p.C p.D p.N p.R p.S p.a p.k d → WattEnergy.Allowance p.large T →
      p.totalMass d p.original ≤
        Trial.totalConstant p.W η * ((T^2)^8*(p.box.X^η)^7) * p.budget d) :
    Blocks P := by
  intro ε he W hw
  let η := ε/7
  have he' : 0 < η := div_pos he (by norm_num)
  obtain ⟨K,hK,hb⟩ := WattEnergy.allowance_exists (show 0 < ε/8 by positivity)
  have hc := Trial.total_pos W η
  refine ⟨Real.sqrt (Trial.totalConstant W η)*K^2,by positivity,?_⟩
  intro C D N R S a k u v d g e _ hd hp hh hg
  let p : Trial := ⟨C,D,N,R,S,a,k,u,v,W,g,e,hw,hh,hg.separate⟩
  obtain ⟨T,ht,ht'⟩ := hb (p.box.X^2) (one_le_pow₀ p.box.hX)
  have ht'' : (T^2)^4 = K^2*(p.box.X^2)^(ε/4) := by
    rw [show (T^2)^4=(T^4)^2 by ring,ht',mul_pow,
      ←Real.rpow_mul_natCast (sq_nonneg p.box.X),show ε/8*↑(2:ℕ)=ε/4 by push_cast; ring]
  refine (h p he' hd hp ht).trans_eq ?_
  rw [show (T^2)^8*(p.box.X^η)^7=(K^2*p.box.X^ε)^2 from powers_charge p.box.xp ht'',p.box_X]
  rw [mul_assoc (Real.sqrt _),mul_pow (Real.sqrt _),Real.sq_sqrt hc.le]
  rfl

theorem move_blocks : Blocks MoveFits :=
  trial_blocks fun p _ _ _ hη hd h ht => p.move_fit hη hd h ht

def ResidualMove (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ResidualPlane C D N R S a k d ∧ ¬MoveFits C D N R S a k d

theorem move_residual : First ↔ Blocks ResidualMove := by
  rw [plane_residual]
  constructor
  · exact fun h => h.restrict (fun _ _ hh => hh.1)
  intro h
  apply (move_blocks.join h).restrict
  intro C D N R S a k d _ _ hu
  exact (Classical.em _).imp_right (fun hh => ⟨hu,hh⟩)

end MovingKloosterman
end

/-! ### MoveWide -/

/-! A concrete scale selection with explicit upper bounds. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

def wideArea (N R S : ℝ) (k d : ℕ) := max (levelSize R S k) (N/d)

lemma geom_sizes (e : Params C D N R S a k) :
    1 ≤ levelSize R S k ∧ 0 < dualSize C D S k ∧ 0 < traceSize C R S k ∧
    levelSize R S k ≤ scale C D N R S a k ∧ N ≤ scale C D N R S a k ∧
    traceSize C R S k ≤ (scale C D N R S a k)^2 := by
  obtain ⟨hc,hd,hn,hr,hs,ha,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  have hC := e.hc
  have hD := e.hd
  have hN := e.hn
  have hR := e.hr
  have hS := e.hs
  have hq : 1 ≤ k*R*S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hk hR) hS
  unfold dualSize traceSize levelSize scale
  refine ⟨hq,by positivity,by positivity,?_,?_,?_⟩
  · refine (le_mul_of_one_le_right (by positivity : 0 ≤ k*R*S)
      (show 1 ≤ a.natAbs*C*D*N from ?_)).trans_eq (by ring)
    repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le
  · refine (le_mul_of_one_le_right hn.le
      (show 1 ≤ a.natAbs*C*D*(k*R*S) from ?_)).trans_eq (by ring)
    repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le
  · have hv : S*C*(k*R) ≤ a.natAbs*k*C*D*N*R*S := by
      refine (le_mul_of_one_le_right (by positivity : 0 ≤ S*C*(k*R))
        (show 1 ≤ a.natAbs*D*N from ?_)).trans_eq (by ring)
      repeat' first | assumption | apply one_le_mul_of_one_le_of_one_le
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hv 2)
    rw [mul_pow (S*C) (k*R)]
    exact mul_le_mul_of_nonneg_left
      (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hk hR) (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)

lemma wide_one (e : Params C D N R S a k) (d : ℕ) : 1 ≤ wideArea N R S k d :=
  (geom_sizes e).1.trans (le_max_left ..)

lemma wide_move (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : (a*d:ℤ).natAbs * wideArea N R S k d ≤ 4*C*D*R*S) :
    MoveCaps C D N R S a k d (traceSize C R S k / wideArea N R S k d) (wideArea N R S k d) := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨_,_,ht,hq,hN,hZ⟩ := geom_sizes e
  have hv := wide_one e d
  have hv' := one_pos.trans_le hv
  have hk' := one_pos.trans_le hk
  have h₁ : N/d ≤ wideArea N R S k d := le_max_right ..
  have h₂ := div_pos ht hv'
  refine ⟨h₂,hv',(div_le_self ht.le hv).trans hZ,?_,?_,?_,?_⟩
  · exact (max_le hq ((part_range hn hd).2.trans hN)).trans
      (le_self_pow₀ e.scale_lower.1 (by decide))
  · rw [div_mul_cancel₀ _ hv'.ne']
    linarith
  · rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right ha (geom_sizes e).2.1.le).trans_eq ?_
    unfold dualSize traceSize
    field_simp
  · refine (mul_le_mul_of_nonneg_right h₁ h₂.le).trans ?_
    rw [mul_div_cancel₀ _ hv'.ne']
    linarith

lemma wide_cond (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (ha : (a.natAbs:ℝ)*k*N ≤ 4*C*D) :
    (a*d:ℤ).natAbs * wideArea N R S k d ≤ 4*C*D*R*S := by
  obtain ⟨hc,hD,hn,hr,hs,_,hk⟩ := e.basic
  have hd' := (mem_Icc.mp (mem_filter.mp hd).1)
  have hl : 0 < (d:ℝ) := Nat.cast_pos.mpr hd'.1
  have hu := (Nat.cast_le.mpr hd'.2).trans (Nat.floor_le hn.le)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,wideArea,mul_max_of_nonneg _ _ (by positivity)]
  apply max_le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hr.le) hs.le)
    rw [levelSize,show a.natAbs*k*N*R*S = a.natAbs*N*(k*R*S) by ring]
    gcongr
  rw [mul_assoc,mul_div_cancel₀ _ hl.ne']
  have h := one_le_mul_of_one_le_of_one_le e.hr e.hs
  calc
    _ ≤ a.natAbs*k*N := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hk) hn.le
    _ ≤ _ := ha.trans ((le_mul_of_one_le_right (by positivity) h).trans_eq (by ring))

end MovingKloosterman
end

/-! ### MoveCriterion -/

/-! Concrete estimates for the two contributions at the selected scales. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

lemma area_fare (hH : 0 < H) (hQ : 0 < Q) (hZ : 0 < Z) (hV : Q ≤ V) (J : ℝ) :
    fare Q H (Z/V) * fare Q J V ≤
    2 * (V/Q + H * Real.sqrt (Z*V)/Q^2) := by
  have hV' := hQ.trans_le hV
  have ha : fare Q H (Z/V) ≤ 1+H*Real.sqrt (Z/V)/Q := add_le_add le_rfl (min_le_right ..)
  have hb : fare Q J V ≤ 2*(V/Q) := by
    have hh : 1 ≤ V/Q := (one_le_div hQ).mpr hV
    unfold fare
    linarith only [min_le_left (V/Q) (J*Real.sqrt V/Q),hh]
  have hc : Real.sqrt (Z/V)*V = Real.sqrt (Z*V) := by
    rw [show Real.sqrt (Z/V)*V = Real.sqrt (Z/V)*Real.sqrt (V^2) by rw [Real.sqrt_sq hV'.le],←Real.sqrt_mul (by positivity),show Z/V*V^2 = Z*V by field_simp]
  refine (mul_le_mul_of_nonneg_left hb (zero_le_one.trans
    (fare_one hQ hH.le (div_pos hZ hV').le))).trans ?_
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq ?_
  rw [←hc]
  ring

def mainTerm (C D N R S : ℝ) (k d : ℕ) :=
  (k:ℝ)^5*(C*S*(R*S+N/d)*(C+R*D))
def errorTerm (C D N R S : ℝ) (k : ℕ) :=
  (k:ℝ)^4 * (C^2*D*S*Real.sqrt (R*(R*S+N)))

lemma terms_le (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    mainTerm C D N R S k d + errorTerm C D N R S k ≤ prize C D N R S a k d := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  have ht : 0 ≤ theta := by norm_num [theta]
  unfold mainTerm errorTerm prize partTerm diagonal
  rw [mul_assoc ((k:ℝ)^5)]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (le_add_of_nonneg_right (by positivity : 0 ≤ a.natAbs*S*N*R)).trans ?_
    exact (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hd' ht)).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow ha ht))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma area_max (e : Params C D N R S a k) (d : ℕ) :
    wideArea N R S k d ≤ k*(R*S+N/d) := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  rw [wideArea,levelSize,mul_add,mul_assoc (k:ℝ)]
  exact max_le (le_add_of_nonneg_right (by positivity)) ((le_mul_of_one_le_left
    (by positivity) hk).trans (le_add_of_nonneg_left (by positivity)))

lemma main_pay (e : Params C D N R S a k) (d : ℕ) :
    D^2*R*(R*S)*dualSize C D S k*(wideArea N R S k d/levelSize R S k) ≤
    mainTerm C D N R S k d := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  calc
    _ = wideArea N R S k d *(C*S)*(R*D) := by
      unfold levelSize dualSize
      field_simp
    _ ≤ (k:ℝ)*(R*S+N/d)*(C*S)*(R*D) := by
      gcongr
      exact area_max e d
    _ = (k:ℝ)*(C*S*(R*S+N/d)*(R*D)) := by ring
    _ ≤ _ := by
      unfold mainTerm
      gcongr
      · exact le_self_pow₀ hk (by decide)
      exact le_add_of_nonneg_left hc.le

end MovingKloosterman
end

/-! ### MoveLong -/

/-! A uniform long-d estimate with no restrictions on the residues. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

variable {C D N R S H J Q U V Y Z : ℝ} {a : ℤ} {k d : ℕ}

lemma trace_root (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs) :
    Real.sqrt (traceSize C R S k * wideArea N R S k d) ≤
      k*S*C*Real.sqrt (R*(R*S+N)) := by
  obtain ⟨hc,hD,hn,hr,hs,ha,hk⟩ := e.basic
  have ht := (geom_sizes e).2.2.1
  have hh := (area_max e d).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (part_range hn hd).2) (Nat.cast_nonneg _))
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left hh ht.le).trans_eq ?_⟩
  unfold traceSize
  ring

lemma error_pay (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hD : C*S ≤ 32*(k:ℝ)^3*D) :
    D^2*R*(R*S)*dualSize C D S k *
        (dualSize C D S k * Real.sqrt (traceSize C R S k * wideArea N R S k d) /
          (levelSize R S k)^2) ≤ 32 * errorTerm C D N R S k := by
  obtain ⟨hc,hd',hn,hr,hs,ha,hk⟩ := e.basic
  have hk' := one_pos.trans_le hk
  calc
    _ = C^2*S * Real.sqrt (traceSize C R S k * wideArea N R S k d) := by
      unfold levelSize dualSize
      field_simp
    _ ≤ C^2*S * (k*S*C*Real.sqrt (R*(R*S+N))) :=
      mul_le_mul_of_nonneg_left (trace_root e hd) (by positivity)
    _ = C^2*S*k * Real.sqrt (R*(R*S+N)) * (C*S) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq ?_
      unfold errorTerm
      ring

lemma move_long (e : Params C D N R S a k) (hd : d ∈ partA N a.natAbs)
    (hD : C*S ≤ 32*(k:ℝ)^3*D)
    (ha : (a*d:ℤ).natAbs * wideArea N R S k d ≤ 4*C*D*R*S) :
    MoveFits C D N R S a k d := by
  obtain ⟨hc,hd',hn,hr,hs,_,hk⟩ := e.basic
  obtain ⟨hq,hH,hZ,_⟩ := geom_sizes e
  have hQ := one_pos.trans_le hq
  have hv := one_pos.trans_le (wide_one e d)
  have hf := area_fare hH hQ hZ
    (show levelSize R S k ≤ wideArea N R S k d from le_max_left ..) (N/d)
  have hp : 0 ≤ D^2*R*(R*S)*dualSize C D S k := by positivity
  have hz : 0 ≤ mainTerm C D N R S k d := by unfold mainTerm; positivity
  refine ⟨_,_,wide_move e hd ha,?_⟩
  rw [planeCost,div_mul_cancel₀ _ hv.ne',div_self hZ.ne',mul_one]
  refine (mul_le_mul_of_nonneg_left hf hp).trans ?_
  linarith only [main_pay e d,error_pay e hd hD,terms_le e hd,hz]

theorem long_progressions : Claim (fun C D N _ S a k =>
    C*S ≤ 32*(k:ℝ)^3*D ∧ (a.natAbs:ℝ)*k*N ≤ 4*C*D) := by
  apply claim_of_blocks
  apply move_blocks.restrict
  intro C D N R S a k d e hd hp
  exact move_long e hd hp.1 (wide_cond e hd hp.2)

end MovingKloosterman
end

/-! ### BendSheet -/

/-! Turning both varying frequencies into one argument of the Kloosterman sum. -/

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

def bend (r s d : ℕ) (σ : ℤ) (z : ℝ) (i : ℕ × ℕ) (x : ℝ) :=
  p.amplitude r s (i.2*d) z x * MovingPlane.osc (p.phase s (σ*i.1) z * x⁻¹)

def curveCost (W : ℕ → ℝ) (E : ℝ) := 4*smoothCost W*(Sep.growth 1024*(15*E)^2)

lemma bend_cost (η : ℝ) : 0 ≤ curveCost p.W (p.box.X^η) := by
  have h₁ := p.smoothPos
  have h₂ := zero_lt_one.trans_le (Sep.growth_one (by norm_num : (0:ℝ) ≤ 1024))
  unfold curveCost
  positivity

lemma polarity {a : ℤ} (ha : a ≠ 0) : |a.sign| = 1 := by
  rcases lt_or_gt_of_ne ha with h|h
  · rw [Int.sign_eq_neg_one_of_neg h,abs_neg,abs_one]
  rw [Int.sign_eq_one_of_pos h,abs_one]

def sheet (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys) :
    Sheet where
  L := p.level hr hs
  t := p.res s
  σ := σ*(p.a*d:ℤ).sign
  sign := by rw [abs_mul,hσ,polarity (p.e.numerator (mem_filter.mp hd).1).1,one_mul]
  A := p.mult d
  ha := p.mult_pos hd
  Y := s*p.C
  hy := mul_pos (p.sp.trans (band_range p.sp hs).1) p.cp
  M := p.box.window η
  N := p.N/d
  mp := p.box.window_pos η
  np := div_pos p.np (Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1)
  I := small (p.box.window η)
  J := partB p.N p.a.natAbs d
  im m hm := ⟨(mem_Icc.mp hm).1,(Nat.cast_le.mpr (mem_Icc.mp hm).2).trans
    (Nat.floor_le (p.box.window_pos η).le)⟩
  jn n hn := ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans
      (Nat.floor_le (div_nonneg p.np.le (Nat.cast_nonneg _)))⟩
  b n := ‖b n‖
  a i := spin (p.y s) (σ*i.1)*b i.2
  coef _ _ _ _ := by rw [norm_mul,spin_norm,one_mul]
  g := p.bend r s d σ z
  C := curveCost p.W (p.box.X^η)
  nn := p.bend_cost _
  meas _ := ((p.amp_x ..).measurable.mul (by unfold MovingPlane.osc; fun_prop))
  smooth m hm n _ := by
    have h := (Sep.reciprocal.scale (p.phase_le hs hz hσ hm)).wave
    have h' := Sep.growth_le (by norm_num : (0:ℝ) ≤ 1024)
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 15) (Real.one_le_rpow p.box.hX hη.le))
    exact (p.amp_twice ..).product (h.widen h')
  support m _ n _ x hx := by simp [bend,p.amp_supp r s (n*d) z x hx]


end MovingKloosterman.Trial
end

/-! ### BendIdentity -/

/-! Transfer of the sign, the phase and the common divisor into the folded product. -/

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


lemma signed_red {q m : ℕ} (hq : 0 < q) (hr : r.Coprime q) (hσ : |σ| = 1) (a : ℤ) :
    red r q (σ*m) a = red r q m (σ*a) := by
  have hd : den q (σ*m) a = den q m (σ*a) := by
    simp only [den,Int.natAbs_mul,sig_abs hσ,one_mul]
  rw [selberg hq hr,selberg hq hr (m:ℤ),←hd]
  refine sum_congr rfl fun d h => ?_
  obtain ⟨_,hh,ha⟩ := (mem_den hq).mp h
  have hm : d ∣ m := by
    rw [Int.natCast_dvd, Int.natAbs_mul,sig_abs hσ,one_mul,Int.natAbs_natCast] at hh
    exact hh
  rw [Int.mul_ediv_assoc _ (Int.natCast_dvd_natCast.mpr hm),Int.mul_ediv_assoc σ ha,
    mul_assoc,mul_left_comm σ]

lemma sheet_eq (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys) :
    p.transform η σ b d r s z = (p.sheet hr hs hη hσ hd b hz).total := by
  rw [Sheet.total]
  dsimp only [sheet]
  rw [p.sum_indices hr hs,Finset.sum_comm (s:=p.validC r s)]
  refine sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm (s:=p.validC r s)]
  refine sum_congr rfl fun n _ => sum_congr rfl fun c hc => ?_
  obtain ⟨hh,_⟩ := Level.mem_indices.mp ((p.sc_equiv hr hs).mp hc)
  have he : σ * (p.a*d:ℤ).sign * (p.mult d:ℤ) * n = σ*(p.a*d*n) := by
    rw [mult,mul_assoc σ,Int.sign_mul_natAbs,mul_assoc σ]
  change _ = _ * red (p.k*r) (s*c) m _
  rw [he,←signed_red hh.1 hh.2.1 hσ,summand,red,mul_div_assoc]
  rfl

lemma sheet_fee (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys)
    (hu : 0 < U) (hv : 0 < V) :
    (p.sheet hr hs hη hσ hd b hz).fee (U/p.expand η) V ≤
      gfac (p.mult d) (p.modulus r s) *
        ((1 + Real.sqrt U/levelSize p.R p.S p.k)*(1+V/levelSize p.R p.S p.k)) := by
  have hq := p.level_pos
  have hq' := p.level_lower hr hs
  let G := gfac (p.mult d) (p.modulus r s)
  have hG : 1 ≤ G := by
    unfold G gfac
    exact_mod_cast Nat.gcd_pos_of_pos_left _ (p.mult_pos hd)
  have hG' : 0 < G := one_pos.trans_le hG
  have h₁ : Real.sqrt (G*(U/p.expand η)) ≤ G*Real.sqrt U := by
    rw [Real.sqrt_mul hG'.le]
    exact mul_le_mul ((Real.sqrt_le_iff).mpr ⟨hG'.le,le_self_pow₀ hG (by decide)⟩)
      (Real.sqrt_le_sqrt (div_le_self hu.le (p.expand_one hη))) (by positivity) hG'.le
  change (1 + Real.sqrt (gfac (p.modulus r s) (p.mult d)*(U/p.expand η))/p.modulus r s) *
      (1+V/p.modulus r s) ≤ _
  have he : gfac (p.modulus r s) (p.mult d) = G := by unfold G gfac; rw [Nat.gcd_comm]
  rw [he,←mul_assoc (gfac (p.mult d) (p.modulus r s)), mul_add (gfac (p.mult d) (p.modulus r s)),mul_one,←mul_div_assoc (gfac (p.mult d) (p.modulus r s)) (Real.sqrt U)]
  exact mul_le_mul (add_le_add hG (div_le_div₀ (by positivity) h₁ hq hq'))
    (add_le_add le_rfl (div_le_div₀ hv.le (le_refl V) hq hq')) (by positivity) (by positivity)


end MovingKloosterman.Trial
end

/-! ### BendCaps -/

/-! Feasible scales when the multiplier stands alone. -/

noncomputable section
namespace MovingKloosterman
open Finset
open scoped Classical

structure FoldCaps (C D N R S : ℝ) (a : ℤ) (k d : ℕ) (U V : ℝ) : Prop where
  up : 0 < U
  vp : 0 < V
  ux : U ≤ (scale C D N R S a k)^2
  vx : V ≤ (scale C D N R S a k)^2
  prod : U*V ≤ 4*traceSize C R S k
  left : (a*d:ℤ).natAbs*V ≤ 4*traceSize C R S k
  right : dualSize C D S k*(N/d)*U ≤ 4*traceSize C R S k

def jointFare (Q U V : ℝ) := (1+Real.sqrt U/Q)*(1+V/Q)

def foldCost (C D R S : ℝ) (k : ℕ) (U V : ℝ) :=
  D^2*R*(R*S)*dualSize C D S k * (traceSize C R S k/(U*V)) *
    jointFare (levelSize R S k) U V

def FoldFits (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ∃ U V, FoldCaps C D N R S a k d U V ∧
    foldCost C D R S k U V ≤ 64 * prize C D N R S a k d

namespace Trial
open WattSum MovingPlane
variable (p : Trial) {n r s c d : ℕ} {η T U V z : ℝ} {σ : ℤ}

def room := 4*(6*p.box.X^3)
lemma room_large : p.large ≤ p.room := by
  have hu : p.box.X^2 ≤ p.box.X^3 := pow_le_pow_right₀ p.box.hX (by decide)
  unfold large room
  linarith only [hu, sq_nonneg p.box.X]

lemma fits_sheet (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η) (hη' : η ≤ 1)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (b : ℕ → ℂ) (hz : z ∈ ys)
    (h : FoldCaps p.C p.D p.N p.R p.S p.a p.k d U V) :
    (p.sheet hr hs hη hσ hd b hz).Fit (U/p.expand η) V p.room := by
  have h₀ := p.expand_one hη
  have he := zero_lt_one.trans_le h₀
  have hu := div_le_self h.up.le h₀
  have ht := mul_le_mul_of_nonneg_left (p.height_range hr hs).1 (by norm_num : (0:ℝ) ≤ 4)
  have hl := p.large_enough.trans p.room_large
  have hX := p.box.hX
  have hn : p.N/d ≤ p.box.X := (part_range p.np hd).2.trans
    ((geom_sizes p.e).2.2.2.2.1.trans_eq p.box_X.symm)
  have hm := p.box.window_upper hη'
  have ds : (0:ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
  have hwin : p.box.window η ≤ p.room := by
    unfold room
    linarith only [hm,pow_le_pow_right₀ hX (by decide : 2 ≤ 3),sq_nonneg p.box.X]
  have hy : (p.sheet hr hs hη hσ hd b hz).Z^2 = p.height r s := p.level_height hr hs
  refine ⟨div_pos h.up he,h.vp,?_,?_,?_,?_,?_,?_,(p.mult_le hd).trans p.room_large,?_,?_,?_,hwin⟩
  · rw [hy]
    exact (mul_le_mul_of_nonneg_right hu h.vp.le).trans (h.prod.trans ht)
  · rw [hy]
    exact h.left.trans ht
  · rw [hy]
    change p.box.window η*(p.N/d)*(U/p.expand η) ≤ _
    rw [p.expanded,show p.expand η*dualSize p.C p.D p.S p.k*(p.N/d)*(U/p.expand η)=
      dualSize p.C p.D p.S p.k*(p.N/d)*U by field_simp]
    exact h.right.trans ht
  · linarith only [hX,hl]
  · refine le_trans ?_ p.room_large
    unfold large
    rw [p.box_X]
    exact mul_le_mul_of_nonneg_left (hu.trans h.ux) (by norm_num)
  · refine le_trans ?_ p.room_large
    unfold large
    rw [p.box_X]
    exact mul_le_mul_of_nonneg_left h.vx (by norm_num)
  · change p.box.window η*(p.N/d) ≤ p.room
    have hp' := p.box.xp
    have hip := p.np
    refine (mul_le_mul hm hn (by positivity) (by positivity)).trans ?_
    unfold room
    linarith only [pow_nonneg hp'.le 3]
  · change (p.mult d:ℝ)*(p.N/d) ≤ p.room
    rw [mult,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ ds.ne']
    exact p.e.scale_lower.2.2.trans (by rw [←p.box_X]; exact hl)
  · have hs' : p.S ≤ p.box.X := (le_mul_of_one_le_left p.sp.le p.kp).trans
      ((le_mul_of_one_le_right (mul_nonneg p.kpos.le p.sp.le) p.e.hc).trans p.box.sc_le_X)
    change (s:ℝ) ≤ p.room
    linarith only [hl,hX,(band_range p.sp hs).2,hs']

end Trial


end MovingKloosterman
end

/-! ### LaneLevels -/

/-! Product levels occur with at most their divisor multiplicity. -/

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


lemma rs_pos : 0 < p.R*p.S := mul_pos p.rp p.sp

lemma rs_one : 1 ≤ p.R*p.S := one_le_mul_of_one_le_of_one_le p.e.hr p.e.hs

lemma rs_X : p.R*p.S ≤ p.box.X := by
  refine le_trans ?_ p.box.Q_le_X
  change p.R*p.S ≤ p.R*(p.k*p.S)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left p.sp.le p.kp) p.rp.le

lemma k_X : (p.k:ℝ) ≤ p.box.X := by
  refine le_trans ?_ p.box.Q_le_X
  change _ ≤ p.R*(p.k*p.S)
  rw [mul_left_comm]
  exact le_mul_of_one_le_right p.kpos.le p.rs_one

lemma X_room : 8*p.box.X ≤ p.room := by
  unfold room
  linarith only [le_self_pow₀ p.box.hX (by decide : (3:ℕ) ≠ 0),p.box.xp]

lemma fit_room : p.box.X ≤ p.room := by linarith only [p.X_room,p.box.xp]

lemma room_two : 2 ≤ p.room := by linarith only [p.X_room,p.box.hX]

lemma win_room (he : η ≤ 1) : p.box.window η ≤ p.room := by
  unfold room
  linarith only [p.box.window_upper he,pow_le_pow_right₀ p.box.hX
    (by decide : 2 ≤ 3),sq_nonneg p.box.X]

lemma rs_span (hr : r ∈ band p.R) (hs : s ∈ band p.S) : r*s ∈ span (p.R*p.S) := by
  obtain ⟨hl,hu⟩ := band_range p.rp hr
  obtain ⟨hl',hu'⟩ := band_range p.sp hs
  have h₁ := p.rp
  have h₂ := p.sp
  refine span_iff.mpr ⟨Nat.mul_pos (mem_Icc.mp (band_sub _ hr)).1
    (mem_Icc.mp (band_sub _ hs)).1,?_⟩
  rw [Nat.cast_mul]
  exact ⟨mul_le_mul hl.le hl'.le (by positivity) (by positivity),
    (mul_le_mul hu hu' (by positivity) (by positivity)).trans
      (by linarith only [p.rs_pos])⟩

lemma fiber {q : ℕ} (hq : 0 < q) :
    (((band p.R) ×ˢ (band p.S)).filter (fun x => x.1*x.2 = q)).card ≤ q.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    have hx' := (mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨⟨x.2,hx'.symm⟩,hq.ne'⟩
  intro x hx y hy he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hp : 0 < x.1 := (mem_Icc.mp (band_sub _ (mem_product.mp (mem_filter.mp hx).1).1)).1
  apply Prod.ext he
  exact Nat.eq_of_mul_eq_mul_left hp (hx'.trans (by rw [he]; exact hy'.symm))

lemma rs_sum (ht : WattEnergy.Allowance p.room T) {f : ℕ → ℝ} (hf : ∀ u, 0 ≤ f u) :
    ∑ r ∈ band p.R, ∑ s ∈ band p.S, f (r*s) ≤ T*∑ u ∈ span (p.R*p.S), f u := by
  rw [←sum_product (f:=fun x => f (x.1*x.2)),←sum_fiberwise_of_maps_to'
    (g:=fun x : ℕ × ℕ => x.1*x.2) (t:=span (p.R*p.S))
    (fun _ hx => p.rs_span (mem_product.mp hx).1 (mem_product.mp hx).2),mul_sum]
  refine sum_le_sum fun u hu => ?_
  rw [sum_const,nsmul_eq_mul]
  obtain ⟨hv,_,hh⟩ := span_iff.mp hu
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (p.fiber hv)).trans
    (ht.divisors u hv (hh.trans ((mul_le_mul_of_nonneg_left p.rs_X
      (by norm_num : (0:ℝ) ≤ 8)).trans p.X_room)))) (hf _)


end MovingKloosterman.Trial
end

/-! ### LaneMoved -/

/-! The shifted interval is a line with a rational twist in the geometric level average. -/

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


def angle (s e : ℕ) (σ : ℤ) := ((σ:ZMod p.k)*e*p.y s).val

lemma coefficient (l : Line) (hk : l.k = p.k) (s e : ℕ) (σ : ℤ) (m : ℕ) :
    l.coeff (Line.simple (p.angle s e σ)) m = spin (p.y s) (σ*(↑(e*m:ℕ):ℤ)) := by
  simp only [Line.coeff,Line.tilt,Line.simple,Int.cast_natCast,zero_div,add_zero,hk]
  have hr : (p.angle s e σ:ℝ)/p.k*m = (↑(↑(p.angle s e σ*m:ℕ):ℤ):ℝ)/p.k := by
    push_cast; ring
  rw [hr,MovingPlane.osc_mod,spin]
  push_cast
  rw [angle,ZMod.natCast_zmod_val]
  congr 1
  ring

def kind (η : ℝ) (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (he : e ∣ p.mult d) (hm : 1 ≤ p.box.window η/e) : Line where
  k := p.k
  σ := p.multiplier d e σ
  M := p.box.window η/e
  kp := p.e.hk
  nz := by
    apply Int.natAbs_pos.mp
    rw [multiplier,Int.natAbs_mul,sig_abs hσ,mul_one,
      Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr he),Int.natAbs_natCast]
    exact Nat.div_pos (Nat.le_of_dvd (p.mult_pos hd) he)
      (Nat.pos_of_dvd_of_pos he (p.mult_pos hd))
  one := hm

lemma kind_A (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (he : e ∣ p.mult d) (hm : 1 ≤ p.box.window η/e) :
    (p.kind η hσ hd he hm).A = p.mult d/e := by
  change (p.multiplier d e σ).natAbs = _
  rw [multiplier,Int.natAbs_mul,sig_abs hσ,mul_one,
    Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr he),Int.natAbs_natCast]
  rfl

lemma moved_line (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (hE : e ∣ p.mult d) (hm : 1 ≤ p.box.window η/e) (he : e ∈ p.pieces d r)
    (w : Windows U V Z) {L : Strip} (hL : w.left = L) (hh : 2*L.W ≤ L.P) (s : ℕ) :
    p.movedLeft w s η hσ hd he =
      (p.kind η hσ hd hE hm).edge (Line.simple (p.angle s e σ)) L hh := by
  subst L
  have heq := funext (p.coefficient (p.kind η hσ hd hE hm) rfl s e σ)
  rw [Line.edge,heq]
  rfl

lemma scale_link (hr : r ∈ band p.R) (hs : s ∈ band p.S) (l : Line) (h : l.k = p.k)
    (e : ℕ) : (l.stage (r*reduced s e)).straight = (lower (p.level hr hs) e).straight := by
  have h₁ := (mem_Icc.mp (band_sub _ hr)).1
  have h₂ := (mem_Icc.mp (band_sub _ hs)).1
  exact l.link (Nat.mul_pos h₁ (reduced_pos h₂ _)) h
    (by rw [h,←mul_assoc]; rfl)


end MovingKloosterman.Trial
end

/-! ### LaneSupply -/

/-! The bounded-sum constants under all reduced moduli for one divisor of the shift. -/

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


def ledger (η G b U : ℝ) := Line.share p.k G (p.R*p.S) (p.box.window η) b U

lemma ledger_nn (η U : ℝ) (hg : 0 ≤ G) (hb : 1 ≤ b) : 0 ≤ p.ledger η G b U :=
  Line.share_nn p.k U hg p.rs_pos.le (p.box.window_pos η).le (zero_le_one.trans hb)

def Fund (η : ℝ) (σ : ℤ) (d e : ℕ) (U : ℝ) (z : ℕ → ℝ) :=
  ∀ r (hr : r ∈ band p.R) s (hs : s ∈ band p.S) (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs)
    (he : e ∈ p.pieces d r), 1 ≤ p.box.window η/e →
    ∀ {V Z : ℝ} (w : Windows (U/(e:ℝ)^2) V Z) (hu : 0 < U/(e:ℝ)^2),
      w.left = anchor hu →
        Rate (p.movedLeft w s η hσ hd he) (lower (p.level hr hs) e) (z (r*s))

lemma moveRate {i : Edge} {H L : Level} {P : ℝ}
    (h : H.straight = L.straight) (hr : Rate i H P) : Rate i L P := by
  have he (ξ : Space) : power i false (left ξ) i.U.cover H =
      power i false (left ξ) i.U.cover L :=
    (Smooth.exchange_power h le_rfl le_rfl 0 _).trans
      (Smooth.exchange_power rfl le_rfl le_rfl (0 : ZMod L.k) _).symm
  unfold Rate at hr
  simp_rw [he] at hr
  exact hr

lemma funded (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (hE : e ∈ (p.mult d).divisors)
    (hu : 0 < U) (hU : U ≤ p.box.X^2)
    (hb : 1 ≤ b) (hb' : (p.mult d:ℝ) ≤ dualSize p.C p.D p.S p.k*b^2)
    (hg : 0 < G) (hl : Line.Supply p.room G) :
    ∃ z : ℕ → ℝ, (∀ u, 0 ≤ z u) ∧ (∑ u ∈ span (p.R*p.S), z u ≤
      e.divisors.card * p.ledger η G b U) ∧ p.Fund η σ d e U z := by
  by_cases hm : 1 ≤ p.box.window η/e
  swap
  · refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · rw [sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (p.ledger_nn η U hg.le hb)
    exact fun _ _ _ _ _ _ _ hx => False.elim (hm hx)
  have hdv := Nat.dvd_of_mem_divisors hE
  let l := p.kind η hσ hd hdv hm
  have he : 1 ≤ (e:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hE
  have he' := one_pos.trans_le he
  have h₀ : 0 < U/(e:ℝ)^2 := by positivity
  have h₁ := div_le_self hu.le (one_le_pow₀ he (n:=2))
  have h₂ : l.M ≤ p.box.window η := div_le_self (p.box.window_pos η).le he
  have h₃ : l.A = p.mult d/e := p.kind_A hσ hd hdv hm
  have h₄ : (l.A:ℝ) ≤ p.room := by
    rw [h₃]
    exact (Nat.cast_le.mpr (Nat.div_le_self ..)).trans ((p.mult_le hd).trans p.room_large)
  have h₅ : (l.A:ℝ) ≤ l.M*b^2 := by
    rw [h₃,Nat.cast_div hdv he'.ne']
    change _ ≤ p.box.window η / e * b^2
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (hb'.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) he'.le
    exact (le_mul_of_one_le_left p.dual_pos.le (p.expand_one hη)).trans_eq (p.expanded _).symm
  obtain ⟨z,hz,hz',hh⟩ := hl.broad (l:=l) hg (p.k_X.trans p.fit_room) h₄
    (h₂.trans (p.win_room hη')) p.rs_pos (p.rs_X.trans p.fit_room)
    h₀ (h₁.trans (hU.trans (pow_le_pow_left₀ p.box.xp.le p.fit_room 2))) hb h₅ e h₂ h₁
  refine ⟨z,hz,hz',?_⟩
  intro r hr s hs hσ' hd' hE' _ V Z w hu' hw
  have hh' : s.gcd e ∈ e.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,(Nat.pos_of_mem_divisors hE).ne'⟩
  rw [p.moved_line hσ' hd' hdv hm hE' w hw (anchor_half _) s]
  exact moveRate (p.scale_link hr hs l rfl e)
    (hh _ (p.rs_span hr hs) _ hh' (r*reduced s e) (by rw [mul_left_comm,reduced_mul])
      (p.angle s e σ) (ZMod.val_lt _))


end MovingKloosterman.Trial
end

/-! ### LaneFund -/

/-! A common per-level estimate, valid simultaneously for every term of the divisor expansion. -/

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


def Deposits (η : ℝ) (σ : ℤ) (d : ℕ) (U : ℝ) (w : ℕ → ℝ) :=
  ∀ e ∈ (p.mult d).divisors, p.Fund η σ d e U w

lemma restriction (ht : WattEnergy.Allowance p.room T) : WattEnergy.Allowance p.large T :=
  ⟨ht.one,fun _ hn hx => ht.divisors _ hn (hx.trans p.room_large),
    fun _ hn hx => ht.logarithms _ hn (hx.trans p.room_large)⟩

theorem all_pieces (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs)
    (hu : 0 < U) (hU : U ≤ p.box.X^2)
    (hb : 1 ≤ b) (hb' : (p.mult d:ℝ) ≤ dualSize p.C p.D p.S p.k*b^2)
    (hg : 0 < G) (hl : Line.Supply p.room G) (ht : WattEnergy.Allowance p.room T) :
    ∃ z : ℕ → ℝ, (∀ u, 0 ≤ z u) ∧
      (∑ r ∈ band p.R, ∑ s ∈ band p.S, z (r*s) ≤ T^3*p.ledger η G b U) ∧
      p.Deposits η σ d U z := by
  have h (e : ℕ) (he : e ∈ (p.mult d).divisors) :=
    p.funded hη hη' hσ hd he hu hU hb hb' hg hl
  choose! z hz hs hf using h
  let f (u : ℕ) := ∑ e ∈ (p.mult d).divisors, z e u
  have hp (u : ℕ) : 0 ≤ f u := sum_nonneg fun e he => hz _ he _
  have hm := p.mult_tau hd (p.restriction ht)
  have hc := p.ledger_nn η U hg.le hb
  have ht' := ht.pos
  refine ⟨f,hp,(p.rs_sum ht hp).trans ?_,?_⟩
  · unfold f
    rw [sum_comm,show T^3 * p.ledger η G b U = T*(T*(T*p.ledger η G b U)) by ring]
    apply mul_le_mul_of_nonneg_left _ ht'.le
    refine (sum_le_sum (g:=fun _ => T*p.ledger η G b U) (fun e he => (hs _ he).trans ?_)).trans ?_
    swap
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    apply mul_le_mul_of_nonneg_right _ hc
    exact ht.divisors _ (Nat.pos_of_mem_divisors he) ((Nat.cast_le.mpr
      (Nat.le_of_dvd (p.mult_pos hd) (Nat.dvd_of_mem_divisors he))).trans
        ((p.mult_le hd).trans p.room_large))
  intro e he r hr s hs hσ' hd' he' hm' V Z w hu' hw f' hf'
  have hp' : z e (r*s) ≤ f (r*s) := single_le_sum
    (f:=fun e => z e (r*s)) (fun e he => hz e he _) he
  exact (hf _ he r hr s hs hσ' hd' he' hm' w hu' hw f' hf').trans
    (mul_le_mul_of_nonneg_left hp' (mul_nonneg w.left.area_pos.le (zero_le_one.trans hm')))


end MovingKloosterman.Trial
end

/-! ### LanePiece -/

/-! Each divisor term is bounded by its allocated level cost. The empty intervals vanish exactly. -/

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


def taper (η T K : ℝ) := 11520*T^3*(K*(15*p.box.X^η)^18)^2

lemma taper_nn (η K : ℝ) (ht : WattEnergy.Allowance p.large T) :
    0 ≤ p.taper η T K := by have := ht.pos; unfold taper; positivity

def priceLine (η T K U V : ℝ) (d : ℕ) :=
  (p.k*(2*p.R)) * (p.taper η T K*(8*traceSize p.C p.R p.S p.k/(U*(V/p.expand η))) *
    (p.box.window η) * fare (levelSize p.R p.S p.k) (p.N/d) V)

lemma priceLine_nn (hη : 0 < η) (ht : WattEnergy.Allowance p.large T) (K : ℝ)
    (hu : 0 < U) (hv : 0 < V) (d : ℕ) : 0 ≤ p.priceLine η T K U V d := by
  have h₁ := one_pos.trans_le (p.expand_one hη)
  have h₂ := p.rp
  have h₃ := p.trace_pos
  have h₄ := p.taper_nn η K ht
  have h₅ := p.box.window_pos η
  have h₆ := one_pos.trans_le (fare_one p.level_pos (div_nonneg p.np.le (Nat.cast_nonneg d)) hv.le)
  unfold priceLine
  positivity

variable {F : ℕ → ℝ}
set_option maxHeartbeats 600000 in
theorem on_piece (hr : r ∈ band p.R) (hs : s ∈ band p.S) (hη : 0 < η)
    (hσ : |σ| = 1) (hd : d ∈ partA p.N p.a.natAbs) (he : e ∈ p.pieces d r)
    (v : ℕ → ℂ) (hz : z ∈ ys) (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (ht : WattEnergy.Allowance p.large T) (hk : 0 < K) (hK : Decays p.W K)
    (hn : 0 ≤ F (r*s)) (hf : p.Deposits η σ d U F) :
    ‖p.pieceSum η σ v d hr hs z e‖^2 ≤
      p.priceLine η T K U V d * F (r*s) * p.norm2 d v := by
  let L := lower (p.level hr hs) e
  let Y : ℝ := s*p.C/e
  have hp := divisors_pos he
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr hp
  have hy : 0 < Y := div_pos (mul_pos (p.sp.trans (band_range p.sp hs).1) p.cp) he'
  obtain ⟨w'⟩ := p.get_windows hr hs hη h hp
  obtain ⟨w,hu',hw⟩ := pin w'
  let i := p.movedLeft w s η hσ hd he
  let j := p.movedRight w hd v
  have hu : i.U.area = U/(e:ℝ)^2 := w.one
  have hv : j.U.area = V/p.expand η := w.two
  have hm : Match i j (Y*L.root) := p.new_match hr hs hη hσ hd he h w v
  have hj : j.Fits p.large := (p.new_fits s hη hσ hd he h w v).2
  rw [p.piece_eq w hr hs hη hσ hd he v hz]
  by_cases hM : 1 ≤ p.box.window η/e
  swap
  · have hem : small (p.box.window η/e) = ∅ := eq_empty_of_forall_notMem fun m h₀ =>
      hM ((by exact_mod_cast (mem_block.mp h₀).1 : (1:ℝ) ≤ m).trans (mem_block.mp h₀).2)
    have h₀ := p.priceLine_nn hη ht K h.up h.vp d
    have h₁ : 0 ≤ p.norm2 d v := sum_nonneg fun _ _ => sq_nonneg _
    simp only [MovingPlane.Weight.arithmetic,movedLeft,hem,sum_empty,sum_const_zero,norm_zero,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg (mul_nonneg h₀ hn) h₁
  have hg : Rate i L (F (r*s)) := hf _ (Nat.mem_divisors.mpr ⟨(p.piece_range hd he).2.1,
    (p.mult_pos hd).ne'⟩) r hr s hs hσ hd he hM w hu' hw
  have hh := (p.smoothMoved w hs hη hσ hd he v hz).arithmetic (H:=L) (L:=L)
    rfl hg hy hm ((e:ZMod p.k)⁻¹*p.res s) ht hj hk hK
  refine hh.trans ?_
  change (L.r:ℝ)*(p.taper η T K*(p.newScale hr hs e^2/(i.U.area*j.U.area))*
      (p.box.window η/e*j.energy)*(F (r*s)*j.cost L)) ≤ _
  rw [hu,hv,scale_ratio he' (p.newScale_sq hr hs e)]
  have h₀ := p.taper_nn η K ht
  have h₁ := h.up
  have h₂ := div_pos h.vp (one_pos.trans_le (p.expand_one hη))
  have h₃ := p.box.window_pos η
  have h₄ := j.energy_nn
  have h₅ := j.cost_pos L
  have h₆ := p.trace_pos
  have h₇ := p.rp
  have h₈ : j.cost L ≤ e * fare (levelSize p.R p.S p.k) (p.N/d) V := by
    rw [price_eq,hv]
    exact p.price_moved_right hη hr hs hp h.vp d
  have h₉ : (L.r:ℝ) ≤ p.k * (2*p.R) := by
    change (↑(p.k*r:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (band_range p.rp hr).2 (Nat.cast_nonneg _)
  calc
    _ ≤ (p.k*(2*p.R))*(p.taper η T K*(8*traceSize p.C p.R p.S p.k/(U*(V/p.expand η)))*
      (p.box.window η/e*j.energy)*(F (r*s)*
        (e*fare (levelSize p.R p.S p.k) (p.N/d) V))) := by
          have hf' := (p.height_range hr hs).2
          have hvv := p.trace_pos.trans_le (p.height_range hr hs).1
          gcongr
    _ = _ := by
      rw [priceLine,show j.energy = p.norm2 d v from rfl]
      field_simp


end MovingKloosterman.Trial
end

/-! ### LaneRows -/

/-! The reduced intervals, discriminated by level, give a bound on the complete nonzero transform. -/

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


theorem all_rows (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (hb : 1 ≤ b) (hb' : (p.mult d:ℝ) ≤ dualSize p.C p.D p.S p.k*b^2)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 0 < G) (hl : Line.Supply p.room G) :
    p.totalMass d (p.side η σ) ≤
      4*(p.D/p.k)^2 * (T^2*p.priceLine η T K U V d) * (T^3*p.ledger η G b U) := by
  have hX := h.ux
  rw [←p.box_X] at hX
  obtain ⟨F,hF,hsum,hf⟩ := p.all_pieces hη hη' hσ hd h.up hX hb hb' hg hl ht
  have ht' := p.restriction ht
  have hp := p.priceLine_nn hη ht' K h.up h.vp d
  rw [p.rows_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  simp only [mul_sum]
  refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
  rw [mul_assoc (4*_)]
  have hf' := hF (r*s)
  refine p.row_bound hs (by positivity) ?_
  intro v z hz
  have hn : 0 ≤ p.norm2 d v := sum_nonneg fun _ _ => sq_nonneg _
  rw [p.shift hr hs η hσ hd v z,mul_assoc (T^2),mul_assoc (T^2)]
  exact divisor_sum _ _ (p.pieces_card hd r ht') (by positivity) (fun _ he =>
    p.on_piece hr hs hη hσ hd he v hz h ht' hk hK hf' hf)


end MovingKloosterman.Trial
end

/-! ### LanePrice -/

/-! Cost after summing the interval estimate in the original parameters of the task. -/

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


def avgCost (C D N R S : ℝ) (k d : ℕ) (b U V : ℝ) :=
  (k:ℝ)^2 * D^2 * R * dualSize C D S k * (traceSize C R S k/(U*V)) *
    (R*S + dualSize C D S k + b*Real.sqrt U) * fare (levelSize R S k) (N/d) V

def AvgFits (C D N R S : ℝ) (a : ℤ) (k d : ℕ) :=
  ∃ b U V, MoveCaps C D N R S a k d U V ∧ 1 ≤ b ∧
    ((a*d:ℤ).natAbs:ℝ) ≤ dualSize C D S k*b^2 ∧
    avgCost C D N R S k d b U V ≤ 256 * prize C D N R S a k d

def avgFactor (K : ℝ) := 4*2*11520*8*2*6^3*(K*15^18*fadeCost)^2

lemma avg_nonneg (K : ℝ) : 0 ≤ avgFactor K := by unfold avgFactor; positivity

namespace Trial
variable (p : Trial)

lemma ledger_le (hη : 0 < η) (hg : 0 < G) (hb : 1 ≤ b) (U : ℝ) :
    p.ledger η G b U ≤ p.k*(2*fadeCost^2*(G*p.k^2*
      (p.expand η*(p.R*p.S + dualSize p.C p.D p.S p.k + b*Real.sqrt U)))) := by
  rw [ledger,Line.share,p.expanded,mul_add (p.expand η),mul_add (p.expand η)]
  have hp := p.rs_pos
  have he := p.expand_one hη
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (le_mul_of_one_le_left hp.le he) le_rfl)
      (le_mul_of_one_le_left (by positivity) he)) (by positivity)) (by positivity)) (Nat.cast_nonneg _)

set_option maxHeartbeats 650000 in
theorem avg_bound (hη : 0 < η) (hη' : η ≤ 1) (hσ : |σ| = 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : MoveCaps p.C p.D p.N p.R p.S p.a p.k d U V)
    (hb : 1 ≤ b) (hb' : (p.mult d:ℝ) ≤ dualSize p.C p.D p.S p.k*b^2)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 0 < G) (hl : Line.Supply p.room G) :
    p.totalMass d (p.side η σ) ≤ avgFactor K * (T^8*G*(p.box.X^η)^39) *
      avgCost p.C p.D p.N p.R p.S p.k d b U V := by
  have ht' := ht.pos
  have hh := p.priceLine_nn hη (p.restriction ht) K h.up h.vp d
  refine (p.all_rows hη hη' hσ hd h hb hb' ht hk hK hg hl).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (p.ledger_le hη hg hb U)
      (pow_nonneg ht'.le 3)) (by positivity)).trans_eq ?_)
  have he : 8*traceSize p.C p.R p.S p.k/(U*(V/p.expand η)) =
      8*(traceSize p.C p.R p.S p.k/(U*V))*p.expand η := by
    rw [←mul_div_assoc,div_div_eq_mul_div]
    ring
  rw [priceLine,taper,avgCost,avgFactor,he,p.expanded]
  have hkp := p.kpos
  generalize dualSize p.C p.D p.S p.k = H
  generalize traceSize p.C p.R p.S p.k/(U*V) = Y
  generalize fare (levelSize p.R p.S p.k) (p.N/d) V = A
  unfold expand
  rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (div_eq_iff (pow_ne_zero 2 hkp.ne')).mpr
  ring

end Trial


end MovingKloosterman
end

/-! ### LaneFit -/

/-! The level-averaged cost controls the original sum, including zero frequency and both tails. -/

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


def mixC (W : ℕ → ℝ) (K η : ℝ) :=
  4*(128*(W 0)^2 + 2*(avgFactor K*256) + 4*(tailCost W η)^2) + 1

lemma mix_pos (W : ℕ → ℝ) (K η : ℝ) : 0 < mixC W K η := by
  have := avg_nonneg K
  unfold mixC
  positivity

theorem averaged_fit (hη : 0 < η) (hη' : η ≤ 1)
    (hd : d ∈ partA p.N p.a.natAbs) (h : AvgFits p.C p.D p.N p.R p.S p.a p.k d)
    (ht : WattEnergy.Allowance p.room T) (hk : 0 < K) (hK : Decays p.W K)
    (hg : 1 ≤ G) (hl : Line.Supply p.room G) :
    p.totalMass d p.original ≤ mixC p.W K η * (T^8*G*(p.box.X^η)^39) * p.budget d := by
  have hh := p.large_enough.trans p.room_large
  have hs : Allowance (4*p.box.X) T :=
    ⟨ht.one,fun _ h₁ h₂ => ht.divisors _ h₁ (h₂.trans hh),
      fun _ h₁ h₂ => ht.logarithms _ h₁ (h₂.trans hh)⟩
  obtain ⟨b,U,V,hc,hb,hb',h⟩ := h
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
    refine (p.avg_bound hη hη' hσ hd hc hb hb' ht hk hK (one_pos.trans_le hg) hl).trans ?_
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg hpn hp.le)).trans_eq ?_
    unfold budget
    ring
  refine (p.settle hη hs hd hz).trans (mul_le_mul_of_nonneg_right ?_ (prize_nn p.e d))
  unfold mixC
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (p.W 0)),hp,
    le_mul_of_one_le_right (sq_nonneg (tailCost p.W η)) h₂]


end MovingKloosterman.Trial
end
