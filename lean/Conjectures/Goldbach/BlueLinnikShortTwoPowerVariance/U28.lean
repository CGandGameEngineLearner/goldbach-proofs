import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U27
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger028 for the common LinnikFiveUnconditional environment.

/- JetWeight -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}

def rate (X k h : ℕ) [NeZero X] (y : ZMod X) := ‖symb (ray X k h) y‖^40

lemma rate_bounds (k h : ℕ) (y : ZMod X) :
    0 ≤ rate X k h y ∧ rate X k h y ≤ 1 :=
  ⟨by unfold rate;positivity,pow_le_one₀ (norm_nonneg _) (symb_bound _ _)⟩

lemma rate_cost (k h : ℕ) :
    Price (fun y => (rate X k h y:ℂ)) 1 := by
  have hp := Price.symbol (ray X k h)
  have he (y : ZMod X) : (rate X k h y:ℂ) =
      (symb (ray X k h) y * conj (symb (ray X k h) y))^20 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_pow,←pow_mul]
    rfl
  simp only [he]
  simpa only [mul_one,one_pow] using (hp.mul hp.conjugate).power 20

variable {A : ZMod X → ℝ}

lemma score_lower (W k h m : ℕ) (hp : ∀ y, 0 ≤ A y) (ha : 0 ≤ t)
    (G : ZMod X → ℝ) :
    t^m * score k h (cut X W A t) G ≤
    level (shell W (fun y => A y^m * rate X k h y)) G := by
  rw [score,cut,mul_sum,sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  next hv =>
    rw [shell,ite_eq_right hv.1,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hv.2.le _) (rate_bounds _ _ _).1)
      (sq_nonneg _)
  refine mul_nonneg ?_ (sq_nonneg _)
  unfold shell
  split
  · exact le_rfl
  exact mul_nonneg (pow_nonneg (hp _) _) (rate_bounds _ _ _).1


end
end Linnik2.Orbit.Binary

end

/- JetRate -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}

variable {A : ZMod X → ℝ}

lemma score_upper (W k h m : ℕ) (hp : ∀ y, 0 ≤ A y)
    (hu : ∀ y, A y ≤ 1) (ha : 0 ≤ t) (G : ZMod X → ℝ) :
    level (shell W (fun y => A y^m * rate X k h y)) G ≤
      t^m * size G + score k h (cut X W A t) G := by
  rw [parseval_size,score,cut,mul_sum,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  unfold shell
  by_cases he : (W:ZMod X)*y=0
  · rw [ite_eq_left he,zero_mul]
    split <;> positivity
  rw [ite_eq_right he]
  have hr := rate_bounds k h y
  by_cases hv : t < A y
  · rw [ite_eq_left (And.intro he hv)]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hr.1 (pow_le_one₀ (hp _) (hu _))) (sq_nonneg _)
  rw [ite_eq_right (fun hx => hv hx.2),add_zero]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (mul_le_of_le_one_right (pow_nonneg (hp y) _) hr.2).trans
    (pow_le_pow_left₀ (hp _) (le_of_not_gt hv) _)

lemma score_cost (ha : Price (fun y => (A y:ℂ)) C) (k h m : ℕ) :
    Price (fun y => ((A y^m * rate X k h y:ℝ):ℂ)) (C^m) := by
  simpa only [Complex.ofReal_mul,Complex.ofReal_pow,mul_one]
    using (ha.power m).mul (rate_cost k h)


end
end Linnik2.Orbit.Binary

end

/- JetSlide -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}

variable {A : ZMod X → ℝ}

theorem score_slide (ha : Price (fun y => (A y:ℂ)) C) (hp : ∀ y, 0 ≤ A y)
    (hu : ∀ y, A y ≤ 1) (W k h m : ℕ) (ht : 0 ≤ t) (hu' : 0 < u) (he : 0 ≤ ε)
    (hv : ∀ z, |pair (F-G) (follow z G)| ≤ ε) :
    score k h (cut X W A u) G ≤ (t/u)^m * size F +
      (score k h (cut X W A t) F + 4*C^m*ε)/u^m := by
  rw [div_pow,div_mul_eq_mul_div,←add_div,le_div_iff₀ (by positivity),mul_comm _ (u^m)]
  refine (score_lower W k h m hp hu'.le G).trans ((shell_price W (score_cost ha k h m)
    (fun y => mul_nonneg (pow_nonneg (hp y) _) (rate_bounds _ _ _).1) he hv).trans ?_)
  rw [←add_assoc]
  exact add_le_add_left (score_upper W k h m hp hu ht F) _


end
end Linnik2.Orbit.Binary

end

/- JetTest -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}

def Breach (X d b : ℕ) [NeZero X] (A : ZMod X → ℝ) (t : ℝ) :=
  ∃ f D, Predictor f ∧ Controlled f D ∧
    ∀ y, t < A y → premium*(steps d X)+D ≤ reward f (steps d X) (ang ((b:ZMod X)*y))

lemma Breach.le (hA : Breach X d b F t) (n : ℕ) :
    ∃ f D, Predictor f ∧ Controlled f D ∧
      cut X (wheel n.factorial) F t ⊆
        outer (wheel n.factorial) (rare X (steps d X) b f D) := by
  obtain ⟨f,D,hf,hc,hu⟩ := hA
  refine ⟨_,_,hf,hc,fun y hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hy).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu y h₂⟩,h₁⟩

lemma score_mono {S T : Finset (ZMod X)} (hi : S ⊆ T) (k h : ℕ) (F : ZMod X → ℝ) :
    score k h S F ≤ score k h T F :=
  sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)

lemma raw_breach [NeZero w] (o : Run s (p+1) l₀ η)
    (hd : 0 < d) (hb : 0 < b) (hk : 0 < k) (hh : 0 < h)
    (hw : w ∣ wheel k) (he : 0 < ε) (j a : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in o.models, ∀ A t, Breach x.modulus d b A t →
      score k h (cut x.modulus (wheel n.factorial) A t) (rawPrime j a l₀ x) ≤ ε := by
  filter_upwards [color_rare l₀ hd hk hh hb hw he] with n hn
  filter_upwards [o.space_tends.eventually hn,o.tends.eventually_ge_atTop n] with x hx hx'
  intro A t hA
  obtain ⟨f,D,hf,hc,hi⟩ := hA.le n
  have ht : wheel n.factorial ∣ x.modulus := (wheel_chain hx').trans (dvd_mul_right _ _)
  exact (score_mono hi k h _).trans ((shift_score ..).trans (hx ht f D hf hc))


end
end Linnik2.Orbit.Binary

end

/- JetProfile -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}

/-- Transfer any bounded multiplier separating the frequencies where a
binary predictor succeeds. Both multiplier and predictor may depend on the
sample, with a fixed price and gap. The output keeps the short-ray weight. -/
theorem profile_breach [NeZero w] (hy : Profile o j a Y) (hj : 0 < j) (ha : 0 < a)
    (hd : 0 < d) (hb : 0 < b) (hk : 0 < k) (hh : 0 < h) (hw : w ∣ wheel k)
    (ht : 0 ≤ t) (hu : t < u) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in o.models, ∀ A : x.Space → ℝ,
      (∀ y, 0 ≤ A y) → (∀ y, A y ≤ 1) → Price (fun y => (A y:ℂ)) C →
      Breach x.modulus d b A t →
      score k h (cut x.modulus (wheel n.factorial) A u) (Y x) ≤ ε := by
  obtain ⟨B,hB,hm⟩ := o.raw_moment hj ha (by decide : 2 ≤ 8)
  obtain ⟨m,δ,hδ,hs⟩ := slope ht hu hB he
  have hδ' : 0 < δ/C^m := by positivity
  filter_upwards [raw_breach o hd hb hk hh hw hδ j a] with n hn
  filter_upwards [hn,hm,test_flow hy hj ha _ hδ'] with x hx hv ht' A hn' hu' hp hr
  refine (score_slide hp hn' hu' (wheel n.factorial) k h m ht (ht.trans_lt hu) hδ'.le ht').trans ?_
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity : C^m ≠ 0)]
  exact hs _ _ hv (hx _ _ hr)


end
end Linnik2.Orbit.Binary

end

/- JetRemove -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}

variable {ι : Type} [Fintype ι] {v : ι → ℕ} {S : Finset (ZMod X)}

lemma score_charge (hv : ∀ y ∈ S, ∃ i, 1 ≤ R*rate X k (v i) y) (hr : 0 ≤ R)
    (F : ZMod X → ℝ) :
    energy S F ≤ R * ∑ i, score k (v i) S F := by
  unfold energy score
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨i,hi⟩ := hv y hy
  rw [mul_sum]
  apply le_trans _ (single_le_sum (f:=fun i =>
    R*(‖symb (ray X k (v i)) y‖^40 * ‖coeff F y‖^2))
    (fun _ _ => by positivity) (mem_univ i))
  rw [←mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) hi

theorem profile_exclusion [NeZero w] [Nonempty ι] (hy : Profile o j a Y) (hj : 0 < j)
    (ha : 0 < a) (hd : 0 < d) (hb : 0 < b) (hk : 0 < k) (hv : ∀ i, 0 < v i)
    (hw : w ∣ wheel k) (ht : 0 ≤ t) (hu : t < u) (hc : 0 < C) (hr : 0 < R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in o.models, ∀ A : x.Space → ℝ,
      (∀ y, 0 ≤ A y) → (∀ y, A y ≤ 1) → Price (fun y => (A y:ℂ)) C →
      Breach x.modulus d b A t →
      (∀ y, u < A y → ∃ i, 1 ≤ R*rate x.modulus k (v i) y) →
      energy (cut x.modulus (wheel n.factorial) A u) (Y x) ≤ ε := by
  have hι := Fintype.card_pos (α:=ι)
  have hδ : 0 < ε/(R*Fintype.card ι) := by positivity
  have h (i : ι) := profile_breach hy hj ha hd hb hk (hv i) hw ht hu hc hδ
  filter_upwards [eventually_all.mpr h] with n hn
  filter_upwards [eventually_all.mpr hn] with x hx A hp hu' hA hf hv'
  refine (score_charge (v:=v) (k:=k) (fun y hy => hv' y (mem_filter.mp hy).2.2)
    hr.le (Y x)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hx i A hp hu' hA hf) hr.le).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc,mul_div_cancel₀ _ (by positivity)]


end
end Linnik2.Orbit.Binary

end

/- RollDigit -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def chip (a : Fin d) (h : ℕ) (b : ℂ) (u : ℝ) (j : ℕ) (x : ℝ) :=
  if j % d = a.val then (b * phase (h*x)).re - u else 0

lemma chip_period (a : Fin d) (h : ℕ) (b : ℂ) (u : ℝ) (j : ℕ) :
    Periodic (chip a h b u j) 1 := by
  intro x
  have he : phase h = 1 := by simpa only [Int.cast_natCast] using Block.phase_int h
  simp only [chip,mul_add,mul_one,phase_add,he]

lemma chip_lip (a : Fin d) (h : ℕ) (b : ℂ) (u : ℝ) :
    Controlled (chip a h b u) (‖b‖*8*h) := by
  refine ⟨by positivity,?_⟩
  intro j x y
  by_cases he : j % d = a.val
  · simp only [chip,he,ite_true,sub_sub_sub_cancel_right,←Complex.sub_re,←mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,show (h:ℝ)*x=h*y+h*(x-y) by ring,phase_add,←mul_sub_one,
      norm_mul,norm_phase,one_mul]
    have hr := Block.phase_dist (h*(x-y)) 0
    rw [Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hr
    exact (mul_le_mul_of_nonneg_left hr (norm_nonneg b)).trans_eq (by ring)
  simp only [chip,ite_eq_right he,sub_zero,abs_zero]
  positivity

def book (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ) (c : ι → ℝ) (j : ℕ) (x : ℝ) :=
  ∑ i, chip (α i) (v i) (β i) (c i) j x

def speed (v : ι → ℕ) (β : ι → ℂ) := ∑ i, ‖β i‖*8*v i

lemma book_lip (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ) (c : ι → ℝ) :
    Controlled (book α v β c) (speed v β) := by
  refine ⟨sum_nonneg fun _ _ => by positivity,?_⟩
  intro j x y
  rw [book,book,speed,←sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (chip_lip _ _ _ _).2 j x y)


end
end Linnik2.Orbit.Binary

end

/- RollRow -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def Legal (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ) (c : ι → ℝ) :=
  ∀ i : Fin d, ∀ x, exp (book α v β c i.val x) + exp (book α v β c i.val (x+1/2)) ≤ 2

lemma Legal.predictor (h : Legal α v β c) (hd : 0 < d) : Predictor (book α v β c) := by
  refine ⟨fun j x => ?_,fun j x => ?_⟩
  · exact sum_congr rfl fun i _ => chip_period _ _ _ _ j x
  simpa only [book,chip,Nat.mod_mod] using h ⟨j % d,Nat.mod_lt _ hd⟩ x

lemma row_select (a : Fin d) (m : ℕ) (F : ℕ → ℝ) :
    (∑ j ∈ range (d*m), if j % d = a.val then F j else 0) =
      ∑ i ∈ range m, F (a.val+d*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,add_right_inj]
    refine Eq.trans (sum_congr (g:=fun j => if j=a.val then F (j+d*m) else 0)
      rfl fun j hj => ?_) ?_
    · rw [add_comm (d*m),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hj)]
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr a.isLt)]

lemma chip_reward (a : Fin d) (h : ℕ) (b : ℂ) (u : ℝ) (m : ℕ) (x : ℝ) :
    reward (chip a h b u) (d*m) x =
      ∑ i : Fin m, ((b*phase (h*(2^(a.val+d*i.val)*x))).re-u) := by
  unfold reward chip
  rw [row_select]
  exact (Fin.sum_univ_eq_sum_range _ m).symm


end
end Linnik2.Orbit.Binary

end

/- RollPhase -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def button (a : Fin d) (h : ℕ) := h * 2^a.val

def reading (d h : ℕ) (b : ℂ) (y : ZMod X) :=
  (b * conj (symb (ray X d h) y)).re

lemma read_phase (a : Fin d) (h : ℕ) (i : Fin (span d X)) (y : ZMod X) :
    phase (h*(2^(a.val+d*i.val)*ang (2*y))) =
      stdAddChar (y*ray X d (button a h) i) := by
  rw [←mul_assoc,←Nat.cast_ofNat (n:=2) (R:=ℝ),←Nat.cast_pow,←Nat.cast_mul,←char_mul]
  congr 1
  simp only [ray,button,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one]
  ring

lemma row_read [NeZero (span d X)] (a : Fin d) (h : ℕ) (b : ℂ) (y : ZMod X) :
    (span d X:ℝ) * reading d (button a h) b y =
      ∑ i : Fin (span d X), (b*stdAddChar (y*ray X d (button a h) i)).re := by
  have he : (span d X:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (span d X)
  rw [reading,←Complex.re_ofReal_mul,Complex.ofReal_natCast,←Complex.re_sum,←mul_sum]
  congr 1
  simp only [symb,map_div₀,map_sum,char_neg,starRingEnd_self_apply,Fintype.card_fin,
    map_natCast,mul_left_comm (span d X:ℂ) b,mul_div_cancel₀ _ he]

lemma read_chip [NeZero (span d X)] (a : Fin d) (h : ℕ) (b : ℂ) (u : ℝ) (y : ZMod X) :
    reward (chip a h b u) (steps d X) (ang (2*y)) =
      (span d X:ℝ) * (reading d (button a h) b y - u) := by
  rw [steps,chip_reward,mul_sub,row_read,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  simp only [read_phase]


end
end Linnik2.Orbit.Binary

end

/- RollMean -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def assay (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ) (y : ZMod X) :=
  ∑ i, reading d (button (α i) (v i)) (β i) y

def budget (β : ι → ℂ) := 1+∑ i, ‖β i‖

lemma budget_one (β : ι → ℂ) : 1 ≤ budget β := by
  unfold budget
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)

lemma budget_pos (β : ι → ℂ) : 0 < budget β := lt_of_lt_of_le zero_lt_one (budget_one _)

lemma book_reward [NeZero (span d X)] (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ)
    (c : ι → ℝ) (y : ZMod X) :
    reward (book α v β c) (steps d X) (ang (2*y)) =
      (span d X:ℝ) * (assay α v β y - ∑ i, c i) := by
  unfold reward book
  rw [sum_comm]
  rw [assay,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => read_chip _ _ _ _ _

lemma reading_bound (d h : ℕ) (b : ℂ) (y : ZMod X) :
    |reading d h b y| ≤ ‖b‖ * ‖symb (ray X d h) y‖ := by
  unfold reading
  simpa only [norm_mul,Complex.norm_conj] using
    Complex.abs_re_le_norm (b * conj (symb (ray X d h) y))

lemma assay_bound (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ) (y : ZMod X) :
    |assay α v β y| ≤ budget β := by
  refine (abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_of_le zero_le_one ?_)
  refine sum_le_sum fun i _ => (reading_bound ..).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (symb_bound ..)

lemma assay_price (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ) :
    Price (fun y : ZMod X => (assay α v β y:ℂ)) (budget β) := by
  simp only [assay,reading,Complex.ofReal_sum]
  refine (Price.finite _ (fun i => ‖β i‖) ?_).relax (le_add_of_nonneg_left zero_le_one)
  intro i
  simpa only [mul_one] using ((Price.constant (β i)).mul
    (Price.symbol (ray X d (button (α i) (v i)))).conjugate).real


end
end Linnik2.Orbit.Binary

end

/- RollGauge -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

def scale (β : ι → ℂ) (t : ℝ) := (budget β + t) * (2*budget β)⁻¹

lemma scale_lt (β : ι → ℂ) : scale β t < scale β u ↔ t < u := by
  have hp := budget_pos β
  rw [scale,scale,mul_lt_mul_iff_left₀ (by positivity),add_lt_add_iff_left]

lemma scale_nonneg (β : ι → ℂ) (hp : 0 ≤ t) : 0 ≤ scale β t := by
  have hb := budget_pos β
  unfold scale
  positivity

lemma assay_scaled (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ) (y : ZMod X) :
    0 ≤ scale β (assay α v β y) ∧ scale β (assay α v β y) ≤ 1 := by
  have hp := budget_pos β
  obtain ⟨ha,hb⟩ := abs_le.mp (assay_bound α v β y)
  rw [scale,←div_eq_mul_inv]
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

lemma scaled_price (α : ι → Fin d) (v : ι → ℕ) (β : ι → ℂ) :
    Price (fun y : ZMod X => (scale β (assay α v β y):ℂ)) 1 := by
  have hp := budget_pos β
  have hu := ((Price.constant (budget β:ℂ)).add
    (assay_price (X:=X) α v β)).mul (Price.constant (((2*budget β:ℝ)⁻¹):ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*budget β),←two_mul,mul_inv_cancel₀ (by positivity)] at hu
  unfold scale
  push_cast at hu ⊢
  exact hu


end
end Linnik2.Orbit.Binary

end

/- RollRay -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

lemma pays [Nonempty ι] (hu : 0 < u) (y : ZMod X)
    (hy : u < assay α v β y) :
    ∃ i, 1 ≤ (budget β/u)^40 * rate X d (button (α i) (v i)) y := by
  let A (i : ι) := ‖symb (ray X d (button (α i) (v i))) y‖
  obtain ⟨i,_,hmax⟩ := exists_max_image univ A univ_nonempty
  have hv : u ≤ budget β * A i := by
    refine hy.le.trans ((le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_))
    calc
      _ ≤ ∑ j, ‖β j‖ * A i := sum_le_sum fun j _ => (reading_bound ..).trans
        (mul_le_mul_of_nonneg_left (hmax j (mem_univ j)) (norm_nonneg _))
      _ ≤ _ := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  refine ⟨i,?_⟩
  rw [rate,←mul_pow,div_mul_eq_mul_div]
  exact one_le_pow₀ ((one_le_div hu).mpr hv)

def tariff (d : ℕ) (c : ι → ℝ) := premium*d + ∑ i, c i

lemma win_at (hd : 0 < d) (hl : Legal α v β c) (ht : tariff d c < t)
    (hx : 0 < span d X) (hh : speed v β / (t - tariff d c) ≤ span d X) :
    Breach X d 2 (fun y => scale β (assay α v β y)) (scale β t) := by
  let : NeZero (span d X) := ⟨hx.ne'⟩
  refine ⟨_,_,hl.predictor hd,book_lip _ _ _ _,fun y hy => ?_⟩
  rw [Nat.cast_ofNat,book_reward,steps,Nat.cast_mul]
  have h₁ := (div_le_iff₀ (sub_pos.mpr ht)).mp hh
  have h₂ := mul_le_mul_of_nonneg_left ((scale_lt β).mp hy).le
    (Nat.cast_nonneg (α:=ℝ) (span d X))
  unfold tariff at h₁
  linarith only [h₁,h₂]


end
end Linnik2.Orbit.Binary

end

/- RollLimit -/
section
namespace Linnik2.Orbit.Binary
open ZMod Finset Real Filter Function Model Spectral
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

open GBLin.LongArc GBLin.Pressure.Minor Skew.Band.Mean
open Cubes.Full Cubes.Full.Half
open Cubes.AP hiding P
variable {a b d i h j k l m n L H K X N q r W : ℕ}
variable {C D R t u ε δ η : ℝ} {f g : ℕ → ℝ → ℝ}
variable [NeZero X] {M Q : ZMod X → ℂ} {F G : ZMod X → ℝ}
open LinnikK3Outside.SteppedVariance
variable {w s p z : ℕ} {l₀ : (ZMod w)ˣ} {o : Run s (p+1) l₀ η} {Y : FieldAt}
variable {ι : Type} [Fintype ι] {α : ι → Fin d} {v : ι → ℕ} {c : ι → ℝ} {β : ι → ℂ}

/-- Uniform suppression of any fixed real linear functional of labelled,
complex doubling means whose per-step logarithmic score fits the binary budget. -/
theorem profile_linear [NeZero w] [Nonempty ι] (hy : Profile o j a Y)
    (hj : 0 < j) (ha : 0 < a) (hd : 0 < d) (hw : w ∣ wheel d)
    (hv : ∀ i, 0 < v i) (hl : Legal α v β c) (hc : 0 ≤ tariff d c)
    (hu : tariff d c < u) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ x in o.models,
      energy (cut x.modulus (wheel n.factorial) (assay α v β) u) (Y x) ≤ ε := by
  obtain ⟨t,ht,h₁⟩ := exists_between hu
  have hp := budget_pos β
  have hu' := hc.trans_lt hu
  have hr : 0 < (budget β/u)^40 := by positivity
  have hm (i : ι) : 0 < button (α i) (v i) :=
    Nat.mul_pos (hv i) (by positivity)
  have hs := profile_exclusion hy hj ha hd (by decide : 0 < 2) hd hm hw
    (scale_nonneg β (hc.trans ht.le)) ((scale_lt β).mpr h₁) zero_lt_one hr he
  have hspan := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows hd)
  filter_upwards [hs] with n hn
  filter_upwards [hn,o.span hd,o.space_tends.eventually (hspan.eventually_ge_atTop
    (speed v β / (t-tariff d c)))] with x hx hx' hv'
  have hb := win_at (X:=x.modulus) hd hl ht hx' hv'
  have h := hx _ (fun y => (assay_scaled α v β y).1) (fun y => (assay_scaled α v β y).2)
    (scaled_price α v β) hb (fun y hy => pays hu' y ((scale_lt β).mp hy))
  simpa only [cut,scale_lt] using h


end
end Linnik2.Orbit.Binary

end

/- RotorSchur -/
section
namespace Linnik2.Rotor
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w z f g u v : G → ℝ} {M t q r s B C D R L V ε δ : ℝ} {m n k : ℕ}

def returnMass (a : ι → G) (w : G → ℝ) := shift a (shift (-a) w)

def Sparse (a : ι → G) (w : G → ℝ) (M : ℝ) :=
  ∀ x, w x ≠ 0 → returnMass a w x ≤ M

lemma sparse_flip (hw : Sparse a w M) : Sparse (-a) w M := by
  simpa only [Sparse,returnMass,neg_neg,shift_cross (-a) a] using hw

variable [Fintype G]

lemma schur (hs : Sparse a w M) (hw : ∀ x, 0 ≤ w x) (g : G → ℝ) :
    size (shift (-a) (w*g)) ≤ M * wsize w g := by
  have h : size (shift (-a) (w*g)) ≤
      pair (shift (-a) w) (shift (-a) (w*g^2)) :=
    expect_le_expect fun x _ => shift_cost _ hw _ _
  rw [pair_adj,neg_neg] at h
  refine h.trans ?_
  rw [wsize,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [Pi.mul_apply,Pi.pow_apply,mul_comm]
  by_cases hp : w x = 0
  · simp [hp]
  exact mul_le_mul_of_nonneg_right (hs x hp) (mul_nonneg (hw x) (sq_nonneg _))

lemma step_size (hs : Sparse a w M) (hw : ∀ x, 0 ≤ w x) (hm : 0 < M) (u : G → ℝ) :
    size (u - M⁻¹ • shift a (w*shift (-a) u)) + wsize w (shift (-a) u) / M ≤
    size u := by
  have h := schur (sparse_flip hs) hw (shift (-a) u)
  rw [neg_neg] at h
  have e : pair u (shift a (w*shift (-a) u)) = wsize w (shift (-a) u) := by
    rw [pair_adj]
    simp only [Model.pair,wsize,Pi.mul_apply,mul_assoc,sq]
  rw [size_step,e]
  field_simp
  linarith only [h]


end
end Linnik2.Rotor

end

/- RotorHalf -/
section
namespace Linnik2.Rotor
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w z f g u v : G → ℝ} {M t q r s B C D R L V ε δ : ℝ} {m n k : ℕ}

def BoundedOn (w f : G → ℝ) (R : ℝ) := ∀ x, w x ≠ 0 → |f x| ≤ R

lemma BoundedOn.step (hf : BoundedOn w f R) (hw : ∀ x, 0 ≤ w x)
    (a : ι → G) (x : G) : |shift a (w*f) x| ≤ shift a w x * R := by
  refine (abs_expect_le univ _).trans ?_
  rw [shift_at,expect_mul]
  refine expect_le_expect fun i _ => ?_
  rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hw _)]
  by_cases hh : w (x+a i) = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (hf _ hh) (hw _)

lemma step_sup (hs : Sparse a w M) (hw : ∀ x, 0 ≤ w x) (hm : 0 < M)
    (hr : 0 ≤ R) (hf : BoundedOn w f R) :
    BoundedOn w (f - M⁻¹ • shift a (shift (-a) (w*f))) (2*R) := by
  intro x hx
  have hv : |shift a (shift (-a) (w*f)) x| ≤ M*R := by
    refine (abs_expect_le univ _).trans ?_
    refine (expect_le_expect fun i _ => hf.step hw (-a) (x+a i)).trans ?_
    rw [←expect_mul]
    exact mul_le_mul_of_nonneg_right (hs x hx) hr
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,two_mul]
  refine (abs_sub _ _).trans (add_le_add (hf x hx) ?_)
  rw [abs_mul,abs_of_pos (inv_pos.mpr hm)]
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ M⁻¹)).trans_eq
    (inv_mul_cancel_left₀ hm.ne' R)

lemma reverse_step (hs : Sparse a w M) (hw : ∀ x, 0 ≤ w x) (hm : 0 < M)
    (hr : 0 ≤ R) (hf : BoundedOn w (shift (-a) u) R) :
    BoundedOn w (shift (-a) (u - M⁻¹ • shift a (w*shift (-a) u))) (2*R) := by
  rw [map_sub,map_smul,shift_cross (-a) a]
  exact step_sup hs hw hm hr hf


end
end Linnik2.Rotor

end

/- RotorFall -/
section
namespace Linnik2.Rotor
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w z f g u v : G → ℝ} {M t q r s B C D R L V ε δ : ℝ} {m n k : ℕ}

variable [Fintype G]

lemma step_amount (hm : 0 < M) (hr : 0 ≤ R) (hw : 0 ≤ t) (n : ℕ) :
    M⁻¹*(t*R) + 3^n*(2*R)/M*t ≤ 3^(n+1)*R/M*t := by
  have he := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=n))
    (mul_nonneg hw hr)
  rw [pow_succ]
  field_simp
  linarith only [he]

theorem descend (hs : Sparse a w M) (hw : ∀ x, 0 ≤ w x) (hm : 0 < M)
    (n : ℕ) (hr : 0 ≤ R) (hf : BoundedOn w (shift (-a) u) R)
    (hu : size u < n * (ε/M)) :
    ∃ v : G → ℝ, (∀ x, |v x| ≤ 3^n*R/M*shift (-a) w x) ∧
      wsize w (shift (-a) u - shift a v) ≤ ε := by
  induction n generalizing u R with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hu
    exact (not_lt.mpr (size_nn u) hu).elim
  | succ n ih =>
    let f := shift (-a) u
    have ht := shift_positive (-a) hw
    by_cases hh : wsize w f ≤ ε
    · refine ⟨0,fun x => ?_,by simpa only [map_zero,sub_zero]⟩
      rw [Pi.zero_apply,abs_zero]
      have := ht x
      positivity
    let p := u - M⁻¹ • shift a (w*f)
    have hp : size p < n*(ε/M) := by
      rw [Nat.cast_succ,add_mul,one_mul] at hu
      have h := step_size hs hw hm u
      change size p + wsize w f/M ≤ size u at h
      linarith only [h,hu,div_le_div_of_nonneg_right (le_of_not_ge hh) hm.le]
    obtain ⟨v,hv,hc⟩ := ih (by positivity) (reverse_step hs hw hm hr hf) hp
    refine ⟨M⁻¹ • shift (-a) (w*f)+v,fun x => ?_,?_⟩
    · rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      refine (abs_add_le ..).trans (le_trans (add_le_add ?_ (hv x)) (step_amount hm hr (ht x) n))
      rw [abs_mul,abs_of_pos (inv_pos.mpr hm)]
      exact mul_le_mul_of_nonneg_left (hf.step hw (-a) x) (by positivity)
    rw [map_add,map_smul,←sub_sub,←shift_cross (-a) a,←map_smul,←map_sub]
    exact hc


end
end Linnik2.Rotor

end

/- RotorRestricted -/
section
namespace Linnik2.Rotor
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w z f g u v : G → ℝ} {M t q r s B C D R L V ε δ : ℝ} {m n k : ℕ}

def allowed (a : ι → G) (w : G → ℝ) (M : ℝ) (x : G) :=
  if returnMass a w x ≤ M then (1:ℝ) else 0

lemma allowed_range (a : ι → G) (w : G → ℝ) (M : ℝ) (x : G) :
    0 ≤ allowed a w M x ∧ allowed a w M x ≤ 1 := by
  unfold allowed
  split <;> simp

lemma pruned_order (a : ι → G) (hw : ∀ x, 0 ≤ w x) (M : ℝ) (x : G) :
    0 ≤ (w*allowed a w M) x ∧ (w*allowed a w M) x ≤ w x :=
  ⟨mul_nonneg (hw x) (allowed_range ..).1,mul_le_of_le_one_right (hw x) (allowed_range ..).2⟩

lemma order_shift (a : ι → G) (h : ∀ x, f x ≤ g x) (x : G) :
    shift a f x ≤ shift a g x :=
  expect_le_expect fun _ _ => h _

lemma pruned_sparse (a : ι → G) (hw : ∀ x, 0 ≤ w x) (M : ℝ) :
    Sparse a (w*allowed a w M) M := by
  intro x hx
  have hp : returnMass a w x ≤ M := by
    by_contra hh
    simp [allowed,hh] at hx
  exact (order_shift a (order_shift (-a) (fun z => (pruned_order a hw M z).2)) x).trans hp

variable [Fintype G]

lemma return_mean (a : ι → G) (w : G → ℝ) :
    pair w (returnMass a w) = size (shift (-a) w) := by
  rw [returnMass,pair_adj]
  simp [Model.pair,size,sq]

lemma prune_loss (a : ι → G) (hw : ∀ x, 0 ≤ w x) (hm : 0 < M)
    (hf : f ∈ Cube G R) (g : G → ℝ) :
    wsize w (f - allowed a w M * g) ≤
      wsize (w * allowed a w M) (f-g) + R^2/M * size (shift (-a) w) := by
  rw [←return_mean,Model.pair,wsize,wsize,mul_expect,←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  simp only [Pi.sub_apply,Pi.mul_apply,allowed]
  have hx := hw x
  have hr : 0 ≤ returnMass a w x := shift_positive _ (shift_positive _ hw) x
  split
  · rw [one_mul,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  next ht =>
    rw [zero_mul,sub_zero,mul_zero,zero_mul,zero_add,mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans (b:=R^2) ?_ ?_) hx
    · exact sq_le_sq.mpr ((cube.mp hf x).trans (le_abs_self _))
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge ht) (sq_nonneg _)


end
end Linnik2.Rotor

end

/- RotorCap -/
section
namespace Linnik2.Rotor
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w z f g u v : G → ℝ} {M t q r s B C D R L V ε δ : ℝ} {m n k : ℕ}

variable [Fintype G]

omit [AddCommGroup G] in
lemma cap_loss (hw : ∀ x, 0 ≤ w x) (hB : 0 ≤ B) (hV : 0 < V)
    (hv : ∀ x, |v x| ≤ B * w x) :
    ∃ g ∈ Cube G (B*V), wsize w (v-g) ≤ B^2/V * (𝔼 x, w x^4) := by
  let g := fun x => if w x ≤ V then v x else 0
  refine ⟨g,cube.mpr fun x => ?_,?_⟩
  · unfold g
    split
    next h => exact (hv x).trans (mul_le_mul_of_nonneg_left h hB)
    rw [abs_zero]
    positivity
  rw [wsize,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [Pi.sub_apply]
  unfold g
  have hx := hw x
  split
  · rw [sub_self,sq,zero_mul,mul_zero]
    positivity
  next he =>
    rw [sub_zero]
    have hs : v x^2 ≤ (B*w x)^2 := sq_le_sq.mpr ((hv x).trans (le_abs_self _))
    refine (mul_le_mul_of_nonneg_left hs hx).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hV]
    calc
      _ ≤ w x * (B*w x)^2 * w x :=
        mul_le_mul_of_nonneg_left (le_of_not_ge he) (by positivity)
      _ = _ := by ring

omit [AddCommGroup G] in
lemma add_cost (hw : ∀ x, 0 ≤ w x) (f g : G → ℝ) :
    wsize w (f+g) ≤ 2*wsize w f + 2*wsize w g := by
  simp only [wsize,mul_expect,←expect_add_distrib,Pi.add_apply]
  refine expect_le_expect fun x _ => ?_
  nlinarith only [mul_nonneg (hw x) (sq_nonneg (f x-g x))]

lemma shift_cap (hw : ∀ x, 0 ≤ w x) (hB : 0 ≤ B) (hV : 0 < V)
    (hv : ∀ x, |v x| ≤ B * shift (-a) w x) (f : G → ℝ) :
    ∃ g ∈ Cube G (B*V), wsize w (f-shift a g) ≤ 2*wsize w (f-shift a v) +
      2*(B^2/V*(𝔼 x, shift (-a) w x^4)) := by
  obtain ⟨g,hg,h⟩ := cap_loss (shift_positive (-a) hw) hB hV hv
  refine ⟨g,hg,?_⟩
  have he : f - shift a g = f - shift a v + shift a (v-g) := by rw [map_sub]; abel
  rw [he]
  exact (add_cost hw _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((shift_energy a hw _).trans h) zero_le_two))


end
end Linnik2.Rotor

end

/- RotorChoice -/
section
namespace Linnik2.Rotor
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w z f g u v : G → ℝ} {M t q r s B C D R L V ε δ : ℝ} {m n k : ℕ}

structure Plan (R C ε : ℝ) where
  M : ℝ
  V : ℝ
  n : ℕ
  hM : 0 < M
  hV : 0 < V
  enough : R^2 < n*(ε/8/M)
  prune : R^2/M*(1+C) ≤ ε/2
  trim : (3^n*R/M)^2/V*C ≤ ε/8

theorem exists_plan (hR : 0 < R) (hC : 0 < C) (he : 0 < ε) : Nonempty (Plan R C ε) := by
  let M := R^2*(1+C)/(ε/2)
  have hm : 0 < M := by unfold M; positivity
  have h : 0 < ε/8/M := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (R^2/(ε/8/M))
  let V := (3^n*R/M)^2*C/(ε/8)
  refine ⟨⟨M,V,n,hm,by unfold V;positivity,(div_lt_iff₀ h).mp hn,?_,?_⟩⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hm,mul_div_cancel₀ _ (by positivity : ε/2 ≠ 0)]
  · have hv : 0 < V := by unfold V;positivity
    rw [div_mul_eq_mul_div,div_le_iff₀ hv,mul_div_cancel₀ _ (by positivity : ε/8 ≠ 0)]

def Plan.limit (p : Plan R C ε) := (3^p.n*R/p.M)*p.V

lemma Plan.limit_pos (p : Plan R C ε) (hR : 0 < R) : 0 < p.limit := by
  have := p.hV
  have := p.hM
  unfold limit
  positivity

variable [Fintype G]

lemma second_from_fourth (f : G → ℝ) : size f ≤ 1 + (𝔼 x, f x^4) := by
  rw [size,←expect_const (univ_nonempty (α:=G)) (1:ℝ),←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  nlinarith only [sq_nonneg (f x^2-1),sq_nonneg (f x)]


end
end Linnik2.Rotor

end

/- RotorResult -/
section
namespace Linnik2.Rotor
open Finset Real Filter Model
open scoped BigOperators Classical
noncomputable section

variable {G ι : Type*} [Fintype ι] [AddCommGroup G] {a : ι → G}
variable {b w z f g u v : G → ℝ} {M t q r s B C D R L V ε δ : ℝ} {m n k : ℕ}

variable [Fintype G] [Nonempty ι]

/-- Convert an adjoint average into a bounded forward average on a mask.
The bounds depend on just the input bound, fourth moment, and tolerance. -/
theorem Plan.convert (p : Plan R C ε) (hR : 0 < R) (hw : ∀ x, 0 ≤ w x) (hu : u ∈ Cube G R)
    (hC : (𝔼 x, shift (-a) w x^4) ≤ C) :
    ∃ v ∈ Cube G p.limit,
    wsize w (shift (-a) u - allowed a w p.M * shift a v) ≤ ε := by
  have hm := p.hM
  let z := w * allowed a w p.M
  have hz (x : G) : 0 ≤ z x := (pruned_order a hw p.M x).1
  have ht (x : G) : shift (-a) z x ≤ shift (-a) w x :=
    order_shift (-a) (fun _ => (pruned_order a hw p.M _).2) _
  have h₄ : (𝔼 x, shift (-a) z x^4) ≤ C := by
    refine le_trans (expect_le_expect fun x _ => ?_) hC
    exact pow_le_pow_left₀ (shift_positive _ hz x) (ht x) _
  have h₂ := (second_from_fourth (shift (-a) w)).trans (add_le_add le_rfl hC)
  have hf := cube_shift (-a) hu
  obtain ⟨g,hg,hg'⟩ := descend (pruned_sparse a hw p.M) hz hm p.n hR.le
    (fun x _ => cube.mp hf x) ((size_cube hu).trans_lt p.enough)
  have hb : 0 ≤ 3^p.n*R/p.M := by positivity
  obtain ⟨v,hv,hv'⟩ := shift_cap hz hb p.hV hg (shift (-a) u)
  refine ⟨v,hv,(prune_loss a hw hm hf _).trans ?_⟩
  have ht' := (mul_le_mul_of_nonneg_left h₄ (div_nonneg (sq_nonneg _) p.hV.le)).trans p.trim
  have hp := (mul_le_mul_of_nonneg_left h₂ (div_nonneg (sq_nonneg _) hm.le)).trans p.prune
  refine le_trans (add_le_add hv' hp) ?_
  linarith only [hg',ht']


end
end Linnik2.Rotor

end

/- BeamReflect -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma reverse_shift {α : Type*} [Fintype α] (a : α → ZMod X) (f : ZMod X → ℝ) (x : ZMod X) :
    shift (-a) f x = shift a (fun z => f (-z)) (-x) := by
  simp only [shift_at,Pi.neg_apply,neg_add,neg_neg]

lemma back_head (a : Fin (k+1) → ℕ) (f : ZMod X → ℝ) :
    shift (-(multiSteps X d a)) f =
    shift (-(multiSteps X d (fun i : Fin k => a i.succ))) (shift (-(ray X d (a 0))) f) := by
  funext x
  rw [reverse_shift]
  change fullTest X d a (fun z => f (-z)) (-x) = _
  rw [full_head]
  change shift _ (shift (multiSteps X d (fun i : Fin k => a i.succ)) (fun z => f (-z))) (-x) = _
  rw [shift_cross]
  simp only [shift_at,Pi.neg_apply,neg_add,neg_neg]

lemma fourth_drop [NeZero X] {α : Type*} [Fintype α] [Nonempty α] (a : α → ZMod X)
    (f : ZMod X → ℝ) : (𝔼 x, shift a f x^4) ≤ (𝔼 x, f x^4) := by
  refine le_trans ?_ (shift_avg a (fun x => f x^4)).le
  refine expect_le_expect fun x _ => ?_
  rw [shift_at,show (4:ℕ)=2*2 from rfl,pow_mul]
  have h := sq_avg (fun i => f (x+a i))
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  simp only [shift_at,pow_mul]
  exact sq_avg _


end
end Linnik2.Cubes.Full.Half

end

/- BeamForward -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma allowed_wheel [NeZero X] (hw : wheel m.factorial ∣ X)
    {α : Type} [Fintype α] (a : α → ZMod X) (M : ℝ) :
    Invariant (wheel m.factorial) (allowed a (wheelRaw m X) M) := by
  have h := invariant_shift (invariant_shift (raw_inv hw) (-a)) a
  intro x y
  unfold allowed returnMass
  rw [h]

theorem reverse_approx {a : Fin (k+1) → ℕ} (hd : 0 < d) (ha : ∀ i, 0 < a i)
    (hR : 0 < R) (he : 0 < ε) :
    ∃ V : ℝ, 0 < V ∧ ∀ m : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel m.factorial ∣ X →
    ∀ u ∈ Cube (ZMod X) R, ∃ v ∈ Cube (ZMod X) V, ∃ χ ∈ Cube (ZMod X) 1,
      Invariant (wheel m.factorial) χ ∧ wsize (wheelRaw m X)
        (shift (-(multiSteps X d a)) u - χ * fullTest X d a v) ≤ ε := by
  obtain ⟨C,hC,h⟩ := Strong.Origin.flat_moment hd (ha 0) (by decide : 4 ≤ 8)
  obtain ⟨p⟩ := exists_plan hR hC he
  refine ⟨p.limit,p.limit_pos hR,fun m => ?_⟩
  filter_upwards [h m,(span_grows hd).eventually_ge_atTop 1] with X hx hr
  intro _ hw u hu
  let : NeZero (span d X) := ⟨by omega⟩
  have hf : (𝔼 x, shift (-(multiSteps X d a)) (wheelRaw m X) x ^ 4) ≤ C := by
    rw [back_head]
    exact (fourth_drop _ _).trans (hx hw)
  obtain ⟨v,hv,he'⟩ := p.convert hR (raw_nn m X) hu hf
  refine ⟨_,hv,_,?_,allowed_wheel hw (multiSteps X d a) p.M,he'⟩
  exact cube.mpr fun x => by
    rw [abs_of_nonneg (allowed_range ..).1]
    exact (allowed_range ..).2


end
end Linnik2.Cubes.Full.Half

end

/- BeamChange -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable [NeZero X]

lemma signedBound.difference {I : Type} [Fintype I] {w : ZMod X → ℝ}
    (hf : signedBound I d k m D f) (h : Mirrored (Bool × I) d k m (w-z) ε) (he : 0 ≤ ε) :
    |wsize w f - wsize z f| ≤ D*D*ε := by
  obtain ⟨A,ha,hD⟩ := hf
  have hv := (h.deck.product ha ha).trans
    (mul_le_mul_of_nonneg_right (mul_self_le_mul_self ha.nn hD) he)
  simpa only [wsize,sq,Model.pair,Pi.mul_apply,Pi.sub_apply,sub_mul,expect_sub_distrib] using hv

lemma mirror_change [NeZero (span d X)] (hw : wheel m.factorial ∣ X)
    (hn : wheel n.factorial ∣ X)
    (hf : signedBound I d k m D g) (hg : f-g ∈ Cube (ZMod X) δ)
    (h : Mirrored (Bool × I) d k m (wheelRaw n X-wheelRaw m X) ε)
    (he : 0 ≤ ε) (hd : δ ≤ 1) :
    |wsize (wheelRaw n X) f - wsize (wheelRaw m X) f| ≤
      2*(δ*(2*D+1)) + 1*(2*(δ*(2*D+1)) + D*D*ε) := by
  have ha := wsize_near (raw_nn n X) ((raw_mean hn).le.trans one_le_two) hd hg hf.cap
  have hb := wsize_near (raw_nn m X) ((raw_mean hw).le.trans one_le_two) hd hg hf.cap
  have hc := hf.difference h he
  rw [one_mul]
  refine (abs_sub_le _ (wsize (wheelRaw n X) g) _).trans (add_le_add ha ?_)
  rw [abs_sub_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hb ((abs_sub_comm ..).trans_le hc))


end
end Linnik2.Cubes.Full.Half

end

/- BeamWheel -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

def liveWeight : FieldAt := fun x => wheelRaw x.level x.modulus

def fixedWeight (m : ℕ) : FieldAt := fun x => wheelRaw m x.modulus

theorem Run.change_at (o : Run s (t+1) neutral η)
    [DecidableEq I] [Nonempty I] (hd : 0 < d) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in o.models, Mirrored I d k m
      (liveWeight x - fixedWeight m x) ε := by
  filter_upwards [change_mirror (I:=I) hd hk he] with m hm
  apply o.sitewise (P:=fun n N [_] => Mirrored I d k m
    (wheelRaw n (wheel n.factorial*N)-wheelRaw m (wheel n.factorial*N)) ε)
  filter_upwards [eventually_ge_atTop m] with n hn
  filter_upwards [(dilation (wheel_pos (Nat.factorial_pos n))).eventually (hm n hn)] with N hN
  intro _
  exact hN (dvd_mul_right _ _)

theorem StableBound.same_size (hf : StableBound 𝒱 k F) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      |wsize (liveWeight x) (F x) - wsize (fixedWeight m x) (F x)| ≤ ε := by
  obtain ⟨r,D,hD,h⟩ := hf.exists
  have hr := Nat.factorial_pos r
  obtain ⟨δ,η,hδ,hd,hη,hδ'⟩ := strand_parameters hD zero_lt_one he
  filter_upwards [o.change_at (I:=Bool × Unit) hr hk hη,h] with m hm hu
  filter_upwards [hm.filter_mono hv,hu δ hδ,(o.span hr).filter_mono hv,
    (o.tends.eventually_ge_atTop m).filter_mono hv] with x hx hu' hv' hn
  obtain ⟨g,hg,hf'⟩ := hu'
  let : NeZero (span r.factorial x.modulus) := ⟨hv'.ne'⟩
  exact (mirror_change ((wheel_chain hn).trans (dvd_mul_right _ _)) (dvd_mul_right _ _)
    hg hf' hx hη.le hd).trans hδ'


end
end Linnik2.Cubes.Full.Half

end

/- BeamBound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma signedBound.minus (hf : signedBound I d k m A f)
    (hg : signedBound I d k m B g) :
    signedBound I d k m (A+B) (f-g) := by
  simpa only [neg_one_smul,←sub_eq_add_neg,abs_neg,abs_one,one_mul]
    using hf.plus (hg.scale (-1))

lemma SignedTerm.widen (hf : SignedTerm I d k m 1 f) (hr : m ≤ r) :
    SignedTerm I d k r 1 f := by
  obtain ⟨e,a,ha,hb,u,hu,v,hv,hi,hf⟩ := hf
  exact ⟨e,a,ha,fun i j => (hb i j).trans hr,u,hu,v,hv,inv_widen (wheel_chain hr) hi,hf⟩

lemma SignedTerm.single (hf : SignedTerm Unit d k m 1 f) :
    ∃ i : Table k m, ∃ v ∈ Cube (ZMod X) 1, ∃ χ ∈ Cube (ZMod X) 1,
    Invariant (wheel m.factorial) χ ∧
    (f = χ*fullTest X d (label i) v ∨ f = χ*shift (-(multiSteps X d (label i))) v) := by
  obtain ⟨e,a,ha,hb,u,hu,v,hv,hi,rfl⟩ := hf
  obtain ⟨i,h⟩ := label_of (a ()) (fun j => ⟨ha _ j,hb _ j⟩)
  cases he : e () with
  | false =>
    refine ⟨i,u (),cube.mpr (hu _),v,hv,hi,Or.inl ?_⟩
    rw [h]
    exact congrArg (v * ·) (by funext x;simp [signedWeave,he,mirror])
  | true =>
    refine ⟨i,fun x => u () (-x),cube.mpr fun x => hu _ _,v,hv,hi,Or.inr ?_⟩
    rw [h]
    apply congrArg (v * ·)
    funext x
    simp only [signedWeave,Fintype.prod_unique,show (default:Unit)=() from rfl,he,
      mirror,ite_true,reverse_shift,neg_neg]
    rfl


end
end Linnik2.Cubes.Full.Half

end

/- BeamBatch -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

def Reflects (X d k q m : ℕ) [NeZero X] (D ε : ℝ) :=
  ∀ i : Table k q, ∀ u ∈ Cube (ZMod X) 1, ∃ v ∈ Cube (ZMod X) D,
    ∃ χ ∈ Cube (ZMod X) 1, Invariant (wheel m.factorial) χ ∧
      wsize (wheelRaw m X) (shift (-(multiSteps X d (label i))) u -
        χ*fullTest X d (label i) v) ≤ ε

lemma reverse_table (hd : 0 < d) (he : 0 < ε) (k q : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ m : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], wheel m.factorial ∣ X →
      Reflects X d (k+1) q m D ε := by
  have hh (i : Table (k+1) q) := reverse_approx hd (label_positive i) zero_lt_one he
  choose D hD h using hh
  have h₀ : 0 ≤ ∑ i, D i := sum_nonneg fun i _ => (hD i).le
  refine ⟨1+∑ i, D i,le_add_of_nonneg_right h₀,fun m => ?_⟩
  filter_upwards [eventually_all.mpr fun i => h i m] with X hX
  intro _ hx i u hu
  obtain ⟨v,hv,hg⟩ := hX i hx u hu
  have hv' := single_le_sum (f:=D) (fun j _ => (hD j).le) (mem_univ i)
  exact ⟨v,cube_bigger hv (hv'.trans (le_add_of_nonneg_left zero_le_one)),hg⟩

def MaskedForward (X d k q m : ℕ) (D : ℝ) (g : ZMod X → ℝ) :=
  ∃ i : Table k q, ∃ v ∈ Cube (ZMod X) D, ∃ χ ∈ Cube (ZMod X) 1,
    Invariant (wheel m.factorial) χ ∧ g = χ*fullTest X d (label i) v

lemma Reflects.positive [NeZero X] (h : Reflects X d k q m D ε)
    (hD : 1 ≤ D) (he : 0 ≤ ε) (hm : q ≤ m) (hf : SignedTerm Unit d k q 1 f) :
    ∃ g, MaskedForward X d k q m D g ∧ wsize (wheelRaw m X) (f-g) ≤ ε := by
  obtain ⟨i,v,hv,χ,hχ,hi,hf'⟩ := hf.single
  have ht := inv_widen (wheel_chain hm) hi
  rcases hf' with rfl|rfl
  · refine ⟨_,⟨i,v,cube_bigger hv hD,χ,hχ,ht,rfl⟩,?_⟩
    simpa [wsize] using he
  obtain ⟨u,hu,ψ,hψ,hj,hh⟩ := h i v hv
  have hz : Invariant (wheel m.factorial) (χ*ψ) := by
    intro x y
    simp only [Pi.mul_apply,ht x y,hj x y]
  have hr := cube_mult hχ hψ
  rw [one_mul] at hr
  refine ⟨_,⟨i,u,hu,χ*ψ,hr,hz,rfl⟩,?_⟩
  rw [mul_assoc χ,←mul_sub]
  exact (wsize_damp (raw_nn _ _) hχ _).trans hh


end
end Linnik2.Cubes.Full.Half

end

/- BeamCombined -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

def combinedWeight : FieldAt := fun x => P x.modulus + liveWeight x

lemma combined_nn (x : Sample) (y : x.Space) : 0 ≤ combinedWeight x y := add_nonneg (P_range y).1 (raw_nn ..)

lemma Run.combined_mass (o : Run s (t+1) neutral η) :
    ∀ᶠ x in o.models, (𝔼 y, combinedWeight x y) ≤ 3 := by
  filter_upwards [o.space_tends.eventually (PNT zero_lt_one)] with x hp
  simp only [combinedWeight,liveWeight,Pi.add_apply,expect_add_distrib]
  rw [raw_mean (dvd_mul_right _ _)]
  linarith only [(abs_le.mp hp).2]

lemma combined_price {x : Sample} {f : x.Func}
    (hs : weighs_signed d k m Unit (P x.modulus) (fixedWeight m x) C δ)
    (hm : Mirrored (Bool × Unit) d k m (liveWeight x - fixedWeight m x) δ)
    (hf : signedBound Unit d k m D f) (hC : 0 < C) (hd : 0 ≤ δ) :
    wsize (combinedWeight x) f ≤ (C+1)*(wsize (fixedWeight m x) f+D*D*δ) := by
  have h₁ : wsize (P x.modulus) f ≤ C*(wsize (fixedWeight m x) f + D*D*δ) :=
    hf.fits hs le_rfl hC.le hd
  have h₂ := (abs_le.mp (hf.difference hm hd)).2
  rw [show wsize (combinedWeight x) f = wsize (P x.modulus) f + wsize (liveWeight x) f by
    simp only [combinedWeight,wsize,Pi.add_apply,add_mul,expect_add_distrib] ]
  linarith only [h₁,h₂]

theorem Run.combined_offer (o : Run s (t+1) neutral η) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop, ∀ᶠ x in o.models,
    ∀ D (f : x.Func), signedBound Unit d k m D f →
      wsize (combinedWeight x) f ≤ C*(wsize (fixedWeight m x) f+D*D*δ) := by
  obtain ⟨p⟩ := choose_setting
  obtain ⟨j,hj,h⟩ := (p.arbitrary (Bool × Unit)).exists
  have hh := Setting.fee_pos j
  have hC : 0 < 4.001 * Setting.fee j := by positivity
  refine ⟨4.001 * Setting.fee j+1,by positivity,fun δ hδ => ?_⟩
  filter_upwards [p.price_signed hj h hd hk hδ,
    o.change_at (I:=Bool × Unit) hd (show 0 < k by omega) hδ] with m hm hc
  have hb := o.sitewise (P:=fun n N [_] => weighs_signed d k m Unit
      (P (wheel n.factorial*N)) (wheelRaw m (wheel n.factorial*N)) (4.001*Setting.fee j) δ)
    ((eventually_ge_atTop m).mono hm)
  filter_upwards [hb,hc] with x hx hv D f hf
  exact combined_price hx hv hf hC hδ.le


end
end Linnik2.Cubes.Full.Half

end

/- BeamSupply -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma MaskedForward.as_signed (h : MaskedForward X d k q m D g) (hD : 0 < D) (hm : q ≤ m) :
    signedBound Unit d k m D g := by
  obtain ⟨i,v,hv,χ,hχ,hi,rfl⟩ := h
  have hh (j : Fin k) : label i j ≤ m := le_trans (i j).isLt hm
  have hu := (signed_probe (d:=d) (label_positive i) hh hD hv).cover zero_lt_one hχ hi
  rwa [one_mul] at hu

theorem Run.approx_atom (o : Run s (t+1) neutral η) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (q : ℕ) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop, ∀ᶠ x in o.models,
    ∀ f : x.Func, SignedTerm Unit d (k+1) q 1 f →
      ∃ g, MaskedForward x.modulus d (k+1) q m D g ∧ wsize (combinedWeight x) (f-g) ≤ ε := by
  obtain ⟨C,hC,h⟩ := o.combined_offer hd hk
  let δ := ε/(2*C)
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨D,hD,ht⟩ := reverse_table hd hδ k q
  have hD' := zero_lt_one.trans_le hD
  let σ := δ/((1+D)*(1+D))
  have hσ : 0 < σ := by unfold σ;positivity
  refine ⟨D,hD',?_⟩
  filter_upwards [h σ hσ,eventually_ge_atTop q] with m hh hq
  filter_upwards [hh,o.tends.eventually_ge_atTop m,o.space_tends.eventually (ht m)]
    with x hx hn hv f hf
  have hw := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  obtain ⟨g,hg,hg'⟩ := (hv hw).positive hD hδ.le hq hf
  have hb : signedBound Unit d (k+1) m 1 f :=
    ⟨1,SignedSum.mono (hf.widen hq),le_rfl⟩
  refine ⟨g,hg,(hx _ _ (hb.minus (hg.as_signed hD' hq))).trans ?_⟩
  have hu : (1+D)*(1+D)*σ = δ := mul_div_cancel₀ _ (by positivity)
  rw [hu]
  refine (mul_le_mul_of_nonneg_left (add_le_add hg' le_rfl) hC.le).trans_eq ?_
  unfold δ
  field_simp
  ring


end
end Linnik2.Cubes.Full.Half

end

/- BeamPanel -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {a : J → Fin k → ℕ}

def Panel (d : ℕ) (a : J → Fin k → ℕ) (R : ℝ) (f : ZMod X → ℝ) :=
  ∃ u : J → ZMod X → ℝ, (∀ i x, |u i x| ≤ R) ∧ f = rowSum d a u

lemma Panel.add (hf : Panel d a A f) (hg : Panel d a B g) :
    Panel d a (A+B) (f+g) := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  refine ⟨u+v,fun i x => (abs_add_le ..).trans (add_le_add (hu i x) (hv i x)),?_⟩
  funext x
  simp only [rowSum,fullTest,probeList,Pi.add_apply,expect_add_distrib,sum_add_distrib]

lemma Panel.scale (hf : Panel d a A f) (s : ℝ) :
    Panel d a (|s| * A) (s • f) := by
  obtain ⟨u,hu,rfl⟩ := hf
  refine ⟨s • u,fun i x => ?_,?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hu i x) (abs_nonneg _)
  funext x
  simp only [rowSum,fullTest,probeList,Pi.smul_apply,smul_eq_mul,←mul_expect,mul_sum]

lemma Panel.raise (hf : Panel d a A f) (hh : A ≤ B) : Panel d a B f := by
  obtain ⟨u,hu,h⟩ := hf
  exact ⟨u,fun i x => (hu i x).trans hh,h⟩

lemma Panel.single (d : ℕ) (a : J → Fin k → ℕ) (i : J)
    (hf : f ∈ Cube (ZMod X) D) :
    Panel d a D (fullTest X d (a i) f) := by
  have hd := (abs_nonneg _).trans (cube.mp hf 0)
  let v : J → ZMod X → ℝ := fun j => if j = i then f else 0
  refine ⟨v,fun j x => ?_,?_⟩
  · unfold v
    split
    · exact cube.mp hf x
    simpa using hd
  funext x
  rw [rowSum,sum_eq_single_of_mem i (mem_univ i)]
  · simp [v]
  intro j _ hj
  simp [v,hj,fullTest,probeList]


end
end Linnik2.Cubes.Full.Half

end

/- BeamSplit -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable {a : J → Fin k → ℕ}

lemma Panel.mask (hf : Panel d a D f) (hw : wheel m.factorial ∣ wheel d)
    (hg : g ∈ Cube (ZMod X) 1) (hi : Invariant (wheel m.factorial) g) :
    Panel d a D (g*f) := by
  obtain ⟨u,hu,rfl⟩ := hf
  refine ⟨_,fun i => cube.mp (dye_limit hg (cube.mpr (hu i)) (a i)),?_⟩
  exact funext fun x => (mask_rowSum hw hi a u x).symm

lemma panel_split (a : J → Fin k → ℕ) (hd : 0 < d) (hb : 0 < b) (hD : 0 < D)
    (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ f : ZMod X → ℝ, Panel d a D f →
      ∃ g, Panel (d*b) (refineTag d b a) D g ∧ f-g ∈ Cube (ZMod X) ε := by
  let : NeZero b := ⟨hb.ne'⟩
  filter_upwards [split_close a hd hb hD he] with X hx f hf
  obtain ⟨u,hu,rfl⟩ := hf
  exact ⟨_,⟨share b k u,share_bound hu,rfl⟩,cube.mpr (hx u hu)⟩

abbrev agenda (d b k q : ℕ) := refineTag d b (label : Table k q → Fin k → ℕ)

lemma masked_panel (hd : 0 < d) (hb : 0 < b) (hm : wheel m.factorial ∣ wheel (d*b))
    (k q : ℕ) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ f : ZMod X → ℝ, MaskedForward X d k q m D f →
      ∃ g, Panel (d*b) (agenda d b k q) D g ∧ f-g ∈ Cube (ZMod X) ε := by
  filter_upwards [panel_split (label : Table k q → Fin k → ℕ) hd hb hD he] with X hx f hf
  obtain ⟨i,v,hv,χ,hχ,hi,rfl⟩ := hf
  obtain ⟨g,hg,hu⟩ := hx _ (Panel.single d label i hv)
  refine ⟨_,hg.mask hm hχ hi,?_⟩
  rw [←mul_sub]
  simpa only [one_mul] using cube_mult hχ hu


end
end Linnik2.Cubes.Full.Half

end

/- BeamTriangle -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

variable [NeZero X]

lemma convex_cost (hz : ∀ x, 0 ≤ z x) (he : 0 ≤ ε) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : wsize z f ≤ A^2*ε) (hg : wsize z g ≤ B^2*ε) :
    wsize z (f+g) ≤ (A+B)^2*ε := by
  have hc : pair (z*f) g ≤ A*B*ε := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (wcs hz f g).trans
    exact (mul_le_mul hf hg (wsize_nn hz _) (by positivity)).trans_eq (by ring)
  have hh : wsize z (f+g) = wsize z f + 2*pair (z*f) g + wsize z g := by
    simp only [wsize,Model.pair,Pi.mul_apply,Pi.add_apply,mul_expect,←expect_add_distrib]
    exact expect_congr rfl fun _ _ => by ring
  rw [hh]
  linarith only [hf,hg,hc]

lemma wsize_smul (r : ℝ) (z f : ZMod X → ℝ) :
    wsize z (r • f) = r^2*wsize z f := by
  rw [wsize,wsize,mul_expect]
  exact expect_congr rfl fun x _ => by rw [Pi.smul_apply,smul_eq_mul,mul_pow,mul_left_comm]

lemma assemble_rows {a : J → Fin k → ℕ} {m : ℕ}
    (hz : ∀ x, 0 ≤ z x) (he : 0 ≤ ε)
    (ht : ∀ f : ZMod X → ℝ, SignedTerm Unit d k q 1 f → ∃ g,
      Panel m a D g ∧ wsize z (f-g) ≤ ε)
    (hf : SignedSum Unit d k q f A) :
    ∃ g, Panel m a (A*D) g ∧ wsize z (f-g) ≤ A^2*ε := by
  induction hf with
  | mono h => simpa only [one_pow,one_mul] using ht _ h
  | plus h₁ h₂ ih jh =>
    obtain ⟨g,hg,hu⟩ := ih
    obtain ⟨v,hv,hw⟩ := jh
    rw [add_mul]
    refine ⟨_,hg.add hv,?_⟩
    rw [add_sub_add_comm]
    exact convex_cost hz he h₁.nn h₂.nn hu hw
  | scale s _ ih =>
    obtain ⟨g,hg,hu⟩ := ih
    rw [mul_assoc]
    refine ⟨_,hg.scale s,?_⟩
    rw [←smul_sub,wsize_smul,mul_pow,sq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)


end
end Linnik2.Cubes.Full.Half

end

/- BeamOffer -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma combined_small {x : Sample} {f g z : x.Func}
    (hm : (𝔼 y, combinedWeight x y) ≤ 3) (he : 0 < ε)
    (hu : wsize (combinedWeight x) (f-g) ≤ ε/4)
    (hv : g-z ∈ Cube x.Space (√(ε/12))) :
    wsize (combinedWeight x) (f-z) ≤ ε := by
  have h := (wsize_bounded (combined_nn x) hv).trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  rw [Real.sq_sqrt (show 0 ≤ ε/12 by positivity)] at h
  rw [show f-z=f-g+(g-z) by abel]
  exact (add_cost (combined_nn x) _ _).trans (by linarith only [hu,h])

theorem Run.panel_atom (o : Run s (t+1) neutral η) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (q : ℕ) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ m : ℕ in atTop, ∃ b : ℕ, 0 < b ∧ m.factorial = d*b ∧
      ∀ᶠ x in o.models, ∀ f : x.Func, SignedTerm Unit d (k+1) q 1 f →
        ∃ g, Panel m.factorial (agenda d b (k+1) q) D g ∧ wsize (combinedWeight x) (f-g) ≤ ε := by
  obtain ⟨D,hD,h⟩ := o.approx_atom hd hk q (show 0 < ε/4 by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [h,eventually_ge_atTop d] with m hm ht
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hd ht
  have hp : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos m : 0 < d*b)
  have hw : wheel m.factorial ∣ wheel (d*b) := by rw [hb]
  have ha := masked_panel hd hp hw (k+1) q hD (show 0 < √(ε/12) by positivity)
  refine ⟨b,hp,hb,?_⟩
  filter_upwards [hm,o.combined_mass,o.space_tends.eventually ha] with x hx hu hv f hf
  obtain ⟨g,hg,he'⟩ := hx f hf
  obtain ⟨z,hz,hδ⟩ := hv g hg
  rw [←hb] at hz
  exact ⟨_,hz,combined_small hu he he' hδ⟩


end
end Linnik2.Cubes.Full.Half

end

/- BeamResult -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}

lemma energy_turn [NeZero X] (w f g : ZMod X → ℝ) :
    wsize w (f-g) = wsize w (g-f) := by
  simp only [wsize,Pi.sub_apply]
  exact expect_congr rfl fun _ _ => by ring

/-- Arbitrary stable signed sums can be approximated by ordinary forward
tests simultaneously at primes and on the live wheel. -/
theorem StableBound.panels (hf : StableBound 𝒱 (k+1) F)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      ∃ (J : Type) (_ : Fintype J) (a : J → Fin (k+1) → ℕ) (D : ℝ),
        0 < D ∧ (∀ i j, 0 < a i j) ∧ ∀ᶠ x in 𝒱,
          ∃ g, Panel m.factorial a D g ∧ wsize (combinedWeight x) (F x - g) ≤ ε := by
  obtain ⟨r,L,hL,h⟩ := hf.exists
  obtain ⟨q,hq⟩ := h.exists
  let δ := ε/4/L^2
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨D,hD,hp⟩ := o.panel_atom (Nat.factorial_pos r) hk q hδ
  filter_upwards [hp] with m hm
  obtain ⟨b,hb,_,ht⟩ := hm
  refine ⟨_,inferInstance,agenda r.factorial b (k+1) q,L*D,by positivity,
    refineTag_positive _ _ label_positive,?_⟩
  filter_upwards [ht.filter_mono hv,hq _ (show 0 < √(ε/12) by positivity),
    o.combined_mass.filter_mono hv] with x hx hh hy
  obtain ⟨f,⟨A,ha,hA⟩,hf'⟩ := hh
  obtain ⟨g,hg,hu⟩ := assemble_rows (combined_nn x) hδ.le hx ha
  refine ⟨g,hg.raise (mul_le_mul_of_nonneg_right hA hD.le),?_⟩
  rw [energy_turn]
  refine combined_small hy he (g:=f) ?_ (cube.mpr fun i => ?_)
  · rw [energy_turn]
    refine hu.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.nn hA _) hδ.le).trans_eq ?_)
    exact mul_div_cancel₀ _ (by positivity)
  simpa only [Pi.sub_apply,abs_sub_comm] using cube.mp hf' i


end
end Linnik2.Cubes.Full.Half

end

/- SkeinPoint -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma profit_step {p w z f g : ℝ}
    (hp : |p-w*f| ≤ D*z) (hw : w ≤ D*z) (hd : 0 < δ) (hD : 0 ≤ D) (hz : 0 ≤ z) :
    2*(p*f)-w*f^2 ≤ 2*(p*g)-w*g^2 + D*δ*z + (D/δ+D)*(z*(f-g)^2) := by
  have ha : (p-w*f)*(f-g) ≤ D*z*|f-g| :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  have h : 2*|f-g| ≤ δ+(f-g)^2/δ := by
    rw [←sub_le_iff_le_add',le_div_iff₀ hd]
    nlinarith only [sq_nonneg (δ-|f-g|),sq_abs (f-g)]
  have hb := mul_le_mul_of_nonneg_left h (mul_nonneg hD hz)
  have hc := mul_le_mul_of_nonneg_right hw (sq_nonneg (f-g))
  rw [div_eq_mul_inv] at hb ⊢
  linarith only [ha,hb,hc]

lemma profit_close [NeZero X] {p w : ZMod X → ℝ}
    (hp : ∀ x, |p x-w x*f x| ≤ D*z x) (hw : ∀ x, w x ≤ D*z x)
    (hz : ∀ x, 0 ≤ z x) (hd : 0 < δ) (hD : 0 ≤ D)
    (g : ZMod X → ℝ) :
    profit p w f ≤ profit p w g + D*δ*(𝔼 x, z x) + (D/δ+D)*wsize z (f-g) := by
  simp only [profit,Model.pair,wsize,mul_expect,←expect_sub_distrib,←expect_add_distrib,
    Pi.sub_apply]
  exact expect_le_expect fun x _ => profit_step (hp x) (hw x) hd hD (hz x)


end
end Linnik2.Cubes.Full.Half

end

/- SkeinMass -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

abbrev localShare (l : (ZMod w)ˣ) (S : Selection) (x : Sample) := Crown.share l (S x)

lemma share01 (l : (ZMod w)ˣ) (S : Selection) (x : Sample) :
    0 ≤ localShare l S x ∧ localShare l S x ≤ 1 := by
  have h : 0 ≤ 𝔼 y : x.Space, Crown.color l y * Crown.P (wheel x.site.n.factorial * x.site.N) y :=
    expect_nonneg fun y _ => mul_nonneg (color_nn ..) (Crown.P_range y).1
  rcases h.eq_or_lt with he|hp
  · unfold localShare Crown.share
    rw [←he,div_zero]
    exact ⟨le_rfl,zero_le_one⟩
  exact Crown.share_range l (S x) hp

def jointLoad (l : (ZMod w)ˣ) (S : Selection) (α β : ℝ) : FieldAt :=
  fun x => color l * Crown.combo (P x.modulus) (liveWeight x) (S x) α β (localShare l S x)

def painted (l : (ZMod w)ˣ) : FieldAt := fun x => color l * liveWeight x

lemma paint_le (l : (ZMod w)ˣ) (x : Sample) (y : x.Space) :
    0 ≤ painted l x y ∧ painted l x y ≤ (w.totient:ℝ) * combinedWeight x y := by
  have hu : 0 ≤ liveWeight x y := raw_nn ..
  exact ⟨mul_nonneg (color_nn ..) hu,
    mul_le_mul (color_le ..) (le_add_of_nonneg_left (P_range y).1) hu (by positivity)⟩

lemma scale_charge {m p b t : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (ht : |m-t| ≤ 1)
    (α β : ℝ) : |(α + β*(m-t))*p - α*b| ≤ (|α| + |β|)*(p+b) := by
  have he := (abs_add_le α (β*(m-t))).trans (add_le_add (le_refl _)
    (show |β*(m-t)| ≤ |β| by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) ht))
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul α,abs_of_nonneg hp,abs_of_nonneg hb,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right he hp)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hb)


end
end Linnik2.Cubes.Full.Half

end

/- SkeinNorm -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma joint_abs (l : (ZMod w)ˣ) (S : Selection) (α β : ℝ) (x : Sample) (y : x.Space) :
    |jointLoad l S α β x y| ≤ (w.totient:ℝ)*(|α| + |β|)*combinedWeight x y := by
  obtain ⟨hl,hu⟩ := share01 l S x
  have hh : |Ink.mask (S x) y - localShare l S x| ≤ 1 := by
    unfold Ink.mask
    split <;> rw [abs_le] <;> constructor <;> linarith
  rw [jointLoad,Pi.mul_apply,abs_mul,abs_of_nonneg (color_nn l y),mul_assoc]
  exact mul_le_mul (color_le l y)
    (scale_charge (P_range y).1 (raw_nn _ _ y) hh α β) (abs_nonneg _) (Nat.cast_nonneg _)

def costNorm (w : ℕ) (α β D : ℝ) := (w.totient:ℝ)*(|α| + |β|) + w.totient*D + w.totient + 1

lemma cost_high (w : ℕ) (α β : ℝ) (hD : 0 ≤ D) : (w.totient:ℝ) < costNorm w α β D := by
  have h : 0 ≤ (w.totient:ℝ)*(|α| + |β|) + w.totient*D := by positivity
  unfold costNorm
  linarith only [h]

lemma joint_diff {f : x.Func} (l : (ZMod w)ˣ) (S : Selection) (α β : ℝ)
    (hf : f ∈ Cube x.Space D) (y : x.Space) :
    |jointLoad l S α β x y - painted l x y * f y| ≤ costNorm w α β D * combinedWeight x y := by
  have he := cube.mp hf y
  obtain ⟨hh,h⟩ := paint_le l x y
  have hu : |painted l x y * f y| ≤ (w.totient:ℝ)*D*combinedWeight x y := by
    rw [abs_mul,abs_of_nonneg hh,mul_right_comm]
    exact mul_le_mul h he (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (combined_nn x y))
  refine (abs_sub ..).trans ((add_le_add (joint_abs l S α β x y) hu).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (Nat.cast_nonneg w.totient)).trans (le_add_of_nonneg_right zero_le_one))
    (combined_nn x y)


end
end Linnik2.Cubes.Full.Half

end

/- SkeinPanel -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {a : J → Fin k → ℕ}

lemma Run.panel_joint [NeZero w] (o : Run s (t+1) neutral η)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel d) (hd : 0 < d) (α β : ℝ)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ g : x.Func, Panel d a D g → ∀ S,
      profit (jointLoad l S α β x) (painted l x) g ≤
        Crown.jointPrice α β (localShare l S x) + ε := by
  have hp := Crown.joint_primes l hd hw hk ha α β hD.le he
  have h : ∀ᶠ z in advances, ∀ u : J → z.Space → ℝ, (∀ i y, |u i y| ≤ D) →
      ∀ A : Set z.Space, 2 * (𝔼 y : z.Space, Crown.color l y * Crown.combo
        (P (wheel z.n.factorial*z.N)) (omegaW z.n.factorial (N:=z.N)) A α β (Crown.share l A) y *
        rowSum d a u y) ≤ Crown.jointPrice α β (Crown.share l A) +
        (𝔼 y : z.Space, Crown.color l y * omegaW z.n.factorial (N:=z.N) y * rowSum d a u y ^ 2) + ε := by
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
    filter_upwards [hp] with n hn
    filter_upwards [hn] with N hN
    exact fun _ ht => hN ht
  filter_upwards [o.lift h] with x hx g hg S
  obtain ⟨u,hu,rfl⟩ := hg
  rw [profit,sub_le_iff_le_add,add_right_comm]
  have hh : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
  unfold jointLoad painted
  rw [hh]
  exact hx u hu (S x)

lemma profit_tolerance (hC : 0 < C) (he : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ C*δ*3 + (C/δ+C)*η ≤ ε := by
  let δ := (ε/2/3)/C
  have hd : 0 < δ := by unfold δ; positivity
  have hh : 0 < C/δ+C := by positivity
  refine ⟨δ,(ε/2)/(C/δ+C),hd,by positivity,?_⟩
  rw [mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hC.ne']
  linarith


end
end Linnik2.Cubes.Full.Half

end

/- SkeinJoint -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

/-- The two-parameter local quadratic inequality on the full space of stable
signed sums, with the same constants as the forward-row inequality. -/
theorem StableBound.joint [NeZero w] (hf : StableBound 𝒱 (k+1) F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hk' : 16384 < k+1) (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (α β : ℝ) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, ∀ S, profit (jointLoad l S α β x) (painted l x) (F x) ≤
      Crown.jointPrice α β (localShare l S x) + ε := by
  obtain ⟨D,hD,hf'⟩ := hf.bounded hv
  have ht := cost_high w α β hD.le
  have hC := (Nat.cast_nonneg _).trans_lt ht
  obtain ⟨δ,η,hδ,hη,h⟩ := profit_tolerance hC (half_pos he)
  obtain ⟨m,⟨J,hJ,a,V,hV,ha,hm⟩,hq⟩ :=
    ((hf.panels hv hk hη).and (eventually_ge_atTop q)).exists
  have hp := o.panel_joint l (hw.trans (wheel_chain hq)) (Nat.factorial_pos m) α β
    hk' ha hV (half_pos he)
  unfold BoundedAt at hf'
  filter_upwards [hf',hm,hp.filter_mono hv,o.combined_mass.filter_mono hv] with x hu hv' hp' hx S
  obtain ⟨g,hg,hn⟩ := hv'
  have hb (y : x.Space) := (paint_le l x y).2.trans
    (mul_le_mul_of_nonneg_right ht.le (combined_nn x y))
  have h₁ := profit_close (joint_diff l S α β hu) hb (combined_nn x) hδ hC.le g
  have h₂ := mul_le_mul_of_nonneg_left hx (mul_pos hC hδ).le
  have h₃ := mul_le_mul_of_nonneg_left hn
    (add_nonneg (div_nonneg hC.le hδ.le) hC.le)
  linarith only [h₁,h₂,h₃,h,hp' g hg S]


end
end Linnik2.Cubes.Full.Half

end

/- FloeTrial -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

def multAt (c : Sample → ℝ) (F : FieldAt) : FieldAt := fun x => c x • F x

lemma StableBound.mult (hf : StableBound 𝒱 k F) (c : Sample → ℝ)
    (hD : 0 < D) (h : ∀ᶠ x in 𝒱, |c x| ≤ D) :
    StableBound 𝒱 k (multAt c F) := by
  apply hf.cover (q:=1) (G:=fun x _ => c x) hD
  filter_upwards [h] with x hx
  exact ⟨cube.mpr fun _ => hx,fun _ _ => rfl⟩

lemma StableBound.scale (hf : StableBound 𝒱 k F) (a : ℝ) :
    StableBound 𝒱 k (a • F) :=
  hf.mult (fun _ => a) (show 0 < |a|+1 by positivity)
    (Eventually.of_forall fun _ => le_add_of_nonneg_right zero_le_one)

def NearBest (𝒱 : Ultrafilter Sample) (k : ℕ) (U F : FieldAt) (ε : ℝ) :=
  StableBound 𝒱 k F ∧ ∀ G, StableBound 𝒱 k G →
    ∀ᶠ x in 𝒱, profit (U x) (liveWeight x) (G x) ≤ profit (U x) (liveWeight x) (F x) + ε

def HasBudget (𝒱 : Ultrafilter Sample) (k : ℕ) (U : FieldAt) :=
  ∃ C : ℝ, ∀ F, StableBound 𝒱 k F →
    ∀ᶠ x in 𝒱, profit (U x) (liveWeight x) (F x) ≤ C

lemma HasBudget.opt (hb : HasBudget 𝒱 k U) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (he : 0 < ε) : ∃ F, NearBest 𝒱 k U F ε := by
  obtain ⟨C,hb⟩ := hb
  by_contra! h
  have aux (n : ℕ) : ∃ F, StableBound 𝒱 k F ∧
      ∀ᶠ x in 𝒱, n*ε ≤ profit (U x) (liveWeight x) (F x) := by
    induction n with
    | zero =>
      have hu : StableBound 𝒱 k 1 := stable_one hv
      refine ⟨0,by simpa using hu.sub hu,Eventually.of_forall fun x => ?_⟩
      simp [profit,Model.pair,wsize]
    | succ n ih =>
      obtain ⟨F,hF,hf⟩ := ih
      obtain ⟨G,hg⟩ := not_forall.mp (fun z => h F ⟨hF,z⟩)
      obtain ⟨hG,hg'⟩ := not_imp.mp hg
      refine ⟨G,hG,?_⟩
      filter_upwards [hf,Ultrafilter.eventually_not.mpr hg'] with x hx hx'
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add_left hx _).trans (not_le.mp hx').le
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  obtain ⟨F,hF,hf⟩ := aux n
  obtain ⟨x,hx,hx'⟩ := (hf.and (hb _ hF)).exists
  exact ((div_lt_iff₀ he).mp hn).not_ge (hx.trans hx')


end
end Linnik2.Cubes.Full.Half

end

/- FloeMid -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma profit_middle [NeZero X] (p w f g : ZMod X → ℝ) :
    4*profit p w ((2:ℝ)⁻¹ • (f+g)) = 2*profit p w f + 2*profit p w g + wsize w (f-g) := by
  unfold profit Model.pair wsize
  simp only [mul_expect,←expect_sub_distrib,←expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma NearBest.diff (hf : NearBest 𝒱 k U F ε) (hg : NearBest 𝒱 k U G δ) :
    ∀ᶠ x in 𝒱, wsize (liveWeight x) (F x-G x) ≤ 2*(ε+δ) := by
  have hh := (hf.1.add hg.1).scale 2⁻¹
  filter_upwards [hf.2 _ hh,hg.2 _ hh] with x hx hy
  simp only [Pi.smul_apply,Pi.add_apply] at hx hy
  linarith only [hx,hy,profit_middle (U x) (liveWeight x) (F x) (G x)]

def goalErr (n : ℕ) : ℝ := 1/((n:ℝ)+1)

lemma goalErr_pos (n : ℕ) : 0 < goalErr n := by unfold goalErr;positivity

lemma goalErr_anti : Antitone goalErr := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

lemma goalErr_small (he : 0 < ε) : ∃ i, goalErr i ≤ ε := by
  obtain ⟨i,hi⟩ := exists_nat_gt (1/ε)
  refine ⟨i,(div_le_iff₀ (by positivity : (0:ℝ) < ↑i + 1)).mpr ?_⟩
  linarith only [(div_lt_iff₀ he).mp hi,he]


end
end Linnik2.Cubes.Full.Half

end

/- FloeChoose -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

def Lives (𝒱 : Ultrafilter Sample) (k : ℕ) (V : FieldAt) :=
  ∀ δ : ℝ, 0 < δ → ∃ F, StableBound 𝒱 k F ∧
    ∀ᶠ x in 𝒱, wsize (liveWeight x) (V x-F x) ≤ δ

def ReadsAt (𝒱 : Ultrafilter Sample) (k : ℕ) (U V : FieldAt) :=
  ∀ G, StableBound 𝒱 k G → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ x in 𝒱, |pair (U x-liveWeight x*V x) (G x)| ≤ ε

structure Represents (𝒱 : Ultrafilter Sample) (k : ℕ) (U V : FieldAt) : Prop where
  close : Lives 𝒱 k V
  reads : ReadsAt 𝒱 k U V

lemma HasBudget.choose (hb : HasBudget 𝒱 k U) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∃ V : FieldAt, ∀ δ : ℝ, 0 < δ → ∃ F, NearBest 𝒱 k U F δ ∧
      ∀ᶠ x in 𝒱, wsize (liveWeight x) (V x-F x) ≤ 4*δ := by
  choose f hf using fun n => hb.opt hv (goalErr_pos n)
  let R (x : Sample) (n : ℕ) := ∀ j : Fin (n+1),
    wsize (liveWeight x) (f n x-f j x) ≤ 4*goalErr j
  have hr (n : ℕ) : ∀ᶠ x in 𝒱, R x n := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [(hf n).diff (hf j.val)] with x hx
    linarith only [hx,goalErr_anti (Nat.le_of_lt_succ j.isLt : j.val ≤ n)]
  let a (x : Sample) := Nat.findGreatest (R x) x.modulus
  refine ⟨fun x => f (a x) x,?_⟩
  intro δ hδ
  obtain ⟨i,hi⟩ := goalErr_small hδ
  refine ⟨f i,⟨(hf i).1,fun G hG => ?_⟩,?_⟩
  · filter_upwards [(hf i).2 _ hG] with x hx
    exact hx.trans (by gcongr)
  filter_upwards [hr i,(o.space_tends.eventually (eventually_ge_atTop i)).filter_mono hv]
    with x hx hm
  have ha : i ≤ a x := Nat.le_findGreatest (P:=R x) hm hx
  have hh : R x (a x) := Nat.findGreatest_spec hm hx
  exact (hh ⟨i,Nat.lt_succ_of_le ha⟩).trans (mul_le_mul_of_nonneg_left hi (by norm_num))


end
end Linnik2.Cubes.Full.Half

end

/- FloeSlope -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma live_mean (x : Sample) : (𝔼 y, liveWeight x y) = 1 :=
  raw_mean (dvd_mul_right _ _)

lemma live_nn (x : Sample) (y : x.Space) : 0 ≤ liveWeight x y := raw_nn ..

lemma StableBound.energy (hf : StableBound 𝒱 k F) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x in 𝒱, wsize (liveWeight x) (F x) ≤ D^2 := by
  obtain ⟨D,hD,h⟩ := hf.bounded hv
  refine ⟨D,hD,?_⟩
  unfold BoundedAt at h
  filter_upwards [h] with x hx
  simpa only [live_mean,one_mul] using wsize_bounded (live_nn x) hx

lemma NearBest.line (hf : NearBest 𝒱 k U F (ρ^2)) (hg : StableBound 𝒱 k G)
    (hρ : 0 < ρ) (hs : ∀ᶠ x in 𝒱, wsize (liveWeight x) (G x) ≤ D^2) :
    ∀ᶠ x in 𝒱, |pair (U x-liveWeight x*F x) (G x)| ≤ ρ*(1+D^2) := by
  filter_upwards [hf.2 _ (hf.1.add (hg.scale ρ)),hf.2 _ (hf.1.add (hg.scale (-ρ))),hs]
    with x hx hy h
  simp only [Pi.add_apply,Pi.smul_apply,change_profit] at hx hy
  apply le_of_mul_le_mul_left _ hρ
  rw [← abs_of_pos hρ,←abs_mul,abs_of_pos hρ]
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg ρ)
  have ht : 0 ≤ ρ^2*(1+D^2) := by positivity
  exact abs_le.mpr ⟨by linarith only [hy,hh,ht],by linarith only [hx,hh,ht]⟩

lemma near_line {U V F G : x.Func} (hρ : 0 < ρ) (hD : 0 < D)
    (h : wsize (liveWeight x) G ≤ D^2)
    (hs : wsize (liveWeight x) (V-F) ≤ 4*ρ^2)
    (ha : |pair (U-liveWeight x*F) G| ≤ ρ*(1+D^2)) :
    |pair (U-liveWeight x*V) G| ≤ 2*ρ*(1+D^2) := by
  have hz : |pair (liveWeight x*(V-F)) G| ≤ 2*ρ*D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact (wcs (live_nn x) _ _).trans
      ((mul_le_mul hs h (wsize_nn (live_nn x) G) (by positivity)).trans_eq (by ring))
  rw [show U-liveWeight x*V=U-liveWeight x*F-liveWeight x*(V-F) by ring,Model.pair_sub]
  apply (abs_sub _ _).trans
  linarith only [ha,hz,mul_nonneg hρ.le (sq_nonneg (1-D))]


end
end Linnik2.Cubes.Full.Half

end

/- FloeRepresent -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

theorem HasBudget.represent (hb : HasBudget 𝒱 k U) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∃ V, Represents 𝒱 k U V := by
  obtain ⟨V,hV⟩ := hb.choose hv
  refine ⟨V,?_,?_⟩
  · intro δ hδ
    obtain ⟨F,hF,h⟩ := hV _ (show 0 < δ/4 by positivity)
    exact ⟨F,hF.1,by simpa only [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] using h⟩
  intro G hG ε he
  obtain ⟨D,hD,h⟩ := hG.energy hv
  let ρ := ε/(2*(1+D^2))
  have hρ : 0 < ρ := by unfold ρ;positivity
  obtain ⟨F,hF,hf⟩ := hV _ (pow_pos hρ 2)
  filter_upwards [h,hf,hF.line hG hρ h] with x hx hy hz
  exact (near_line hρ hD hx hy hz).trans_eq (by
    rw [mul_comm 2 ρ,mul_assoc]
    exact div_mul_cancel₀ _ (by positivity))

lemma painted_neutral (x : Sample) : painted neutral x = liveWeight x := by
  rw [painted,color_trivial,one_mul]

lemma subset_budget (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (hk' : 16384 < k+1)
    (S : Selection) : HasBudget 𝒱 (k+1) (jointLoad neutral S 0 1) := by
  refine ⟨4,fun F hF => ?_⟩
  filter_upwards [hF.joint hv hk hk' neutral (q:=1) (one_dvd _) 0 1 zero_lt_one] with x hx
  rw [← painted_neutral]
  apply (hx S).trans
  unfold Crown.jointPrice
  nlinarith only [sq_nonneg (localShare neutral S x - 1/2)]


end
end Linnik2.Cubes.Full.Half

end

/- FloeTotal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

abbrev totalResidue : FieldAt := fun x => x.signal
def primeField : FieldAt := fun x => P x.modulus

variable {r : ℕ} (o₀ : Run s (k+1) neutral η)

lemma Run.total_close (hv : (𝒱 : Filter Sample) ≤ o₀.models) :
    Lives 𝒱 (k+1) totalResidue := by
  intro δ hδ
  obtain ⟨Q,U,D,hD,hu⟩ := o₀.close_train hδ
  have h : FromTrain 𝒱 s (k+1) U := by
    refine ⟨Q,1,D,hD,?_⟩
    filter_upwards [hu.filter_mono hv] with x hx
    exact ⟨U x,0,hx.1,hx.2.1,shade_start ..,by funext y;simp [shadeOff]⟩
  exact ⟨U,h.stable hv,(hu.filter_mono hv).mono fun _ hx => hx.2.2⟩

lemma Run.panel_read (a : J → Fin (k+1) → ℕ)
    (ha : ∀ i j, 0 < a i j) (m : ℕ) (hD : 0 < D) (he : 0 < ε) :
    ∀ᶠ x in o₀.models, ∀ f : x.Func, Panel m.factorial a D f →
      |pair (x.err neutral) f| ≤ ε := by
  let c := ∑ i, ∑ j, a i j
  have hc (i : J) (j : Fin (k+1)) : 0 < a i j ∧ a i j ≤ c := by
    refine ⟨ha i j,?_⟩
    exact (single_le_sum (f:=a i) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f:=fun t => ∑ j, a t j) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have hD' : 0 < (Nat.totient 1:ℝ)*D := by simpa using hD
  have h : 0 < ε/((Fintype.card J:ℝ)+1) := by positivity
  filter_upwards [o₀.access (block_reads 1 m (k+1) c hD' h)] with x hx f hf
  obtain ⟨u,hu,rfl⟩ := hf
  have hh : Reads m (k+1) c ((Nat.totient 1:ℝ)*D)
      (ε/((Fintype.card J:ℝ)+1)) (x.err neutral) := hx
  simpa only [color_trivial,one_mul] using
    Reads.read_shade (l:=neutral) he (one_dvd _) (one_dvd _) hh hc u hu

lemma neutral_error (x : Sample) :
    x.err neutral = primeField x-liveWeight x-liveWeight x*totalResidue x := by
  funext y
  simp only [Sample.err,errorSignal,localPrime,localWheel,Pi.mul_apply,Pi.sub_apply,
    color_trivial,Pi.one_apply,one_mul]
  rw [show liveWeight x = omegaW x.level.factorial (N:=x.period) from funext wheelRaw_eq]
  rfl

lemma Run.total_energy : ∀ᶠ x in o₀.models, wsize (liveWeight x) (totalResidue x) ≤ 5 := by
  filter_upwards [o₀.budget] with x hx
  rw [show liveWeight x = omegaW x.level.factorial (N:=x.period) from funext wheelRaw_eq,←gray]
  exact hx.upper.trans (by linarith only [o₀.upper])


end
end Linnik2.Cubes.Full.Half

end

/- FloeCost -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma split_combined (x : Sample) (f : x.Func) :
    wsize (combinedWeight x) f = wsize (primeField x) f + wsize (liveWeight x) f := by
  simp only [combinedWeight,primeField,wsize,Pi.add_apply,add_mul,expect_add_distrib]

lemma prime_nn (x : Sample) (y : x.Space) : 0 ≤ primeField x y := (P_range _).1

lemma total_gap {f : x.Func} (hb : (𝔼 y, primeField x y) ≤ 2)
    (he : wsize (liveWeight x) (totalResidue x) ≤ 5)
    (hr : 0 < ρ) (hf : wsize (combinedWeight x) f ≤ ρ^2) :
    |pair (x.err neutral) f| ≤ 6*ρ := by
  rw [split_combined] at hf
  have hp := (le_add_of_nonneg_right (wsize_nn (live_nn x) _)).trans hf
  have hw := (le_add_of_nonneg_left (wsize_nn (prime_nn x) _)).trans hf
  have bound {C : ℝ} {w g : x.Func} (hn : ∀ y, 0 ≤ w y) (hu : wsize w f ≤ ρ^2)
      (hc : 0 ≤ C) (hg : wsize w g ≤ C^2) : |pair (w*g) f| ≤ C*ρ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    exact (wcs hn _ _).trans (mul_le_mul hg hu (wsize_nn hn f) (sq_nonneg C))
  have hp' := bound (g:=1) (prime_nn x) hp zero_le_two (by
    simp only [wsize,Pi.one_apply,one_pow,mul_one];linarith only [hb])
  have hw' := bound (g:=1) (live_nn x) hw zero_le_one (by simp [wsize,live_mean])
  have hv' := bound (g:=totalResidue x) (live_nn x) hw
    (by norm_num : (0:ℝ) ≤ 3) (by linarith only [he])
  rw [mul_one] at hp' hw'
  rw [neutral_error,Model.pair_sub,Model.pair_sub]
  exact (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add hp' hw')) hv').trans_eq
    (by ring))


end
end Linnik2.Cubes.Full.Half

end

/- FloeRecover -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

theorem Run.total_rep (o₀ : Run s (k+1) neutral η) (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    Represents 𝒱 (k+1) (primeField-liveWeight) totalResidue := by
  refine ⟨o₀.total_close hv,?_⟩
  intro G hg ε he
  have hp : 0 < ε/12 := by positivity
  obtain ⟨m,J,hJ,a,D,hD,ha,h⟩ := (hg.panels hv hk (pow_pos hp 2)).exists
  filter_upwards [h,(o₀.panel_read a ha m hD (half_pos he)).filter_mono hv,
    o₀.prime_two hv,o₀.total_energy.filter_mono hv] with x hx hh hb hz
  obtain ⟨g,hg,hg'⟩ := hx
  have h₁ := total_gap hb hz hp hg'
  have h₂ := hh g hg
  rw [Pi.sub_apply,← neutral_error]
  have h₃ : pair (x.err neutral) (G x-g) = pair (x.err neutral) (G x)-pair (x.err neutral) g := by
    simp only [Model.pair,Pi.sub_apply,mul_sub,expect_sub_distrib]
  rw [h₃] at h₁
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩


end
end Linnik2.Cubes.Full.Half

end

/- ReedLives -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma StableBound.lives (hf : StableBound 𝒱 k F) : Lives 𝒱 k F := by
  intro δ hδ
  exact ⟨F,hf,Eventually.of_forall fun _ => by simpa [wsize] using hδ.le⟩

lemma cost_add [NeZero X] (hz : ∀ y, 0 ≤ z y) (f g : ZMod X → ℝ) :
    wsize z (f+g) ≤ 2*wsize z f + 2*wsize z g := by
  simp only [wsize,mul_expect,←expect_add_distrib,Pi.add_apply]
  refine expect_le_expect fun y _ => ?_
  linarith only [mul_nonneg (hz y) (sq_nonneg (f y-g y))]

lemma Lives.add (hf : Lives 𝒱 k F) (hg : Lives 𝒱 k G) : Lives 𝒱 k (F+G) := by
  intro δ hδ
  have hh : 0 < δ/4 := by positivity
  obtain ⟨f,hf',h₁⟩ := hf _ hh
  obtain ⟨g,hg',h₂⟩ := hg _ hh
  refine ⟨f+g,hf'.add hg',?_⟩
  filter_upwards [h₁,h₂] with x hx hy
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact (cost_add (live_nn x) _ _).trans (by linarith only [hx,hy])

lemma Lives.mult (hf : Lives 𝒱 k F) (c : Sample → ℝ)
    (hD : 0 < D) (h : ∀ᶠ x in 𝒱, |c x| ≤ D) : Lives 𝒱 k (multAt c F) := by
  intro δ hδ
  obtain ⟨f,hf',hu⟩ := hf _ (div_pos hδ (pow_pos hD 2))
  refine ⟨multAt c f,hf'.mult c hD h,?_⟩
  filter_upwards [h,hu] with x hx hy
  have hh : (c x)^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [multAt,multAt,←smul_sub,wsize_smul]
  exact (mul_le_mul hh hy (wsize_nn (live_nn x) _) (sq_nonneg _)).trans_eq
    (mul_div_cancel₀ _ (by positivity))


end
end Linnik2.Cubes.Full.Half

end

/- ReedRules -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma Represents.add (hf : Represents 𝒱 k U F) (hg : Represents 𝒱 k V G) :
    Represents 𝒱 k (U+V) (F+G) := by
  refine ⟨hf.close.add hg.close,?_⟩
  intro H hH ε he
  filter_upwards [hf.reads H hH _ (half_pos he),hg.reads H hH _ (half_pos he)] with x hx hy
  rw [Pi.add_apply,Pi.add_apply,mul_add,add_sub_add_comm]
  simp only [Model.pair,Pi.add_apply,add_mul,expect_add_distrib]
  exact (abs_add_le ..).trans ((add_le_add hx hy).trans_eq (add_halves _))

lemma Represents.mult (hf : Represents 𝒱 k U F) (c : Sample → ℝ)
    (hD : 0 < D) (h : ∀ᶠ x in 𝒱, |c x| ≤ D) :
    Represents 𝒱 k (multAt c U) (multAt c F) := by
  refine ⟨hf.close.mult c hD h,?_⟩
  intro H hH ε he
  filter_upwards [hf.reads _ (hH.mult c hD h) ε he] with x hx
  rw [multAt,multAt,mul_smul_comm,←smul_sub,Model.pair_symm,Model.pair_right,Model.pair_symm]
  rwa [multAt,Model.pair_right] at hx

lemma Represents.scale (hf : Represents 𝒱 k U F) (a : ℝ) :
    Represents 𝒱 k (a • U) (a • F) :=
  hf.mult (fun _ => a) (show 0 < |a|+1 by positivity)
    (Eventually.of_forall fun _ => le_add_of_nonneg_right zero_le_one)

lemma Represents.sub (hf : Represents 𝒱 k U F) (hg : Represents 𝒱 k V G) :
    Represents 𝒱 k (U-V) (F-G) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma represents_one (hv : (𝒱 : Filter Sample) ≤ o.models) : Represents 𝒱 k liveWeight 1 := by
  refine ⟨(stable_one hv).lives,?_⟩
  intro G _ ε he
  exact Eventually.of_forall fun x => by simpa [Model.pair] using he.le


end
end Linnik2.Cubes.Full.Half

end

/- ReedPiece -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

abbrev totalDensity : FieldAt := totalResidue+1

def portion (S : Selection) : FieldAt :=
  fun x y => Ink.mask (S x) y * primeField x y

lemma Represents.times_share (hf : Represents 𝒱 k U F)
    (l : (ZMod w)ˣ) (S : Selection) :
    Represents 𝒱 k (multAt (localShare l S) U) (multAt (localShare l S) F) := by
  refine hf.mult _ zero_lt_one (Eventually.of_forall fun x => ?_)
  rw [abs_of_nonneg (share01 l S x).1]
  exact (share01 l S x).2

lemma Run.prime_rep (o₀ : Run s (k+1) neutral η) (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) :
    Represents 𝒱 (k+1) primeField totalDensity := by
  simpa only [sub_add_cancel] using (o₀.total_rep hv hk).add (represents_one hv)

lemma portion_id (S : Selection) :
    jointLoad neutral S 0 1 + multAt (localShare neutral S) primeField = portion S := by
  funext x y
  simp only [jointLoad,Crown.combo,multAt,portion,primeField,color_trivial,Pi.add_apply,
    Pi.mul_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Run.portion_rep (o₀ : Run s (k+1) neutral η) (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (S : Selection) :
    ∃ V, Represents 𝒱 (k+1) (portion S) V := by
  obtain ⟨V,hV⟩ := (subset_budget hv hk o₀.depth S).represent hv
  have hh := hV.add ((o₀.prime_rep hv hk).times_share neutral S)
  rw [portion_id] at hh
  exact ⟨_,hh⟩


end
end Linnik2.Cubes.Full.Half

end

/- ReedCenter -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

/-- Each residue uses its own share, with the same pair of representing
signals across all classes. -/
def mixAt (l : (ZMod w)ˣ) (S : Selection) (α β : ℝ) (V : FieldAt) : FieldAt :=
  α • totalResidue + β • (V - multAt (localShare l S) totalDensity)

def mixLoad (l : (ZMod w)ˣ) (S : Selection) (α β : ℝ) : FieldAt :=
  α • (primeField-liveWeight) + β • (portion S - multAt (localShare l S) primeField)

lemma mix_load_eq (l : (ZMod w)ˣ) (S : Selection) (α β : ℝ) (x : Sample) :
    color l * mixLoad l S α β x = jointLoad l S α β x := by
  unfold jointLoad
  congr 1
  funext y
  simp only [mixLoad,primeField,portion,multAt,Crown.combo,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

lemma Represents.mix (h : Represents 𝒱 (k+1) (portion S) V)
    {o₀ : Run s (k+1) neutral η} (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (l : (ZMod w)ˣ) (α β : ℝ) :
    Represents 𝒱 (k+1) (mixLoad l S α β) (mixAt l S α β V) :=
  ((o₀.total_rep hv hk).scale α).add
    ((h.sub ((o₀.prime_rep hv hk).times_share l S)).scale β)


end
end Linnik2.Cubes.Full.Half

end

/- ReedLocal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

def dye (l : (ZMod w)ˣ) : FieldAt := fun _ => color l

lemma StableBound.dye_mul [NeZero w] (hf : StableBound 𝒱 k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (l : (ZMod w)ˣ)
    (hw : w ∣ wheel q.factorial) : StableBound 𝒱 k (dye l * F) := by
  refine hf.cover (q:=q) (D:=w.totient) (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))) ?_
  filter_upwards [(o.tends.eventually (eventually_ge_atTop q)).filter_mono hv] with x hx
  have hh : w ∣ x.modulus :=
    (hw.trans (wheel_chain hx)).trans (dvd_mul_right _ _)
  exact ⟨color_cube l,inv_widen hw (color_inv l hh)⟩

lemma local_gain (x : Sample) (l : (ZMod w)ˣ) (p v f : x.Func) :
    wsize (painted l x) v = profit (color l*p) (painted l x) f -
      2*pair (p-liveWeight x*v) (color l*f) + wsize (painted l x) (v-f) := by
  simp only [profit,painted,wsize,Model.pair,Pi.sub_apply,Pi.mul_apply,
    mul_expect,←expect_sub_distrib,←expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

lemma painted_size (x : Sample) (l : (ZMod w)ˣ) (f : x.Func) :
    wsize (painted l x) f ≤ (w.totient:ℝ) * wsize (liveWeight x) f := by
  refine wmono (fun y => ?_) f
  exact mul_le_mul_of_nonneg_right (color_le l y) (live_nn x y)


end
end Linnik2.Cubes.Full.Half

end

/- ReedBound -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η}

theorem Represents.covariance [NeZero w] (hV : Represents 𝒱 (k+1) (portion S) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (l : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (α β : ℝ) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, wsize (painted l x) (mixAt l S α β V x) ≤
      Crown.jointPrice α β (localShare l S x) + ε := by
  have h := hV.mix hv hk l α β
  have h₄ : 0 < ε/4 := by positivity
  have ht : 0 < (w.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  obtain ⟨F,hF,hf⟩ := h.close _ (div_pos h₄ ht)
  filter_upwards [hf,h.reads _ (hF.dye_mul hv l hw) _ h₄,hF.joint hv hk o₀.depth l hw α β h₄]
    with x hx hh hp
  rw [local_gain x l (mixLoad l S α β x) _ (F x),mix_load_eq]
  have he' := (painted_size x l _).trans (mul_le_mul_of_nonneg_left hx ht.le)
  rw [mul_div_cancel₀ _ ht.ne'] at he'
  rw [Pi.mul_apply,dye] at hh
  linarith only [hp S,(abs_le.mp hh).1,he']

/-- Uniform in the sense that V is chosen before the classes and linear
combinations. The threshold in the ultrafilter may depend on the class. -/
theorem Run.joint_density (o₀ : Run s (k+1) neutral η)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (S : Selection) :
    ∃ V, Represents 𝒱 (k+1) (portion S) V ∧
      ∀ {q w : ℕ} [NeZero w] (l : (ZMod w)ˣ), w ∣ wheel q.factorial →
      ∀ α β : ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in 𝒱, wsize (painted l x) (mixAt l S α β V x) ≤
        Crown.jointPrice α β (localShare l S x) + ε := by
  obtain ⟨V,hV⟩ := o₀.portion_rep hv hk S
  exact ⟨V,hV,fun l hw _ _ _ he => hV.covariance hv hk l hw _ _ he⟩


end
end Linnik2.Cubes.Full.Half

end

/- OakPoint -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma fourth_charge_cut {a u : ℝ} (hr : 0 < ρ) (ha : 1 ≤ a) (hb : 1 ≤ ρ*a) :
    2*a*u^2 ≤ ρ*(u^4+a^4) := by
  have hh := mul_le_mul_of_nonneg_right hb (mul_nonneg (zero_le_one.trans ha) (sq_nonneg u))
  linarith only [hh,mul_nonneg hr.le (sq_nonneg (u^2-a^2))]

lemma fourth_cut {u v a b : ℝ} (hr : 0 < ρ) (hB : 1 ≤ B) (hρ : 1 ≤ ρ*B)
    (hv : |v| ≤ D) :
    (1+a)*(u-(if b ≤ B then 1 else 0)*v)^2 ≤
      (1+B)*(u-v)^2 + 2*D^2*|a-b| + ρ*(u^4+a^4+b^4) := by
  have hb : 0 ≤ 1+B := by linarith
  have h₁ := mul_nonneg hb (sq_nonneg (u-v))
  have h₂ : 0 ≤ 2*D^2*|a-b| := by positivity
  have h₃ : 0 ≤ ρ*(u^4+a^4+b^4) := by positivity
  split
  · next h =>
    rw [one_mul]
    rcases le_total a B with h'|h'
    · linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h' (sq_nonneg (u-v))]
    have h₄ := fourth_charge_cut (u:=u) hr (hB.trans h')
      (hρ.trans (mul_le_mul_of_nonneg_left h' hr.le))
    have hd : v^2 ≤ D^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
    have ht : (a-B)*v^2 ≤ |a-b| *D^2 := mul_le_mul
      ((sub_le_sub_left h _).trans (le_abs_self _)) hd (sq_nonneg _) (abs_nonneg _)
    linarith only [h₄,ht,mul_nonneg (sub_nonneg.mpr h') (sq_nonneg (u+v)),
      mul_nonneg (zero_le_one.trans hB) (sq_nonneg u),mul_nonneg hr.le (show 0 ≤ b^4 by positivity)]
  · next h =>
    rw [zero_mul,sub_zero]
    rcases le_total a b with h'|h'
    · have h₄ := fourth_charge_cut (u:=u) hr (hB.trans (not_le.mp h).le)
        (hρ.trans (mul_le_mul_of_nonneg_left (not_le.mp h).le hr.le))
      linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_right h' (sq_nonneg u),
        mul_le_mul_of_nonneg_right (hB.trans (not_le.mp h).le) (sq_nonneg u),
        mul_nonneg hr.le (show 0 ≤ a^4 by positivity)]
    have ht := (not_le.mp h).le.trans h'
    have h₄ := fourth_charge_cut (u:=u) hr (hB.trans ht) (hρ.trans (mul_le_mul_of_nonneg_left ht hr.le))
    linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_right (hB.trans ht) (sq_nonneg u),
      mul_nonneg hr.le (show 0 ≤ b^4 by positivity)]


end
end Linnik2.Cubes.Full.Half

end

/- OakWheel -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

def sieveCut (q d h : ℕ) (B : ℝ) : FieldAt :=
  fun x => clipTop (B/2) (terrain q x.modulus d h)

lemma StableBound.sieveCut_mul (hf : StableBound 𝒱 k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (q d h : ℕ) (B : ℝ) :
    StableBound 𝒱 k (sieveCut q d h B * F) := by
  refine hf.cover (q:=q) zero_lt_one ?_
  filter_upwards [(o.tends.eventually_ge_atTop q).filter_mono hv] with x hx
  refine ⟨clipTop_cap ..,fun y z => ?_⟩
  have hh : wheel q.factorial ∣ x.modulus := (wheel_chain hx).trans (dvd_mul_right _ _)
  rw [sieveCut,clipTop,clipTop,terrain_inv hh d h y z]

lemma Run.both_terrain (o : Run s (t+1) neutral η) (hd : 0 < d) (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, ∀ᶠ x in o.models,
      (𝔼 y, ground d h x y ^ 4) ≤ C ∧ (𝔼 y, terrain q x.modulus d h y ^ 4) ≤ C := by
  obtain ⟨C,hC,hm⟩ := Strong.Origin.flat_moment hd hh (by decide : 4 ≤ 8)
  refine ⟨C,hC,fun q => ?_⟩
  refine o.on_ring (P₀:=fun n X [_] => (𝔼 y, terrain n X d h y ^ 4) ≤ C ∧
    (𝔼 y, terrain q X d h y ^ 4) ≤ C) ?_
  filter_upwards [eventually_ge_atTop q] with n hn
  filter_upwards [hm n,hm q] with X hx hx'
  intro _ hw
  exact ⟨hx hw,hx' ((wheel_chain hn).trans hw)⟩


end
end Linnik2.Cubes.Full.Half

end

/- OakMean -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma fourth_average [NeZero X] (f g a b : ZMod X → ℝ)
    (hr : 0 < ρ) (hB : 1 ≤ B) (hρ : 1 ≤ ρ*B) (hg : g ∈ Cube (ZMod X) D) :
    wsize (1+a) (f-clipTop (B/2) b * g) ≤
      (1+B)*Model.size (f-g) + 2*D^2*Model.mass (a-b) +
      ρ*((𝔼 x, f x^4)+(𝔼 x, a x^4)+(𝔼 x, b x^4)) := by
  simp only [wsize,Model.size,Model.mass,Pi.add_apply,Pi.sub_apply,Pi.one_apply,
    Pi.mul_apply,clipTop,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ←expect_add_distrib,mul_expect]
  exact expect_le_expect fun x _ => fourth_cut hr hB hρ (cube.mp hg x)

lemma fourth_choice (he : 0 < ε) (hA : 0 < A) (hC : 0 < C) :
    ∃ ρ B δ : ℝ, 0 < ρ ∧ 1 ≤ B ∧ 1 ≤ ρ*B ∧ 0 < δ ∧
      (1+B)*δ + ε/3 + ρ*(A+C+C) ≤ ε := by
  let ρ := ε/3/(A+C+C)
  have hr : 0 < ρ := by unfold ρ;positivity
  let B := max 1 ρ⁻¹
  have hB : 1 ≤ B := le_max_left ..
  have hB' := zero_lt_one.trans_le hB
  have h₁ : ρ*(A+C+C) = ε/3 := div_mul_cancel₀ _ (by positivity)
  have h₂ : 1 ≤ ρ*B := by
    rw [←mul_inv_cancel₀ hr.ne']
    exact mul_le_mul_of_nonneg_left (le_max_right ..) hr.le
  refine ⟨ρ,B,ε/3/(1+B),hr,hB,h₂,by positivity,?_⟩
  rw [mul_div_cancel₀ _ (by positivity : (1+B) ≠ 0),h₁]
  linarith only


end
end Linnik2.Cubes.Full.Half

end

/- OakStride -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

variable {T : Envelope}

lemma stable_of_shape (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hh : 0 < h)
    (hf : ∀ᶠ x in 𝒱, ProbeShape x.modulus d h k T (F x)) : StableBound 𝒱 k F := by
  filter_upwards [eventually_ge_atTop d] with r hr
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hd hr
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos r : 0 < d*b)
  let : NeZero b := ⟨hb'.ne'⟩
  let a : Unit → Fin k → ℕ := fun _ _ => h
  let J := Unit × WordSpace b k
  let c := h*2^(d*b)
  have ha (i : J) (j : Fin k) : 0 < refineTag d b a i j ∧ refineTag d b a i j ≤ c :=
    tags_ok hd hh i.2 j
  have hR := T.pos
  refine ⟨Fintype.card J*T.radius,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop T.index,eventually_ge_atTop 1]
    with m hm hi hm'
  intro ε he
  filter_upwards [hf,(o.space_tends.eventually (split_close a hd hb' hR he)).filter_mono hv]
    with x hx hX
  obtain ⟨u,hu,z,hz,hi',he'⟩ := hx
  let u' : Unit → x.Func := fun _ => u
  have hu' (i : Unit) (y : x.Space) : |u' i y| ≤ T.radius := cube.mp hu y
  let v := rowSum (d*b) (refineTag d b a) (share b k u')
  have hh' : signedBound Unit (d*b) k m (Fintype.card J*T.radius) v :=
    signed_row hm' (fun i j => (ha i j).1) (fun i j => (ha i j).2.trans hm)
      hR (share_bound hu')
  have h₁ := hh'.cover zero_lt_one hz (inv_widen (wheel_chain hi) hi')
  rw [one_mul] at h₁
  rw [hb]
  refine ⟨_,h₁,?_⟩
  have heq : strideTest x.modulus d k h u = rowSum d a u' := by
    funext y
    simp only [rowSum,Fintype.sum_unique]
    rfl
  rw [he',heq,←mul_sub]
  simpa only [one_mul] using cube_mult hz (cube.mpr (hX u' hu') :
    rowSum d a u'-v ∈ Cube x.Space ε)


end
end Linnik2.Cubes.Full.Half

end

/- OakForward -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma StableBound.step (hf : StableBound 𝒱 k F)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (h : ℕ) :
    StableBound 𝒱 k (forward d h F) := by
  filter_upwards [hf] with r h₁
  obtain ⟨B,hB,hb⟩ := h₁
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with m hm hm'
  intro ε he
  filter_upwards [hm ε he,(o.span hd).filter_mono hv] with x hx hs
  let : NeZero (span d x.modulus) := ⟨hs.ne'⟩
  obtain ⟨f,hf',hu⟩ := hx
  exact ⟨_,hf'.after hm' (ray x.modulus d h),by rw [forward,←map_sub];exact cube_shift _ hu⟩

lemma DeepShape.stable_near (hU : DeepShape o d h U)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hd : 0 < d) (hh : 0 < h)
    (k : ℕ) (he : 0 < ε) :
    ∃ F : FieldAt, StableBound 𝒱 k F ∧ ∀ᶠ x in 𝒱, Model.size (U x-F x) ≤ ε := by
  obtain ⟨T,hT⟩ := hU.close k ε he
  let R (x : Sample) (g : x.Func) := ProbeShape x.modulus d h k T g ∧ Model.size (U x-g) ≤ ε
  let F : FieldAt := fun x => if h : ∃ f, R x f then h.choose else 0
  have hF : ∀ᶠ x in 𝒱, R x (F x) := by
    filter_upwards [hT.filter_mono hv] with x hx
    rw [show F x = hx.choose from dite_eq_left hx]
    exact hx.choose_spec
  exact ⟨F,stable_of_shape hv hd hh (hF.mono fun _ hx => hx.1),hF.mono fun _ hx => hx.2⟩


end
end Linnik2.Cubes.Full.Half

end

/- OakMetric -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

theorem DeepShape.near_metric (hU : DeepShape o b j U) (hU' : HasMoment o U 4)
    (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hb : 0 < b) (hj : 0 < j) (hd : 0 < d) (hh : 0 < h) (k : ℕ) (he : 0 < ε) :
    ∃ F : FieldAt, StableBound 𝒱 k F ∧ ∀ᶠ x in 𝒱,
      wsize (1+ground d h x) (U x-F x) ≤ ε := by
  obtain ⟨C,hC,hc⟩ := o.both_terrain hd hh
  obtain ⟨A,hA,ha⟩ := hU'
  obtain ⟨ρ,B,δ,hr,hB,hρ,hδ,h₀⟩ := fourth_choice he hA hC
  obtain ⟨F,hF,hf⟩ := hU.stable_near hv hb hj k hδ
  obtain ⟨D,hD,hu⟩ := hF.bounded hv
  obtain ⟨q,hq⟩ := (o.ground_approx hd hh (by positivity : 0 < ε/3/(2*D^2))).exists
  refine ⟨_,hF.sieveCut_mul hv q d h B,?_⟩
  unfold BoundedAt at hu
  filter_upwards [hu,hf,ha.filter_mono hv,(hc q).filter_mono hv,hq.filter_mono hv]
    with x hx hy hz hc' hm
  rw [Pi.mul_apply,sieveCut]
  refine (fourth_average _ _ _ _ hr hB hρ hx).trans (le_trans ?_ h₀)
  have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*D^2)
  rw [mul_div_cancel₀ _ (by positivity : (2*D^2) ≠ 0)] at h₁
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (by linarith only [hB])) h₁)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hz hc'.1) hc'.2) hr.le)


end
end Linnik2.Cubes.Full.Half

end

/- OakSizes -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β ρ σ : ℝ} {S : Selection} {x : Sample}

lemma Lives.energy (hF : Lives 𝒱 k F) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x in 𝒱, wsize (liveWeight x) (F x) ≤ D := by
  obtain ⟨G,hG,h⟩ := hF 1 zero_lt_one
  obtain ⟨R,hR,hg⟩ := hG.energy hv
  refine ⟨2+2*R^2,by positivity,?_⟩
  filter_upwards [h,hg] with x hx hy
  have hh := cost_add (live_nn x) (F x-G x) (G x)
  rw [sub_add_cancel] at hh
  linarith only [hx,hy,hh]

lemma portion_range (S : Selection) (x : Sample) (y : x.Space) :
    0 ≤ portion S x y ∧ portion S x y ≤ primeField x y := by
  unfold portion Ink.mask
  split <;> simp [prime_nn]

lemma prime_ray_size (S : Selection) (x : Sample) (d h : ℕ) :
    Model.size (shift (-(ray x.modulus d h)) (portion S x)) ≤
      𝔼 y, rawPrime d h neutral x y ^ 2 := by
  have h (y : x.Space) : rawPrime d h neutral x y = shift (-(ray x.modulus d h)) (primeField x) y := by
    rw [rawPrime,primeRay,color_trivial,mul_one]
    rfl
  refine expect_le_expect fun y _ => ?_
  rw [h]
  exact pow_le_pow_left₀ (shift_positive _ (fun z => (portion_range S x z).1) _)
    (expect_le_expect fun i _ => (portion_range S x _).2) _

lemma metric_small (x : Sample) (d h : ℕ) (f : x.Func) :
    wsize (1+ground d h x) f = Model.size f + wsize (ground d h x) f := by
  simp only [wsize,Model.size,Pi.add_apply,Pi.one_apply,add_mul,one_mul,expect_add_distrib]


end
end Linnik2.Cubes.Full.Half

end
