import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U32
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger033 for the common LinnikFiveUnconditional environment.

/- SpireGrowth -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

lemma ratio (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : a < b) :
    ∀ᶠ k : ℕ in atTop, m*a^k ≤ b^k := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (a:ℝ) < b := by exact_mod_cast hb
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div ha').mpr hb')).eventually_ge_atTop (m:ℝ)] with k hk
  rw [div_pow,le_div_iff₀ (by positivity)] at hk
  exact_mod_cast hk

def height (k : ℕ) := (16:ℕ)^k
lemma height_pos (k : ℕ) : 0 < height k := by unfold height; positivity

lemma height_grows : Tendsto height atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma outer_exp (p : ScreenOp) :
    ∀ᶠ k : ℕ in atTop, (p.polish k).expense 1 * lowFee (2*k) ≤ lowFee k := by
  obtain ⟨m,_,hm⟩ := total_bound p
  filter_upwards [ratio (m+1) (by decide : 0 < 3) (by decide : 3 < 4)] with k hk
  have hk' : m*3^k+2^k ≤ 2^(2*k) := by
    rw [pow_mul (2:ℕ)]
    rw [add_mul,one_mul] at hk
    exact (Nat.add_le_add_left (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k) _).trans hk
  have hi := (p.polish k).expense_ge
  have h : (p.polish k).expense 1 ≤ 2^(m*3^k) := by linarith only [hm k,hi]
  refine (mul_le_mul_of_nonneg_right h (lowFee_pos _).le).trans ?_
  simp only [lowFee,inv_pow,←div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),←pow_add]
  exact pow_le_pow_right₀ (by norm_num) hk'


end ScreenOp

end
end Linnik2.Mesa

end

/- SpireWeight -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function ZMod
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

namespace ScreenOp
variable {p p₀ p₁ : ScreenOp} {x y z₀ t₀ : ℝ}

lemma both_exp (p q : ScreenOp) :
    ∀ᶠ k : ℕ in atTop, (p.rest q k).expense 1 ≤ 2^height k := by
  obtain ⟨m,_,hm⟩ := total_bound p
  obtain ⟨n,_,hn⟩ := total_bound q
  filter_upwards [ratio (m+n) (by decide : 0 < 9) (by decide : 9 < 16)] with k hk
  have he : m*3^k+n*3^(2*k) ≤ height k := by
    rw [pow_mul (3:ℕ)]
    rw [add_mul] at hk
    exact (Nat.add_le_add (Nat.mul_le_mul_left m
      (Nat.pow_le_pow_left (by decide : 3 ≤ 9) k)) le_rfl).trans hk
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
  rw [pow_add,price_split]
  have hp := (p.polish k).expense_ge
  have hq := (q.polish (2*k)).expense_ge
  refine le_trans ?_ (mul_le_mul (hm k) (hn (2*k))
    (by linarith only [hq]) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hq (zero_le_one.trans hp),hp]

lemma height_gap (k : ℕ) : (2:ℝ)⁻¹^(height k) ≤ lowFee k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_left (by decide) k)

lemma height_decay :
    Tendsto (fun k => (height k:ℝ)^2*lowFee k) atTop (𝓝 0) := by
  have hv := tendsto_pow_const_mul_const_pow_of_lt_one 8
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have he := hv.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  convert he using 1
  funext k
  simp only [Function.comp_apply,height,lowFee,Nat.cast_pow,Nat.cast_ofNat]
  rw [←pow_mul,←pow_mul,mul_comm k 2,mul_comm k 8,pow_mul,pow_mul]
  norm_num


end ScreenOp

end
end Linnik2.Mesa

end

/- TorProbes -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Sieve Wheel
open Sieve.Shell (exponent)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

omit [NeZero X] in
lemma row_unit {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ b)
    (hf : f ∈ Cube (ZMod X) 1) :
    fullTest X d a f ∈ row Unit X d k b := by
  refine ⟨fun _ => a,fun _ => ha,fun _ => hb,fun _ => f,fun _ => cube.mp hf,?_⟩
  funext x
  simp [weave]

omit [NeZero X] in
lemma read_unit (hf : f ∈ row Unit X d k b) :
    ∃ a : Fin k → ℕ, (∀ i, 0 < a i) ∧ (∀ i, a i ≤ b) ∧
      ∃ u ∈ Cube (ZMod X) 1, f = shift (multiSteps X d a) u := by
  obtain ⟨a,hp,hb,u,hu,rfl⟩ := hf
  refine ⟨a (),hp (),hb (),u (),cube.mpr (hu ()),?_⟩
  funext x
  simp only [weave,Fintype.prod_unique]
  rfl

def Scaled (X d k b : ℕ) (R : ℝ) (f : ZMod X → ℝ) :=
  ∃ g ∈ row Unit X d k b, f = R • g

omit [NeZero X] in
lemma scaled_op [NeZero (span 1 X)] (hf : f ∈ row Unit X d k b)
    (hp : p.expense 1 ≤ R) (hr : 0 < R) :
    Scaled X d k b R (p.act f) := by
  obtain ⟨a,ha,hb,u,hu,rfl⟩ := read_unit hf
  have ht := cube_bigger (p.sup hu) ((one_mul _).le.trans hp)
  have hh : R⁻¹ • p.act u ∈ Cube (ZMod X) 1 := by
    refine cube.mpr fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact cube.mp ht x
  refine ⟨_,row_unit ha hb hh,?_⟩
  rw [p.commutes]
  change _ = R • shift (multiSteps X d a) (R⁻¹ • p.act u)
  rw [map_smul,smul_inv_smul₀ hr.ne']


end
end Linnik2.Mesa

end

/- TorSquare -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Sieve Wheel
open Sieve.Shell (exponent)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

def Tight (X d k b t : ℕ) [NeZero X] (z : ZMod X → ℝ) (A : ℝ) :=
  ∀ f, Scaled X d k b (2^t) f →
    wsize (fun x => |z x|) f ≤ A*((t:ℝ)^2*size f + ((2:ℝ)⁻¹^t)^2)

lemma cost_exact (t : ℕ) :
    ((↑(1:ℕ):ℝ)*2^t)^2*(2:ℝ)⁻¹^(4*t) = ((2:ℝ)⁻¹^t)^2 := by
  rw [Nat.cast_one,one_mul,show 4*t=t*2+t*2 by omega,pow_add,←pow_mul,←mul_assoc,←mul_pow]
  norm_num [pow_mul]

lemma block_square {w u : ZMod X → ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hz : ∀ i, |z i| ≤ A*w i) (hu : ∀ i, u i ≤ B*(t:ℝ)^2)
    (h : Moor.Block (row Unit X d k b) (w-u) ((2:ℝ)⁻¹^(4*t))) :
    Tight X d k b t z (A*B) := by
  intro f hf
  have he : Moor.Walk (row Unit X d k b) (2^t) 1 f := by
    obtain ⟨v,hv,rfl⟩ := hf
    rw [←zero_add ((2:ℝ)^t • v)]
    exact Moor.Walk.add Moor.Walk.nil hv (abs_of_pos (by positivity))
  have hl := h.cap he hu
  rw [cost_exact] at hl
  refine (wmono hz f).trans ((mul_le_mul_of_nonneg_left hl ha).trans ?_)
  rw [mul_assoc B, mul_assoc A]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [mul_add B]
  exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hb)


end
end Linnik2.Mesa

end

/- TorCross -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Sieve Wheel
open Sieve.Shell (exponent)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

lemma square_abs (z f g : ZMod X → ℝ) :
    pair z (f*g)^2 ≤ wsize (fun x => |z x|) f * wsize (fun x => |z x|) g := by
  let u (x : ZMod X) := |z x|
  have he : |pair z (f*g)| ≤ pair (u*(fun x => |f x|)) (fun x => |g x|) := by
    unfold pair
    refine (abs_expect_le _ _).trans_eq ?_
    simp only [Pi.mul_apply,abs_mul,mul_assoc,u]
  have hl := wcs (w:=u) (fun x => abs_nonneg _) (fun x => |f x|) (fun x => |g x|)
  simp only [wsize,sq_abs] at hl
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans hl

lemma Tight.uniform (hh : Tight X d k b t z A) (ha : 0 ≤ A) (ht : 0 < t)
    (hf : Scaled X d k b (2^t) f) (hg : Scaled X d k b (2^t) g)
    (hf' : size f ≤ 1) (hg' : size g ≤ η^2) (he : (2:ℝ)⁻¹^t ≤ η) :
    |pair z (f*g)| ≤ 2*A*(t:ℝ)^2*η := by
  have h₁ : (1:ℝ) ≤ (t:ℝ)^2 := one_le_pow₀ (Nat.one_le_cast.mpr ht)
  have h₂ := pow_le_one₀ (n:=t) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
  have h₃ : 0 ≤ η := le_trans (by positivity) he
  have hr {v : ZMod X → ℝ} {B : ℝ}
      (hv : Scaled X d k b (2^t) v) (hs : size v ≤ B) (hl : ((2:ℝ)⁻¹^t)^2 ≤ B) :
      wsize (fun x => |z x|) v ≤ 2*A*(t:ℝ)^2*B := by
    have hp := (size_nn v).trans hs
    refine (hh v hv).trans ?_
    have hd := le_mul_of_one_le_left hp h₁
    have hx := mul_le_mul_of_nonneg_left hs (sq_nonneg (t:ℝ))
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hx (hl.trans hd)) ha]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (square_abs z f g).trans ?_
  refine (mul_le_mul (hr hf hf' (pow_le_one₀ (by positivity) h₂))
    (hr hg hg' (pow_le_pow_left₀ (by positivity) he 2))
    (wsize_nn (fun x => abs_nonneg _) _) (by positivity)).trans_eq ?_
  ring


end
end Linnik2.Mesa

end

/- TorReady -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Sieve Wheel
open Sieve.Shell (exponent)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open GridCS (Vertex)
open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

theorem tight (P₀ : Setting) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1) (b : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Tight (wheel n.factorial*N) d (k+1) b t
        (P₀.wide n N-omegaW n.factorial) A := by
  obtain ⟨j,hj,hs⟩ := (P₀.arbitrary (Bool × Unit)).exists
  obtain ⟨C,hr⟩ := recip
  have ha : 0 < 1+Setting.fee j := add_pos zero_lt_one (Setting.fee_pos j)
  have hb := upper_ge Unit C
  refine ⟨(1+Setting.fee j)*upper Unit C,by positivity,?_⟩
  filter_upwards [doubled hs hd hk b,eventually_ge_atTop 1] with t ht h₁
  filter_upwards [ht,ample_read hj hs] with n hn hl
  filter_upwards [hn,hl] with N he hₗ
  intro _
  exact block_square ha.le hb hₗ (sector_bound Unit hr h₁ _) he


end
end Linnik2.Mesa

end

/- TorMask -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Sieve Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

lemma spectrum (x : ZMod X) : intensity X x ∈ Set.Icc (0:ℝ) 1 := ⟨amp_nn ..,amp_le ..⟩

def side (T : Set (ZMod X)) (h : ZMod X → ℂ) (x : ZMod X) :=
  if x ∈ T then h x else 0

omit [NeZero X] in
lemma side_on (T : Set (ZMod X)) (h : ZMod X → ℂ) : On T (side T h) :=
  fun _ he => by_contra fun hn => he (ite_eq_right hn)

lemma ell_coeff (f : ZMod X → ℝ) : ell (coeff f) = Real.sqrt (size f) := by
  rw [ell,parseval_size]
  rfl

lemma ell_conj (w : ZMod X → ℂ) :
    ell (fun x => conj (w x)) = Real.sqrt (energy w) := by
  simp only [ell,Cairn.energy,RCLike.norm_conj]

lemma ell_slice (hf : size f ≤ 1) (hr : 0 ≤ R)
    (he : ∀ x ∈ T, |p.poly (intensity X x)| ≤ R) :
    ell (side T (coeff (p.act f))) ≤ R := by
  apply le_of_sq_le_sq _ hr
  rw [ell_sq]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg R) hf)
  rw [parseval_size,mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ T
  · rw [side,ite_eq_left hx,spectral,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (he x hx) 2)
      (sq_nonneg _)
  rw [side,ite_eq_right hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

lemma size_filtered (hf : size f ≤ 1) (hr : 0 ≤ R)
    (he : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.poly x| ≤ R) : size (p.act f) ≤ R^2 := by
  have hu := ell_slice (T:=Set.univ) (p:=p) hf hr (fun x _ => he _ (spectrum x))
  rw [show side Set.univ (coeff (p.act f)) = coeff (p.act f) from
    funext fun _ => ite_eq_left (Set.mem_univ _),ell_coeff] at hu
  exact Real.sqrt_le_iff.mp hu |>.2


end
end Linnik2.Mesa

end

/- TorDirect -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

lemma scalar_coeff (x : ZMod X) (f : ZMod X → ℝ) (A : ℝ) :
    coeff (A • f) x = (A:ℂ)*coeff f x := by
  simp only [Spectral.coeff,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_assoc,
    ←mul_sum,mul_div_assoc]

lemma scalar_report (w : ZMod X → ℂ) (f : ZMod X → ℝ) (A : ℝ) :
    report w (A • f) = (A:ℂ)*report w f := by
  simp only [report,scalar_coeff,mul_assoc,mul_sum]

lemma base_scaled (hf : f ∈ Cube (ZMod X) R) (hr : 0 < R) :
    Bound S T (kernel f) R := by
  have hg : ∀ x, |(R⁻¹ • f) x| ≤ 1 := by
    intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact cube.mp hf x
  intro w h hw hh
  have he := base hg w h hw hh
  have hx : hit (kernel (R⁻¹ • f)) w h = (↑(R⁻¹):ℂ)*hit (kernel f) w h := by
    simp only [hit,kernel,scalar_coeff,mul_assoc,mul_sum]
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr,one_mul,←mul_assoc] at he
  exact he

lemma hit_split (w h : ZMod X → ℂ) (K : ZMod X → ZMod X → ℂ) (T : Set (ZMod X)) :
    hit K w h = hit K w (side T h) + hit K w (side Tᶜ h) := by
  simp only [hit,←sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [side,hi]


end
end Linnik2.Mesa

end

/- TorHit -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

lemma low_intensity (x : ZMod X) (hx : x ∈ (strong X)ᶜ) :
    intensity X x ≤ 0.468 := by
  have hn := lt_of_not_ge (mt (strong_iff x).mpr hx)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn.le 2).trans (by norm_num)

lemma report_cut [NeZero (span 1 X)] (hp : Pair p₀ p₁ r s)
    (hf : f ∈ Cube (ZMod X) 1) (hg : size g ≤ 1) (hc : cost d f C) (hC : 0 ≤ C)
    (hw : On (Low X d) w) (he : (p₀.polish i).expense 1 * lowFee (2*i) ≤ lowFee i) :
    ‖report w ((p₀.polish i).act f * (p₀.inset p₁ i).act g)‖ ≤
        (C+1)*ell w*lowFee i := by
  let W := fun x => conj (w x)
  have hW : On (Low X d) W := fun x hx => hw x (fun h => hx (by simp [W,h]))
  have hw' : ell W = ell w := ell_conj w
  have h₁ := (p₀.polish i).cut_cost hc
  have h₂ := cube_bigger ((p₀.polish i).sup hf) ((one_mul _).le)
  let G := coeff ((p₀.inset p₁ i).act g)
  have ht : ell (side (strong X) G) ≤ 1 := by
    apply ell_slice hg zero_le_one
    intro x _
    have hx := hp.safe i (spectrum x)
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hl : ell (side (strong X)ᶜ G) ≤ lowFee (2*i) :=
    ell_slice hg (lowFee_pos _).le fun x hx => hp.small _ (spectrum x) (low_intensity x hx)
  have hu := h₁.direct W _ hW (side_on (strong X) G)
  have hv := base_scaled h₂ ((p₀.polish i).expense_pos zero_lt_one) W _ hW (side_on (strong X)ᶜ G)
  rw [as_hit,hit_split _ _ _ (strong X)]
  refine (norm_add_le ..).trans ((add_le_add hu hv).trans ?_)
  rw [hw']
  have hn := ell_nn w
  have hb := ((hp.first.polished i).fee).trans (rate_under i)
  have ha := mul_nonneg (mul_nonneg hC ((p₀.polish i).expense_pos (by norm_num : (0:ℝ)<0.468)).le) hn
  have hh := mul_le_mul_of_nonneg_left hl
    (mul_nonneg ((p₀.polish i).expense_pos zero_lt_one).le hn)
  linarith only [mul_le_of_le_one_right ha ht,hh,
    mul_le_mul_of_nonneg_left he hn,mul_le_mul_of_nonneg_left hb (mul_nonneg hC hn)]


end
end Linnik2.Mesa

end

/- TorSeal -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

def Seal (X d k b t : ℕ) [NeZero X] (z : ZMod X → ℝ) (B : ℝ) :=
  ∃ w : ZMod X → ℂ, On (Low X d) w ∧ ell w ≤ B*t ∧
    ∀ f g, Scaled X d k b (2^t) f → Scaled X d k b (2^t) g →
      |pair z (f*g)| ≤ ‖report w (f*g)‖ + 2*(2:ℝ)⁻¹^t

lemma seal_error (t : ℕ) :
    (2:ℝ)^t*2^t*(2*2⁻¹^(3*t)) = (2:ℝ)*2⁻¹^t := by
  have h : (2:ℝ)^t*(2:ℝ)⁻¹^t = 1 := by rw [←mul_pow];norm_num
  rw [show 3*t=t+t+t by omega,pow_add,pow_add]
  linear_combination (norm := ring) 2*(2:ℝ)⁻¹^t*(2^t*(2:ℝ)⁻¹^t+1)*h

lemma seal_pair (hz : ∀ v ∈ row (Bool × Unit) X d k b,
    ‖(pair z v:ℂ)-report w v‖ ≤ 2*(2:ℝ)⁻¹^(3*t))
    (hf : Scaled X d k b (2^t) f) (hg : Scaled X d k b (2^t) g) :
    |pair z (f*g)| ≤ ‖report w (f*g)‖ + 2*(2:ℝ)⁻¹^t := by
  rw [←Real.norm_eq_abs,←Complex.norm_real,add_comm]
  refine (norm_le_norm_sub_add _ (report w (f*g))).trans (add_le_add ?_ le_rfl)
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v,hv,rfl⟩ := hg
  rw [show ((2:ℝ)^t • u)*((2:ℝ)^t • v) =
        ((2:ℝ)^t*2^t) • (u*v) from funext fun x => by
          simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul];ring,
    pair_right,scalar_report,Complex.ofReal_mul,←mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hz _ (row_pair hu hv)) (by positivity)).trans_eq (seal_error _)


end
end Linnik2.Mesa

end

/- TorTime -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

def Depth (k : ℕ) :=
  2*exponent (Vertex (Bool × (Bool × Unit))) < k ∧
  2*exponent (Vertex (Bool × Unit)) < k ∧ 2*exponent (Vertex Unit) < k

theorem sealed (P₀ : Setting) (hd : 0 < d) (hk : Depth (k+1)) (b : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Seal (wheel n.factorial*N) d (k+1) b t
        (P₀.wide n N-omegaW n.factorial) B := by
  obtain ⟨B,hB,hh⟩ := screened (I:=Bool × Unit) P₀ hd hk.1 hk.2.2 b (2^(150+d))
    (by norm_num : (0:ℝ) < 0.000000005) (by norm_num)
  refine ⟨Real.sqrt B*3,by positivity,?_⟩
  filter_upwards [(dilation (by decide : 0 < 3)).eventually hh] with t ht
  filter_upwards [ht] with n hn
  filter_upwards [hn] with N hN
  intro _
  obtain ⟨w,hw,hl,he⟩ := hN
  refine ⟨w,hl,?_,fun _ _ => seal_pair he⟩
  refine (Real.sqrt_le_sqrt hw).trans_eq ?_
  rw [Real.sqrt_mul hB.le,Real.sqrt_sq (by positivity)]
  push_cast
  ring


end
end Linnik2.Mesa

end

/- TorCut -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

def Affordable (p q : ScreenOp) (i : ℕ) :=
  (p.polish i).expense 1*lowFee (2*i) ≤ lowFee i ∧
  (p.rest q i).expense 1 ≤ 2^height i

lemma affordable (p q : ScreenOp) : ∀ᶠ i in atTop, Affordable p q i :=
  (outer_exp p).and (both_exp p q)

variable [NeZero (span 1 X)] [NeZero (span d X)]

lemma Seal.main (hz : Seal X d k b (height i) z B)
    (hp : Pair p₀ p₁ r s) (ha : Affordable p₀ p₁ i)
    (hf : f ∈ row Unit X d k b) (hg : g ∈ row Unit X d k b)
    (hc : cost d f C) (hC : 0 ≤ C) :
    |pair z ((p₀.polish i).act f * (p₀.inset p₁ i).act g)| ≤
      (C+1)*(B*height i)*lowFee i+2*lowFee i := by
  obtain ⟨w,hw,hb,he⟩ := hz
  have h₁ := scaled_op hf ((price_max p₀ p₁ i).1.trans ha.2) (by positivity)
  have h₂ := scaled_op hg ((price_max p₀ p₁ i).2.trans ha.2) (by positivity)
  have ht := report_cut hp (row_cap hf) (row_size _ hg) hc hC hw ha.1
  refine (he _ _ h₁ h₂).trans (add_le_add (ht.trans ?_)
    (mul_le_mul_of_nonneg_left (height_gap i) (by norm_num)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (lowFee_pos _).le

lemma Tight.tail (hz : Tight X d k b (height i) z A) (hA : 0 ≤ A)
    (hp : Pair p₀ p₁ r s) (ha : Affordable p₀ p₁ i)
    (hf : f ∈ row Unit X d k b) (hg : g ∈ row Unit X d k b) :
    |pair z ((p₀.polish i).act f * (p₀.rest p₁ i).act g)| ≤
      2*A*(height i:ℝ)^2*lowFee i := by
  have h₁ := scaled_op hf ((price_max p₀ p₁ i).1.trans ha.2) (by positivity)
  have h₂ := scaled_op hg ha.2 (by positivity)
  refine hz.uniform hA (height_pos _) h₁ h₂ ?_
    (size_filtered (row_size _ hg) (lowFee_pos _).le (fun _ hx => hp.remainder i hx))
    (height_gap i)
  refine (size_filtered (row_size _ hf) zero_le_one ?_).trans_eq (one_pow _)
  intro x hx
  have h₃ := (hp.first.polished i).safe _ hx
  rw [abs_of_nonneg h₃.1]
  exact h₃.2


end
end Linnik2.Mesa

end

/- TorSum -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

def limitCost (A B C : ℝ) (i : ℕ) :=
  ((C+1)*B+2+2*A)*((height i:ℝ)^2*lowFee i)

lemma limitCost_zero (A B C : ℝ) : Tendsto (limitCost A B C) atTop (𝓝 0) := by
  unfold limitCost
  simpa only [mul_zero] using height_decay.const_mul ((C+1)*B+2+2*A)

theorem comparison [NeZero (span 1 X)] [NeZero (span d X)]
    (ht : Tight X d k b (height i) z A) (hA : 0 ≤ A)
    (hz : Seal X d k b (height i) z B) (hB : 0 ≤ B)
    (hp : Pair p₀ p₁ r s) (ha : Affordable p₀ p₁ i)
    (hf : f ∈ row Unit X d k b) (hg : g ∈ row Unit X d k b)
    (hc : cost d f C) (hC : 0 ≤ C) :
    |pair z ((p₀.polish i).act f * (p₀.polish i).act g)| ≤ limitCost A B C i := by
  have he : (p₀.polish i).act g = (p₀.inset p₁ i).act g + (p₀.rest p₁ i).act g := by
    rw [rest,act,add_sub_cancel]
  rw [he,mul_add,pair_symm]
  have hsum (u v : ZMod X → ℝ) : pair (u+v) z = pair z u + pair z v := by
    rw [pair_symm]
    simp only [pair,Pi.add_apply,mul_add,expect_add_distrib]
  rw [hsum]
  refine (abs_add_le ..).trans ((add_le_add (hz.main hp ha hf hg hc hC)
    (ht.tail hA hp ha hf hg)).trans ?_)
  have hl : (1:ℝ) ≤ height i := Nat.one_le_cast.mpr (height_pos _)
  have hr : (height i:ℝ) ≤ (height i:ℝ)^2 := by nlinarith only [hl]
  have hm := lowFee_pos i
  unfold limitCost
  linarith only [mul_le_mul_of_nonneg_right hr
    (show 0 ≤ (C+1)*B*lowFee i by positivity),mul_le_mul_of_nonneg_right (hl.trans hr) hm.le]


end
end Linnik2.Mesa

end

/- TorResult -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

theorem transfer (P₀ : Setting) (hd : 0 < d) (hk : Depth (k+1)) (b : ℕ)
    (hp : Pair p₀ p₁ r s) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ f ∈ row Unit (wheel n.factorial*N) d (k+1) b,
    ∀ g ∈ row Unit (wheel n.factorial*N) d (k+1) b,
      |pair (P₀.wide n N-omegaW n.factorial) ((p₀.polish i).act f * (p₀.polish i).act g)| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := universal
  obtain ⟨A,hA,ha⟩ := tight P₀ hd hk.2.1 b
  obtain ⟨B,hB,hb⟩ := sealed P₀ hd hk b
  filter_upwards [affordable p₀ p₁,(limitCost_zero A B C).eventually (ge_mem_nhds he),
    height_grows.eventually ha,height_grows.eventually hb] with i hi ht hi₁ hi₂
  filter_upwards [hi₁,hi₂] with n hn₁ hn₂
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,hdil.eventually ((span_grows hd).eventually_ge_atTop 1),
    hdil.eventually ((span_grows zero_lt_one).eventually_ge_atTop (200000000*d))]
    with N h₁ h₂ h₃ h₄
  intro _ f hf g hg
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨by omega⟩
  have hm := hc _ d hd h₄ f (cube.mp (row_cap hf))
  exact (comparison h₁ hA.le h₂ hB.le hp hi hf hg hm hC.le).trans ht


end
end Linnik2.Mesa

end

/- ScarpShift -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

variable {χ : ZMod X → ℝ} {W : ℕ}

def drape (χ : ZMod X → ℝ) (w : ZMod X → ℂ) (y : ZMod X) :=
  conj (∑ x, coeff χ (x-y) * conj (w x))

lemma drape_hit (χ : ZMod X → ℝ) (w h : ZMod X → ℂ) :
    hit (kernel χ) (fun i => conj (w i)) h =
      ∑ y, conj (drape χ w y)*h y := by
  simp only [hit,kernel,drape,starRingEnd_apply,star_star,sum_mul]
  rw [sum_comm]

lemma drape_report (χ f : ZMod X → ℝ) (w : ZMod X → ℂ) :
    report w (χ*f) = report (drape χ w) f := by
  rw [as_hit,drape_hit,report]
  exact sum_congr rfl fun _ _ => mul_comm ..

lemma drape_ell (hc : χ ∈ Cube (ZMod X) 1) (w : ZMod X → ℂ) :
    ell (drape χ w) ≤ ell w := by
  let v := drape χ w
  have hu := base (S:=Set.univ) (T:=Set.univ) (cube.mp hc) (fun i => conj (w i)) v
    (fun x _ => Set.mem_univ x) (fun x _ => Set.mem_univ x)
  rw [drape_hit,one_mul,ell_conj] at hu
  have he : (∑ i, conj (v i)*v i) = (Cairn.energy v:ℂ) := by
    simp only [Cairn.energy,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]
  change ‖∑ i, conj (v i)*v i‖ ≤ ell w * ell v at hu
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (energy_nn _),←ell_sq,sq] at hu
  rcases (ell_nn v).eq_or_lt with h | h
  · exact h.ge.trans (ell_nn w)
  exact le_of_mul_le_mul_right hu h


end
end Linnik2.Mesa

end

/- ScarpPreserve -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

variable {χ : ZMod X → ℝ} {W : ℕ}

lemma drape_on (hw : On (Low X d) w) (hd : W ∣ wheel d) (hχ : Invariant W χ) :
    On (Low X d) (drape χ w) := by
  intro y hy
  by_contra he
  apply hy
  rw [drape]
  suffices h : (∑ x, coeff χ (x-y) * conj (w x)) = 0 by rw [h,map_zero]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : w x = 0
  · rw [hx,map_zero,mul_zero]
  have hz : (W:ZMod X)*(x-y) ≠ 0 := by
    intro hu
    apply he
    intro a ha
    have hj := Orbit.symb_twist hd (Orbit.mem_ann.mpr hu) a x
    rw [sub_sub_cancel] at hj
    exact hj.le.trans (hw x hx a ha)
  rw [Orbit.vanish χ W hz (fun x => by simpa using hχ x 1),zero_mul]

omit [NeZero X] in
lemma Scaled.mask (hf : Scaled X d k b R f) (hd : W ∣ wheel d)
    (hχ : Invariant W χ) (hc : χ ∈ Cube (ZMod X) 1) : Scaled X d k b R (χ*f) := by
  obtain ⟨v,hv,rfl⟩ := hf
  obtain ⟨a,ha,hb,u,hu,rfl⟩ := read_unit hv
  refine ⟨_,row_unit ha hb (cube.mpr (colorInput_bound a (cube.mp hc) (cube.mp hu))),?_⟩
  funext x
  rw [Pi.mul_apply,Pi.smul_apply,Pi.smul_apply,multicolor hd hχ]
  change χ x * (R * fullTest X d a u x) = R*(χ x*fullTest X d a u x)
  ring


end
end Linnik2.Mesa

end

/- ScarpMask -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

variable {χ : ZMod X → ℝ} {W : ℕ}

lemma Tight.mask (hz : Tight X d k b t z A) (hc : χ ∈ Cube (ZMod X) 1) :
    Tight X d k b t (χ*z) A := by
  intro f hf
  refine le_trans ?_ (hz _ hf)
  unfold wsize
  refine expect_le_expect fun x _ => ?_
  simp only [Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hc x)) (sq_nonneg _)

lemma Seal.mask (hz : Seal X d k b t z B) (hd : W ∣ wheel d)
    (hχ : Invariant W χ) (hc : χ ∈ Cube (ZMod X) 1) : Seal X d k b t (χ*z) B := by
  obtain ⟨u,hu,hb,he⟩ := hz
  refine ⟨_,drape_on hu hd hχ,(drape_ell hc _).trans hb,?_⟩
  intro f g hf hg
  have hh := he _ _ (hf.mask hd hχ hc) hg
  rw [mul_assoc χ f g,drape_report] at hh
  rw [show pair (χ*z) (f*g) = pair z (χ*(f*g)) from
    expect_congr rfl fun x _ => by simp only [Pi.mul_apply];ring]
  exact hh


end
end Linnik2.Mesa

end

/- ScarpResult -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

variable {χ : ZMod X → ℝ} {W : ℕ}

theorem transfer_masked (P₀ : Setting) (hd : 0 < d) (hk : Depth (k+1)) (b : ℕ)
    (hp : Pair p₀ p₁ r s) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    ∀ χ ∈ Cube (Dom n N) 1, Invariant (wheel d) χ →
    ∀ f ∈ row Unit (wheel n.factorial*N) d (k+1) b,
    ∀ g ∈ row Unit (wheel n.factorial*N) d (k+1) b,
      |pair (χ*(P₀.wide n N-omegaW n.factorial)) ((p₀.polish i).act f * (p₀.polish i).act g)| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := universal
  obtain ⟨A,hA,ha⟩ := tight P₀ hd hk.2.1 b
  obtain ⟨B,hB,hb⟩ := sealed P₀ hd hk b
  filter_upwards [affordable p₀ p₁,(limitCost_zero A B C).eventually (ge_mem_nhds he),
    height_grows.eventually ha,height_grows.eventually hb] with i hi ht hi₁ hi₂
  filter_upwards [hi₁,hi₂] with n hn₁ hn₂
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn₁,hn₂,hdil.eventually ((span_grows hd).eventually_ge_atTop 1),
    hdil.eventually ((span_grows zero_lt_one).eventually_ge_atTop (200000000*d))]
    with N h₁ h₂ h₃ h₄
  intro _ χ hχ hv f hf g hg
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  let : NeZero (span 1 (wheel n.factorial*N)) := ⟨by omega⟩
  have hm := hc _ d hd h₄ f (cube.mp (row_cap hf))
  exact (comparison (h₁.mask hχ) hA.le (h₂.mask (dvd_refl _) hv hχ) hB.le hp hi hf hg hm hC.le).trans ht


end
end Linnik2.Mesa

end

/- BluffSpan -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

variable {χ : ZMod X → ℝ} {W : ℕ}

variable {U : Set (ZMod X → ℝ)} {α β γ : ℝ}

inductive Blend (U : Set (ZMod X → ℝ)) : ℝ → (ZMod X → ℝ) → Prop where
  | one {f : ZMod X → ℝ} : f ∈ U → Blend U 1 f
  | zero : Blend U 0 0
  | scalar {f : ZMod X → ℝ} {A : ℝ} (c : ℝ) : Blend U A f → Blend U (|c| * A) (c • f)
  | plus {f g : ZMod X → ℝ} {A B : ℝ} : Blend U A f → Blend U B g → Blend U (A+B) (f+g)
  | weaken {f : ZMod X → ℝ} {A B : ℝ} : Blend U A f → A ≤ B → Blend U B f

omit [NeZero X] in
lemma Blend.nn (hf : Blend U A f) : 0 ≤ A := by
  induction hf with
  | one => exact zero_le_one
  | zero => exact le_rfl
  | scalar _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | plus _ _ ih jh => exact add_nonneg ih jh
  | weaken _ h ih => exact ih.trans h

omit [NeZero X] in
lemma Blend.sum {a : I → ℝ} {f : I → ZMod X → ℝ} (hf : ∀ i, Blend U (a i) (f i)) :
    Blend U (∑ i, a i) (∑ i, f i) := by
  generalize (univ : Finset I) = E
  induction E using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact Blend.zero
  | insert i E hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hf i).plus ih

lemma Blend.linear (hf : Blend U A f) (hB : 0 ≤ B)
    (he : ∀ u ∈ U, |pair z (u*g)| ≤ B) :
    |pair z (f*g)| ≤ A*B := by
  induction hf with
  | one hx => rw [one_mul]; exact he _ hx
  | zero => simp [Model.pair]
  | scalar c _ ih =>
    rw [smul_mul_assoc,pair_right,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | plus _ _ ih jh =>
    rw [add_mul,add_mul]
    simp only [Model.pair,Pi.add_apply,mul_add,expect_add_distrib]
    exact (abs_add_le ..).trans (add_le_add ih jh)
  | weaken _ h ih => exact ih.trans (mul_le_mul_of_nonneg_right h hB)


end
end Linnik2.Mesa

end

/- BluffLayer -/
section
namespace Linnik2.Mesa
open Finset Real Filter Function
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {r s q δ ε η A B C D R P : ℝ} {X M N d n m t k H : ℕ}
open Skew.Band.Mean Cubes.AP Cubes.Full Cubes Wheel
open Sieve.Shell (exponent)
open GridCS (Vertex)
open Cairn Crag Model Spectral Inlet Marina Cubes.Full.Half
variable [NeZero X] {w h u v : ZMod X → ℂ} {f g z : ZMod X → ℝ}
variable {S T : Set (ZMod X)}

open ScreenOp
variable {a b i j : ℕ} {p p₀ p₁ : ScreenOp} {Y : Stream} {P₀ : Setting}

variable {χ : ZMod X → ℝ} {W : ℕ}

variable {U : Set (ZMod X → ℝ)} {α β γ : ℝ}

def band (X d k b i : ℕ) (p : ScreenOp) :=
  (p.polish i).act '' (row Unit X d k b)

lemma Blend.bilinear (hf : Blend U A f) (hg : Blend U B g) (hδ : 0 ≤ δ)
    (he : ∀ u ∈ U, ∀ v ∈ U, |pair z (u*v)| ≤ δ) :
    |pair z (f*g)| ≤ A*(B*δ) := by
  refine hf.linear (mul_nonneg hg.nn hδ) (fun u hu => ?_)
  rw [mul_comm u g]
  apply hg.linear hδ
  intro v hv
  rw [mul_comm v u]
  exact he _ hu _ hv

omit [NeZero X] in
lemma ScreenOp.flat [NeZero (span 1 X)] (p : ScreenOp) (c : ℝ) :
    p.act (c • (1 : ZMod X → ℝ)) = (p.poly 1*c) • (1 : ZMod X → ℝ) := by
  induction p generalizing c with
  | unchanged => rw [act,poly,one_mul]
  | move => rw [act,poly,doubleStep,map_smul,shift_one,map_smul,shift_one,one_mul]
  | diff p q hp hq => rw [act,poly,hp,hq,sub_mul,sub_smul]
  | seq p q hp hq => rw [act,poly,hq,hp,mul_assoc]

omit [NeZero X] in
lemma band_constant [NeZero (span 1 X)] [NeZero (span d X)] (hb : 0 < b) :
    ((p.polish i).poly 1) • (1 : ZMod X → ℝ) ∈ band X d k b i p := by
  have ht : (1 : ZMod X → ℝ) ∈ row Unit X d k b := by
    have h := row_unit (d:=d) (a:=fun _ : Fin k => 1) (fun _ => zero_lt_one) (fun _ => hb)
      (cube.mpr fun _ => abs_one.le : (1 : ZMod X → ℝ) ∈ Cube (ZMod X) 1)
    change shift (multiSteps X d (fun _ : Fin k => 1)) 1 ∈ _ at h
    rwa [shift_one] at h
  exact ⟨1,ht,by simpa only [one_smul,mul_one] using (p.polish i).flat (X:=X) 1⟩


end
end Linnik2.Mesa

end

/- FenRank -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

structure Rule where
  wt : ℕ → ℕ
  add : ∀ {m n : ℕ}, Squarefree (m*n) → wt (m*n) = wt m + wt n

variable {r : Rule}

structure Rated (r : Rule) (M S : ℕ) (u : ℝ → ℝ) : Prop where
  size : 2 ≤ S
  bd : ∀ x, |u x| ≤ 1
  zero : ∀ x, 1 ≤ x → u x = 0
  match_sq : ∀ q : ℕ, Squarefree q →
    u (log q / log S) = if r.wt q ≤ M then 1 else 0

def first (r : Rule) (s i d : ℕ) : ℝ :=
  if s.Coprime d ∧ r.wt d = i then divwt d else 0

def last (r : Rule) (M s i l : ℕ) : ℝ :=
  if s.Coprime l ∧ i + r.wt l + r.wt s ≤ M then divwt l else 0

theorem split_slot (r : Rule) (M s d l : ℕ) :
    (∑ i ∈ range (M+1), first r s i d * last r M s i l) =
      if (s.Coprime d ∧ s.Coprime l) ∧ r.wt d + r.wt l + r.wt s ≤ M then
        divwt d * divwt l else 0 := by
  by_cases hd : s.Coprime d
  · have ff : ∀ i, first r s i d = if r.wt d = i then divwt d else 0 := by
      intro i
      rw [first,ite_and,ite_eq_left hd]
    rw [ite_and,ite_and,ite_eq_left hd]
    simp only [ff,ite_mul,zero_mul,sum_ite_eq,mem_range]
    by_cases hi : r.wt d < M+1
    · simp [hi,last,mul_ite,ite_and]
    · have hh : ¬ r.wt d + r.wt l + r.wt s ≤ M := by omega
      simp [hi,hh]
  · simp [first,hd]

theorem Rated.split (hr : Rated r M S u) (l : ℕ) (hc : d.Coprime l) :
    coef u S (d*l) = ∑ s ∈ Icc 1 S, factor s *
      ∑ i ∈ range (M+1), first r s i d * last r M s i l := by
  rw [coef_mul u S hc,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [split_slot]
  by_cases hs : s.Coprime d ∧ s.Coprime l
  · rw [ite_eq_left hs,ite_and,ite_eq_left hs,← Nat.cast_mul,← Nat.cast_mul]
    have ht := (Nat.coprime_mul_iff_right.mpr hs).symm
    by_cases hs' : Squarefree s
    · by_cases hdl : Squarefree (d*l)
      · rw [hr.match_sq _ ((Nat.squarefree_mul ht).mpr ⟨hdl,hs'⟩),
          r.add ((Nat.squarefree_mul ht).mpr ⟨hdl,hs'⟩),r.add hdl]
        split <;> ring
      · rw [← divwt_mul hc]
        simp [divwt,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hdl]
    · simp [factor,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs']
  · simp [hs]


end
end Linnik2.Fen

end

/- FenSplit -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
private def tripleBox (R S : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 (R*S) ×ˢ Icc 1 R ×ˢ Icc 1 S

private def testWt (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) (z : ℕ × ℕ × ℕ) : ℂ :=
  if z.2.1.Coprime z.2.2 then (α z.1:ℂ) * P z.1 (z.2.1*z.2.2) else 0

private theorem testChange (f : ℕ → ℝ) (u : ℝ → ℝ) {R S : ℕ} (hS : 2 ≤ S)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    bilinear (R*S) α (prodCoef R S f (coef u S)) P =
      ∑ z ∈ tripleBox R S, testWt α P z *
        ((f z.2.1:ℂ) * ∑ g ∈ z.2.1.divisors, (coef u S (g*z.2.2):ℂ)) := by
  unfold bilinear tripleBox testWt
  simp only [sum_product]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_assoc (α q:ℂ), ← mul_sum]
  rw [prod_reindex R S f (coef u S) (fun _ hd => coef_zero u hS hu hd)
    (fun _ hd => coef_of_not_squarefree u S hd) (P q)]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split <;> ring

variable {r : Rule}

def front (r : Rule) (f : ℕ → ℝ) (s i a : ℕ) : ℂ :=
  (f a:ℂ) * ∑ d ∈ a.divisors, (first r s i d:ℂ)

def back (r : Rule) (M s i l : ℕ) : ℂ := (last r M s i l:ℂ)

lemma Rated.join (hr : Rated r M S u) (f : ℕ → ℝ) {a l : ℕ} (ha : a.Coprime l) :
    (f a:ℂ) * (∑ d ∈ a.divisors, (coef u S (d*l):ℂ)) =
      ∑ s ∈ Icc 1 S, (factor s:ℂ) *
        ∑ i ∈ range (M+1), front r f s i a * back r M s i l := by
  simp only [front,back,mul_sum,sum_mul]
  rw [show (∑ s ∈ Icc 1 S, ∑ i ∈ range (M+1), ∑ d ∈ a.divisors,
          (factor s:ℂ)*((f a:ℂ)*(first r s i d:ℂ)*(last r M s i l:ℂ))) =
      (∑ d ∈ a.divisors, ∑ s ∈ Icc 1 S, ∑ i ∈ range (M+1),
          (factor s:ℂ)*((f a:ℂ)*(first r s i d:ℂ)*(last r M s i l:ℂ))) by
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [hr.split l (ha.of_dvd_left (Nat.dvd_of_mem_divisors hd))]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Rated.separate (hr : Rated r M S u) (R : ℕ) (f α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    bilinear (R*S) α (prodCoef R S f (coef u S)) P =
      ∑ s ∈ Icc 1 S, (factor s:ℂ) * ∑ i ∈ range (M+1),
        masked P (R*S) R S (fun q => (α q:ℂ)) (front r f s i) (back r M s i) := by
  rw [testChange f u hr.size hr.zero]
  calc
    _ = ∑ z ∈ tripleBox R S, ∑ s ∈ Icc 1 S, (factor s:ℂ) * ∑ i ∈ range (M+1),
        testWt α P z * (front r f s i z.2.1 * back r M s i z.2.2) := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z.2.1.Coprime z.2.2
      · rw [hr.join f hz]
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · have ht : testWt α P z = 0 := by simp [testWt,hz]
        simp only [ht,zero_mul,mul_zero,sum_const_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sum,sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold tripleBox testWt masked
      simp only [sum_product]
      refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun l _ => ?_
      split <;> ring

end
end Linnik2.Fen

end

/- FenBound -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {r : Rule} {f : ℕ → ℝ}

lemma bounded_front (H : Budget R B) (hf : ∀ a ∈ Icc 1 R, |f a| ≤ B^8)
    (r : Rule) (s i : ℕ) {a : ℕ} (ha : a ∈ Icc 1 R) :
    ‖front r f s i a‖ ≤ B^10 := by
  have hB := zero_le_one.trans H.one
  have he : (∑ g ∈ a.divisors, ‖(first r s i g:ℂ)‖) ≤ B^2 := calc
    _ ≤ ∑ _g ∈ a.divisors, B := by
      refine sum_le_sum fun g hg => ?_
      have hd := Nat.dvd_of_mem_divisors hg
      have hp := (mem_Icc.mp ha).1
      have hg' := Nat.pos_of_dvd_of_pos hd hp
      rw [Complex.norm_real,Real.norm_eq_abs,first]
      split
      · exact (cost_divwt hg').trans
          (H.short (mem_Icc.mpr ⟨hg', (Nat.le_of_dvd hp hd).trans (mem_Icc.mp ha).2⟩))
      · rwa [abs_zero]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (H.short ha) hB
  rw [front,norm_mul,Complex.norm_real,Real.norm_eq_abs,show (10:ℕ) = 8+2 from rfl,pow_add]
  exact mul_le_mul (hf a ha) ((norm_sum_le _ _).trans he) (norm_nonneg _) (by positivity)

lemma bounded_back (H : Budget S B) (r : Rule) (M s i : ℕ) {l : ℕ} (hl : l ∈ Icc 1 S) :
    ‖back r M s i l‖ ≤ B := by
  rw [back,Complex.norm_real,Real.norm_eq_abs,last]
  split
  · exact (cost_divwt (mem_Icc.mp hl).1).trans (H.short hl)
  · rw [abs_zero]
    exact zero_le_one.trans H.one

lemma Rated.bound (hr : Rated r M S u) (H : Budget X B) (hR : R ≤ X)
    (hS : S ≤ X) (hl : R*S ≤ X)
    (hf : ∀ a ∈ Icc 1 R, |f a| ≤ B^8)
    {P : ℕ → ℕ → ℂ} (hy : 0 ≤ Y)
    (hs : ∀ α β γ : ℕ → ℂ, (∀ q ∈ Icc 1 (R*S), ‖α q‖ ≤ B^13) →
      (∀ a ∈ Icc 1 R, ‖β a‖ ≤ B^10) → (∀ l ∈ Icc 1 S, ‖γ l‖ ≤ B) →
      ‖masked P (R*S) R S α β γ‖ ≤ B^13*B^10*B*Y) :
    let α := prodCoef R S f (coef u S)
    ‖bilinear (R*S) α α P‖ ≤ ((M:ℝ)+1) * B^26 * Y := by
  intro α
  have hB := zero_le_one.trans H.one
  have hα (q : ℕ) (hq : q ∈ Icc 1 (R*S)) : ‖(α q:ℂ)‖ ≤ B^13 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact prod_cost H (Icc_subset_Icc le_rfl hl hq) hf
      (fun _ hh => (H.smaller hS).coefficient hr.bd hh)
  rw [show bilinear (R*S) α α P = _ from hr.separate R f α P]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Icc 1 S, |factor s| * ∑ _i ∈ range (M+1), B^13*B^10*B*Y := by
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      exact hs _ _ _ hα (fun _ ha => bounded_front (H.smaller hR) hf r s i ha)
        (fun _ hb => bounded_back (H.smaller hS) r M s i hb)
    _ ≤ B^2 * (((M:ℝ)+1) * (B^13*B^10*B*Y)) := by
      rw [← sum_mul,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (H.smaller hS).mass (by positivity)
    _ = _ := by ring


end
end Linnik2.Fen

end

/- FenGap -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {r : Rule} {f : ℕ → ℝ}

theorem gapSum (M : ℕ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S T : ℕ} {r : Rule}
      {u : ℝ → ℝ} {L : ℤ → ℝ},
      GoodStep X h → S ≤ R → (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) →
      Rated r M S u →
      (∀ {B : ℝ}, Budget X B → ShortPoly R (B^8) L) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      let V : ℤ → ℝ := L * fun n => Bsum u S n.natAbs
      ‖gap w X T h V V‖ ≤ C*(X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨K,hK,hk⟩ := Skew.shifted w hw
  obtain ⟨D,hD,hd⟩ := budget_exists (0.000001/26) (by norm_num)
  have hd' := zero_lt_one.trans_le hD
  refine ⟨((M:ℝ)+1)*D^26*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 2] with X e hx
  intro h R S T r u L hstep hS hR hr hb hT hm V
  have hX : 1 ≤ X := by omega
  have hB := hd X hx
  let B := D*(X:ℝ)^((0.000001:ℝ)/26)
  have hbp : 0 < B := zero_lt_one.trans_le hB.one
  have hS' := (Nat.cast_le.mpr hS).trans hR
  have hL := Skew.lengths hX hstep.1 hS (by norm_num) (by norm_num) (by norm_num)
    hR hS' hstep.2 (by norm_num) (by norm_num)
  obtain ⟨f,ef,hf⟩ := hb hB
  let α := prodCoef R S f (coef u S)
  have eq : V = series (R*S) α := by
    funext n
    unfold V α
    rw [Pi.mul_apply,ef,prod_series,bsum_series _ hr.size hr.zero]
  have ee : bilinear (R*S) α α (ShiftSum.err w X h) = gap w X T h V V := by
    rw [lift w hw hX hT (fun d hd' => hm d (Icc_subset_Icc le_rfl hL.left hd')) h,eq]
    rfl
  rw [← ee]
  have hK' : 0 ≤ K*(X:ℝ)^(0.999997:ℝ) := by positivity
  refine (hr.bound hB hL.right (hS.trans hL.right) hL.left hf hK'
    (e hL (by positivity) (by positivity) hbp.le)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (0.000001/26:ℝ)*(↑(26:ℕ):ℝ) = 0.000001 by norm_num]
  rw [show (0.999998:ℝ) = 0.000001 + 0.999997 by norm_num,
    Real.rpow_add (by positivity : (0:ℝ) < X)]
  ring


end
end Linnik2.Fen

end

/- FenTwin -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {V F G : ℤ → ℝ}

def Twin (X : ℕ) (V : ℤ → ℝ) : Prop :=
  ∃ R F, 2 ≤ R ∧ R ≤ limit X ∧ R*R ≤ length X ∧ Controlled R F ∧ normalize X (F*F) = V

def Square (M X : ℕ) (V : ℤ → ℝ) : Prop :=
  ∃ (R S : ℕ) (r : Rule) (u : ℝ → ℝ) (F G : ℤ → ℝ),
    2 ≤ R ∧ Rated r M S u ∧ (∀ n : ℤ, Bsum u S n.natAbs = G n) ∧
    Controlled R F ∧ Controlled (R*S) (F*G) ∧ R*S ≤ limit X ∧ (R*S)*(R*S) ≤ length X ∧
    ((R*S*R:ℕ):ℝ) ≤ (X:ℝ)^(0.2857:ℝ) ∧ normalize X ((F*G)*(F*G)) = V

lemma Square.twin (hv : Square M X V) : Twin X V := by
  obtain ⟨R,S,r,u,F,G,hR,hr,_,_,hc,hl,ht,_,he⟩ := hv
  exact ⟨_,_,hR.trans (Nat.le_mul_of_pos_right _ (by have := hr.size; omega)),
    hl,ht,hc,he⟩

lemma product_control (H : Budget X B) (hR : 2 ≤ R) (hS : 2 ≤ S)
    (hm : R*S ≤ X) (hf : Controlled R F) (hg : Controlled S G) :
    ShortPoly (R*S) (B^8) (F*G) := by
  have hr := (Nat.le_mul_of_pos_right R (show 0 < S by omega)).trans hm
  have hs := (Nat.le_mul_of_pos_left S (show 0 < R by omega)).trans hm
  obtain ⟨α,rfl,hα⟩ := hf.short (H.smaller hr) hR
  obtain ⟨β,rfl,hβ⟩ := hg.short (H.smaller hs) hS
  refine ⟨prodCoef R S α β,funext fun n => ?_,fun _ hq => ?_⟩
  · rw [prod_series,Pi.mul_apply]
  · exact prod_cost (j:=3) (k:=3) H (Icc_subset_Icc le_rfl hm hq) hα hβ

theorem self_shift (M : ℕ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F : ℤ → ℝ},
      Square M X F → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F F‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := gapSum M w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,large] with X hc H
  rintro T h V ⟨R,S,r,u,F,G,hR,hr,hg,hf,hfg,_,_,hL,rfl⟩ hh ha ht hm
  have hx : (1:ℝ) ≤ X := by exact_mod_cast H.pos
  have hl : 1 ≤ log X := by linarith [H.log]
  have hS := hr.size
  have hRS := hR.trans (Nat.le_mul_of_pos_right R (show 0 < S by omega))
  have hs : S ≤ R*S*R := (Nat.le_mul_of_pos_left S (show 0 < R by omega)).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  have hX : R*S*R ≤ X := by
    exact_mod_cast hL.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have e := hc (L:=(F*G)*F) ⟨hh,ha⟩ hs hL hr
    (fun H => product_control H hRS hR hX hfg hf) ht hm
  have eq : (fun n : ℤ => Bsum u S n.natAbs) = G := funext hg
  dsimp only at e
  rw [eq,mul_assoc (F*G) F G] at e
  exact (gap_div_bound w X T h _ _ hl hl).trans (e.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hC.le))


end
end Linnik2.Fen

end

/- FenBulk -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {F G : ℤ → ℝ}

theorem twin_spectrum :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {F : ℤ → ℝ}, Large X → Twin X F → Spectrum X C F := by
  obtain ⟨C,hC,h⟩ := coeff_bound
  refine ⟨2*C,by positivity,?_⟩
  intro X V H hv
  obtain ⟨R,F,_,hL,_,hf,rfl⟩ := hv
  obtain ⟨_,hr⟩ := limit_levels H
  have hr' := H.lengths.2.1.trans H.length_le
  obtain ⟨f,hf₁,hf₀,ef⟩ := hf.form H.lower hL
  obtain ⟨g,hg₁,hg₀,eg⟩ := hf.form H.lower hL
  let w (s : ℝ) := shapeCoeff (half f g s) X (limit X)
  refine ⟨(Icc 1 (limit X ^ 2)).filter Squarefree,fun q => w 1 q - w (-1) q,
    filter_subset_filter _ (Icc_subset_Icc_right hr),?_,?_⟩
  · intro q hq
    have h' (s : ℝ) (he : |s| ≤ 1) :
        |w s q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ) :=
      h H.lower hr' (half_bound he hf₁ hg₁) q (mem_Icc.mp (mem_filter.mp hq).1).1
    exact (abs_sub _ _).trans ((add_le_add (h' 1 (by norm_num)) (h' (-1) (by norm_num))).trans_eq
      (by ring))
  · intro n
    have hzero (s x : ℝ) (hx : 1 ≤ x) : half f g s x = 0 := by simp [half,hf₀ _ hx,hg₀ _ hx]
    simp only [w,sub_mul,sum_sub_distrib,← square_expansion X H.lower (hzero _),
      half_sum,ef n,eg n,Mean.normalize,Pi.mul_apply]
    ring

lemma Twin.le (h : Twin X F) (H : Large X) (hc : Skew.Band.mass X ≤ 2*log X) (n : ℤ) :
    |trim F n| ≤ tau n.natAbs ^ 2 * (4*log X) := by
  obtain ⟨R,F,_,hL,_,hf,rfl⟩ := h
  have hp : 0 < log X := by linarith [H.log]
  have ht := tau_nonneg n.natAbs
  by_cases hn : n = 0
  · rw [trim,ite_eq_left hn,abs_zero]; positivity
  obtain ⟨_,hl,_⟩ := H.lengths
  have hb := mul_le_mul_of_nonneg_left hc ht
  rw [trim,ite_eq_right hn,Mean.normalize,abs_div,abs_of_pos hp,Pi.mul_apply,abs_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    ((hf.le (hL.trans (hl.trans H.length_le)) hn).trans hb) ((hf.le (hL.trans (hl.trans H.length_le)) hn).trans hb)
      (abs_nonneg _) (by positivity)) hp.le).trans_eq ?_
  field_simp
  ring

private theorem both_signs (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hz : g 0 = 0) (X : ℕ) :
    (∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ≤ 2 * ∑ k ∈ Icc 1 (5*X), g k := by
  let S := Icc (-5*(X:ℤ)) (5*X)
  have half (T : Finset ℤ) (ht : T ⊆ S)
      (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ n ∈ T, g n.natAbs) ≤ ∑ k ∈ Icc 1 (5*X), g k := by
    have he : Icc 0 (5*X) = insert 0 (Icc 1 (5*X)) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    calc
      _ ≤ ∑ k ∈ Icc 0 (5*X), g k := by
        refine sum_le_sum_of_injOn Int.natAbs hi ?_ (fun _ _ => le_rfl)
          (fun _ _ _ => hg _)
        intro k hk
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
        obtain ⟨hl,hr⟩ := mem_Icc.mp (ht hn)
        exact mem_Icc.mpr (by omega)
      _ = _ := by rw [he,sum_insert (by simp),hz,zero_add]
  rw [← sum_filter_add_sum_filter_not _ (fun n => 0 ≤ n),two_mul]
  refine add_le_add (half _ (filter_subset _ _) ?_) (half _ (filter_subset _ _) ?_)
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega

lemma Twin.bulk (h : Twin X F) (H : Large X) (hc : Skew.Band.mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ 2 * ((5*X:ℕ)*(1+log (5*X:ℕ))^16 * (4*log X)^2) := by
  let g := fun n => tau n ^ 4 * (4*log X)^2
  have hg (n) : 0 ≤ g n := mul_nonneg (by positivity) (sq_nonneg _)
  have hz : g 0 = 0 := by simp [g,tau]
  refine le_trans (b:=∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ?_ ?_
  · refine sum_le_sum fun n _ => ?_
    have e := h.le H hc n
    exact (sq_le_sq' ((abs_le.mp e).1) (abs_le.mp e).2).trans_eq (by unfold g; ring)
  · refine (both_signs g hg hz X).trans ?_
    unfold g
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (fourth _) (sq_nonneg _)) zero_le_two

theorem Twin.diag (h : Twin X F) (H : Large X) (hc : Skew.Band.mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ (160*3^16) * X * log X^18 := by
  have h0 : 1 ≤ log X := by linarith [H.log]
  have hx := H.pos
  have hh : 1 + log (↑(5*X:ℕ)) ≤ 3 * log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)),H.log]
  have hh' := log_natCast_nonneg (5*X)
  refine (h.bulk H hc).trans ?_
  calc
    _ ≤ 2 * (((5*X:ℕ):ℝ)*(3*log X)^16 * (4*log X)^2) := by gcongr
    _ = _ := by push_cast; ring

theorem twin_diagonal (R : ℕ) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ}, Twin X F → ShortPoly R D W →
      realBulk X (trim F) + realBulk X W ≤ C * X * log X^18 := by
  refine ⟨160*3^16 + 11*(R*D)^2,by positivity,?_⟩
  filter_upwards [large,cheap] with X H hc
  intro F W hf hw
  rw [add_mul,add_mul]
  exact add_le_add (hf.diag H hc) (fixed_diag hw H)


end
end Linnik2.Fen

end

/- FenWash -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {F G : ℤ → ℝ} {c : ℤ}

lemma Twin.short (h : Twin X F) (H : Large X) {B : ℝ} (hb : Budget X B) :
    ShortPoly (length X) (B^8) F := by
  obtain ⟨R,F,hR,_,hr,hf,rfl⟩ := h
  obtain ⟨α,he,hα⟩ := product_control hb hR hR (hr.trans H.length_le) hf hf
  apply Short_extend _ (by positivity) hr
  refine ⟨fun q => α q / log X,?_,?_⟩
  · rw [he]
    funext n
    simp only [Mean.normalize,series,sum_div]
    exact sum_congr rfl fun _ _ => by split <;> simp
  · intro q hq
    have h1 : 1 ≤ log X := by linarith [H.log]
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le h1)]
    exact (div_le_self (abs_nonneg _) h1).trans (hα q hq)

theorem twin_coefficients :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ F, Twin X F →
      ShortPoly (length X) (C*(X:ℝ)^(0.000001:ℝ)) F := by
  obtain ⟨D,hD,hd⟩ := budget_exists (0.000001/8) (by norm_num)
  refine ⟨D^8,one_le_pow₀ hD,?_⟩
  filter_upwards [large,eventually_ge_atTop 2] with X h hx
  intro F hf
  have e := hf.short h (hd X hx)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (0.000001/8:ℝ)*(↑(8:ℕ):ℝ) = 0.000001 by norm_num] at e
  exact e

theorem twin_polys (R : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ},
      Twin X F → ShortPoly R D W → Loose X B F ∧ Loose X B W := by
  obtain ⟨A,hA,ha⟩ := twin_coefficients
  refine ⟨A+D,le_add_of_le_of_nonneg hA hD,?_⟩
  filter_upwards [ha,long_enough R,large] with X he hl H
  intro F W hf hw
  refine ⟨(he F hf).weaken (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD)
    (by positivity)),(Short_extend hw hD hl.1).weaken ?_⟩
  exact (le_add_of_nonneg_left (zero_le_one.trans hA)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
      (by exact_mod_cast H.pos) (by norm_num)))

theorem prepared (M : ℕ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2)
    (hw' : ∀ x : ℝ, |(w x).re| ≤ 1) (R : ℕ) (D : ℝ) (hr : 2 ≤ R) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {F W : ℤ → ℝ},
      Square M X F → ShortPoly R D W → 1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      Function.Periodic F (T:ℤ) ∧ Function.Periodic W (T:ℤ) ∧
      Ready w X T F W (C*(X:ℝ)^(0.999999:ℝ)) := by
  obtain ⟨B,hB,hb⟩ := twin_polys R D (zero_le_one.trans hd)
  obtain ⟨C,hC,hc⟩ := term_cross w hw R D B hr hd hB
  obtain ⟨Y,hY,hy⟩ := self_shift M w hw
  let E := C + Y + (B^2+B^2)
  have hc' : C ≤ E := by unfold E; linarith [sq_nonneg B]
  have hy' : Y ≤ E := by unfold E; linarith [sq_nonneg B]
  have ht' : B^2+B^2 ≤ E := by unfold E; linarith
  have h1 : B^2 ≤ E := (le_add_of_nonneg_right (sq_nonneg B)).trans ht'
  refine ⟨E,hC.trans_le hc',?_⟩
  filter_upwards [hb,hc,hy,large] with X e k y H
  intro T F W hf hw₀ hT hm
  obtain ⟨a,b⟩ := e (hf.twin) hw₀
  have he (d) (hd' : d ∈ Icc 1 (length X)) := hm d (Icc_subset_Icc le_rfl H.length_le hd')
  refine ⟨Short_period a he,Short_period b he,?_⟩
  rintro h ⟨hh,ha⟩
  obtain ⟨e₁,e₂⟩ := trim_large H.pos H.level hB a b hh ha hw'
  have mul {q : ℝ} (h : q ≤ E) := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (X:ℝ)^(0.999999:ℝ) by positivity)
  exact ⟨(y hf hh ha hT hm).trans (mul hy'),(k a hw₀ hh ha hT hm).trans (mul hc'),
    (k b hw₀ hh ha hT hm).trans (mul hc'),e₁.trans (mul h1),e₂.trans (mul ht')⟩

open GBLin.RowWeight

theorem wash_sq (M : ℕ) (hd : 0 < d) (hc : c ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, Square M X F →
        ∃ W : ℤ → ℝ, ShortPoly R D W ∧ ms X (wash (jump d c X) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := twin_spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := diffuse hd hc hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := twin_diagonal R D
  obtain ⟨E,hE,h⟩ := prepared M w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1,repeated hd hc (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.twin
  obtain ⟨W,hw',hg⟩ := (hc' H hp).project hC (Nat.le_succ Y)
  refine ⟨W,hw',?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (jump d c X) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (jump d c X) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * atom (jump d c X) ≤ ε/3 := h₆
  have hh : RowWeight.mass w * (C^2 * leakage X Y (jump d c X)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]


end
end Linnik2.Fen

end

/- FenRule -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

def fromPrime (a : ℕ → ℕ) : Rule where
  wt q := ∑ p ∈ q.primeFactors, a p
  add := by
    intro x y h
    have hc := Nat.coprime_of_squarefree_mul h
    obtain ⟨h₁,h₂⟩ := (Nat.squarefree_mul hc).mp h
    rw [Nat.primeFactors_mul h₁.ne_zero h₂.ne_zero,
      sum_union ((Nat.disjoint_primeFactors h₁.ne_zero h₂.ne_zero).mpr hc)]

def units (j : ℕ) := 100000*2^j
def slots (j : ℕ) := units j + 2^j

def charge (y j p : ℕ) := ⌈units j * log p / log y⌉₊

def rule (P : Finset ℕ) (y j : ℕ) :=
  fromPrime (fun p => if p ∈ P then charge y j p else slots j + 1)

lemma units_pos (j : ℕ) : 0 < units j := by unfold units; positivity

lemma graded (hs : q.primeFactors ⊆ P) (y j : ℕ) :
    (rule P y j).wt q = ∑ p ∈ q.primeFactors, charge y j p :=
  sum_congr rfl fun _ hp => ite_eq_left (hs hp)

lemma confined (h : (rule P y j).wt q ≤ slots j) : q.primeFactors ⊆ P := by
  intro p hp
  by_contra hno
  have hx := single_le_sum (s:=q.primeFactors)
    (f:=fun x => if x ∈ P then charge y j x else slots j + 1)
    (fun _ _ => Nat.zero_le _) hp
  rw [ite_eq_right hno] at hx
  exact (Nat.not_succ_le_self _) (hx.trans h)

lemma scale_sum (hq : Squarefree q) (y j : ℕ) :
    (∑ p ∈ q.primeFactors, (units j:ℝ)*log p/log y) =
      units j * log q / log y := by
  rw [← sum_div,← mul_sum]
  have hn (p : ℕ) (hp : p ∈ q.primeFactors) : (p:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← Real.log_prod hn,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hq]

lemma admitted (hs : q.primeFactors ⊆ P) (hq : Squarefree q) (hy : 1 < y)
    (h : q ≤ y) (hc : q.primeFactors.card ≤ 2^j) :
    (rule P y j).wt q ≤ slots j := by
  have hh : 0 < log y := log_pos (by exact_mod_cast hy)
  rw [graded hs,slots]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_sum,Nat.cast_add]
  calc
    _ ≤ ∑ p ∈ q.primeFactors, ((units j:ℝ)*log p/log y + 1) := by
      refine sum_le_sum fun p _ => ?_
      have := Real.log_natCast_nonneg p
      exact (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by
      rw [sum_add_distrib,scale_sum hq,sum_const,nsmul_eq_mul,mul_one]
      refine add_le_add ((div_le_iff₀ hh).mpr ?_) (Nat.cast_le.mpr hc)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero)) (by exact_mod_cast h)) (by positivity)

lemma admitted_bound (hy : 1 < y) (hq : Squarefree q) (h : (rule P y j).wt q ≤ slots j) :
    (q:ℝ) ≤ (y:ℝ)^(1.00001:ℝ) := by
  have hc := confined h
  rw [graded hc,slots] at h
  have hh : 0 < log y := log_pos (by exact_mod_cast hy)
  have he : (units j:ℝ) * log q / log y ≤ (units j:ℝ) + (↑(2^j:ℕ):ℝ) := by
    rw [←scale_sum hq]
    refine le_trans ?_ (by exact_mod_cast h : ((∑ p ∈ q.primeFactors, charge y j p:ℕ):ℝ) ≤ _)
    rw [Nat.cast_sum]
    exact sum_le_sum fun _ _ => Nat.le_ceil _
  have ht := (div_le_iff₀ hh).mp he
  have hq' := Nat.pos_of_ne_zero hq.ne_zero
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity)]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (units_pos j) : (0:ℝ) < units j)
  exact ht.trans_eq (by unfold units; push_cast; ring)


end
end Linnik2.Fen

end

/- FenLabels -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {Z : Sieve.Shell.Band} {A : Finset Z.Idx}

def numbers (Z : Sieve.Shell.Band) (U : Finset (Finset Z.Idx)) :=
  U.image (modOf Z)

def bright (Z : Sieve.Shell.Band) (y j : ℕ) :=
  Hybrid.front (partition Z y) j univ

def alphabet (Z : Sieve.Shell.Band) (y j : ℕ) :=
  (bright Z y j).image Z.num

def grading (Z : Sieve.Shell.Band) (y j : ℕ) :=
  rule (alphabet Z y j) y j

def kept (Z : Sieve.Shell.Band) (y j : ℕ) :=
  (bright Z y j).powerset.filter (fun A => (grading Z y j).wt (modOf Z A) ≤ slots j)

lemma kept_iff {q : ℕ} (hq : Squarefree q) :
    q ∈ numbers Z (kept Z y j) ↔ (grading Z y j).wt q ≤ slots j := by
  constructor
  · intro h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp ha).2
  intro h
  have hc : q.primeFactors ⊆ (bright Z y j).image Z.num := confined h
  let A := (bright Z y j).filter (fun p => Z.num p ∈ q.primeFactors)
  have him : A.image Z.num = q.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact (mem_filter.mp ha).2
    · intro hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hc hp)
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hp⟩,rfl⟩
  have he : modOf Z A = q := by
    have e := Nat.prod_primeFactors_of_squarefree hq
    rw [←him,prod_image (show Set.InjOn Z.num A from fun _ _ _ _ e => Subtype.ext e)] at e
    exact e
  exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),by rw [he]; exact h⟩,he⟩

lemma kept_empty (Z : Sieve.Shell.Band) (y j : ℕ) : ∅ ∈ kept Z y j := by
  simp [kept,grading,rule,fromPrime,modOf]

lemma kept_small (hy : 1 < y) (ha : A ∈ kept Z y j) :
    (modOf Z A:ℝ) ≤ (y:ℝ)^(1.00001:ℝ) :=
  admitted_bound hy (modOf_free _ _) (mem_filter.mp ha).2

lemma kept_contains (hy : 1 < y) (hz : ∀ p, Z.num p ≤ y) :
    Hybrid.short Z.num (partition Z y) j y K j ⊆ kept Z y j := by
  intro A ha
  have hi : A ⊆ bright Z y j := mem_powerset.mp (Hybrid.prefix_inside ha)
  have hb : Hybrid.front (partition Z y) j A = A := filter_true_of_mem (mem_filter.mp ha).2
  have hm := (mem_filter.mp (mem_filter.mp ha).1).2
  rw [hb] at hm
  change modOf Z A ≤ y at hm
  have hc := Hybrid.number_hits (A:=A) (D:=1) hz hy (modOf_pos Z A)
    (by rw [pow_one];exact hm) (fun _ hp => dvd_prod_of_mem _ hp) (mem_filter.mp ha).2
  rw [one_mul] at hc
  refine mem_filter.mpr ⟨mem_powerset.mpr hi,admitted ?_ (modOf_free _ _) hy hm ?_⟩
  · rw [prime_factors]
    exact image_subset_image hi
  · rw [prime_factors]
    exact card_image_le.trans hc

lemma kept_rated (Z : Sieve.Shell.Band) (hy : 1 < y) (hs : 2 ≤ S)
    (hl : (y:ℝ)^(1.00001:ℝ) < S) :
    ∃ u : ℝ → ℝ, Rated (grading Z y j) (slots j) S u ∧
      ∀ n : ℤ, GBLin.ShiftDisp.Bsum u S n.natAbs = box (numbers Z (kept Z y j)) n := by
  let P := numbers Z (kept Z y j)
  have sub : P ⊆ Ico 1 S := by
    intro q hq
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hq
    exact mem_Ico.mpr ⟨modOf_pos _ _,by exact_mod_cast (kept_small hy ha).trans_lt hl⟩
  refine ⟨pack S P (fun _ => 1),⟨hs,?_,pack_zero _ _ _,?_⟩,pack_sum hs sub _⟩
  · intro x
    unfold UnitHeight.pack
    split <;> norm_num
  · intro q hq
    rw [pack_at hs sub (Nat.pos_of_ne_zero hq.ne_zero)]
    simp only [P,kept_iff hq]


end
end Linnik2.Fen

end

/- FenJoin -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

def joined (P Q : Finset ℕ) := (P ×ˢ Q).image AP.join

def Clear (P : Finset ℕ) := ∀ q ∈ P, Squarefree q

def Separate (P Q : Finset ℕ) := ∀ p ∈ P, ∀ q ∈ Q, Nat.Coprime p q

lemma Separate.inj (h : Separate P Q) (hp : Clear P) :
    Set.InjOn AP.join (P ×ˢ Q : Finset (ℕ × ℕ)) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hc e
  change a*b = c*d at e
  obtain ⟨ha,hb⟩ := mem_product.mp ha
  obtain ⟨hc,hd⟩ := mem_product.mp hc
  have e₁ : a ∣ c := (h _ ha _ hd).dvd_of_dvd_mul_right (e ▸ dvd_mul_right a b)
  have e₂ : c ∣ a := (h _ hc _ hb).dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right c d)
  have he := Nat.dvd_antisymm e₁ e₂
  exact Prod.ext he (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hp _ ha).ne_zero)
    (e.trans (by rw [he])))

lemma Separate.free (h : Separate P Q) (hp : Clear P) (hq : Clear Q) :
    Clear (joined P Q) := by
  intro d hd
  obtain ⟨⟨a,b⟩,e,rfl⟩ := mem_image.mp hd
  obtain ⟨ha,hb⟩ := mem_product.mp e
  exact (Nat.squarefree_mul (h _ ha _ hb)).mpr ⟨hp _ ha,hq _ hb⟩

lemma Separate.eq (h : Separate P Q) (hp : Clear P) :
    box (joined P Q) = box P * box Q := by
  funext n
  rw [joined,Pi.mul_apply,Half.box,Half.box,Half.box,pulse,pulse,pulse,sum_image (h.inj hp),sum_product,sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  simp only [one_mul,AP.join,wave_mul (h _ ha _ hb),Pi.mul_apply]

lemma Clear.eval (h : Clear P) : box P 1 = worth P (fun _ => 1) := by
  apply sum_congr rfl
  intro q hq
  rw [wave_free (h _ hq) (by simp),one_mul,mul_one]

lemma numbers_clear (Z : Sieve.Shell.Band) (U : Finset (Finset Z.Idx)) :
    Clear (numbers Z U) := by
  intro q hq
  obtain ⟨A,_,rfl⟩ := mem_image.mp hq
  exact modOf_free _ _

lemma hub_clear (hb : 0 < B) : Clear (hub (wheel B)) :=
  fun _ hd => ((hub_iff (wheel_pos hb)).mp hd).1

lemma hub_off (hb : 0 < B) (U : Finset (Finset (band B y).Idx)) :
    Separate (hub (wheel B)) (numbers _ U) := by
  intro a ha q hq
  obtain ⟨A,_,rfl⟩ := mem_image.mp hq
  have h := ((hub_iff (wheel_pos hb)).mp ha).2
  exact Nat.Coprime.of_dvd_left h (Nat.coprime_prod_right_iff.mpr fun p _ =>
    ((band B y).prime p).coprime_iff_not_dvd.mpr (factor_clear p) |>.symm)

lemma kept_off (Z : Sieve.Shell.Band) (y K j : ℕ) :
    Separate (numbers Z (Hybrid.rest Z y K j)) (numbers Z (kept Z y j)) := by
  intro a ha q hq
  obtain ⟨A,ha',rfl⟩ := mem_image.mp ha
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hq
  refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun t ht =>
    Z.pair (fun he => ?_)
  have hx := (mem_filter.mp ha').2 p hp
  have ht' := (mem_filter.mp (mem_powerset.mp (mem_filter.mp hc).1 ht)).2
  exact hx.not_gt (he ▸ ht' : (partition Z y p).val < j)

lemma numbers_price (Z : Sieve.Shell.Band) (U : Finset (Finset Z.Idx)) :
    box (numbers Z U) 1 = Hybrid.price Z U := by
  rw [(numbers_clear Z U).eval,worth,numbers,sum_image (modOf_inj _).injOn]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_one,Skew.Band.mu,ite_eq_left (modOf_free _ _),diag_id]


end
end Linnik2.Fen

end

/- FenSets -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

def baseSet (B y K j : ℕ) :=
  joined (hub (wheel B)) (numbers (band B y) (Hybrid.rest _ y K j))

def rightSet (B y j : ℕ) := numbers (band B y) (kept _ y j)

def full (B y K j : ℕ) := joined (baseSet B y K j) (rightSet B y j)

def sizeOfSet (P : Finset ℕ) := worth P (fun _ => 1)

lemma base_clear (hb : 0 < B) (y K j : ℕ) : Clear (baseSet B y K j) :=
  (hub_off hb _).free (hub_clear hb) (numbers_clear _ _)

lemma split_apart (hb : 0 < B) (y K j : ℕ) :
    Separate (baseSet B y K j) (rightSet B y j) := by
  intro d hd q hq
  obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hd
  obtain ⟨ha,he⟩ := mem_product.mp he
  exact Nat.coprime_mul_iff_left.mpr ⟨hub_off hb (kept _ y j) _ ha q hq,
    kept_off (band B y) y K j _ he _ hq⟩

lemma full_clear (hb : 0 < B) (y K j : ℕ) : Clear (full B y K j) :=
  (split_apart hb y K j).free (base_clear hb y K j) (numbers_clear _ _)

lemma box_base (hb : 0 < B) (y K j : ℕ) :
    box (baseSet B y K j) = box (hub (wheel B)) *
      box (numbers (band B y) (Hybrid.rest _ y K j)) :=
  (hub_off hb _).eq (hub_clear hb)

lemma box_full (hb : 0 < B) (y K j : ℕ) :
    box (full B y K j) = box (baseSet B y K j) * box (rightSet B y j) :=
  (split_apart hb y K j).eq (base_clear hb y K j)

lemma size_base (hb : 0 < B) (y K j : ℕ) :
    sizeOfSet (baseSet B y K j) = residueMass B * Hybrid.price (band B y) (Hybrid.rest _ y K j) := by
  rw [sizeOfSet,←(base_clear hb y K j).eval,box_base hb,Pi.mul_apply,numbers_price]
  have hh : box (hub (wheel B)) 1 = residueMass B := by
    simpa [Half.box,Full.scale] using hub_value hb 1
  rw [hh]

lemma size_full (hb : 0 < B) (y K j : ℕ) :
    sizeOfSet (full B y K j) = residueMass B *
      (Hybrid.price (band B y) (kept _ y j) * Hybrid.price (band B y) (Hybrid.rest _ y K j)) := by
  rw [sizeOfSet,←(full_clear hb y K j).eval,box_full hb,Pi.mul_apply,rightSet,numbers_price,
    (base_clear hb y K j).eval,← sizeOfSet,size_base hb]
  ring

lemma price_floor (Z : Sieve.Shell.Band) (hy : 1 < y) (hz : ∀ p, Z.num p ≤ y) (K j : ℕ) :
    Hybrid.price Z (Hybrid.total Z y K j) ≤
      Hybrid.price Z (kept Z y j) * Hybrid.price Z (Hybrid.rest Z y K j) := by
  have ht := zero_le_one.trans (mass_lower Z.law (Hybrid.tail_zero Z y K j))
  unfold Hybrid.total Hybrid.price Shell.mass Shell.diag
  rw [Hybrid.factored (show j ≤ j from le_rfl)]
  refine mul_le_mul_of_nonneg_right ?_ ht
  exact sum_le_sum_of_subset_of_nonneg (kept_contains hy hz) (fun A _ _ =>
    prod_nonneg fun p _ => mul_nonneg (zero_le_one.trans (Z.law.lo p)) rate_nn)

lemma size_min (hb : 0 < B) (y K j : ℕ) : 1 ≤ sizeOfSet (full B y K j) := by
  rw [size_full hb]
  exact one_le_mul_of_one_le_of_one_le (residue_ge B)
    (one_le_mul_of_one_le_of_one_le (mass_lower (band ..).law (kept_empty ..))
      (mass_lower (band ..).law (Hybrid.tail_zero ..)))


end
end Linnik2.Fen

end

/- FenScale -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Skew.Band (ceiling ceiling_size ceiling_bounds)
open Words

def depthY (N : ℕ) := Skew.Band.ceiling (log N) 0.28565

lemma depthY_bounds : ∀ᶠ N : ℕ in atTop, 2 ≤ depthY N ∧ depthY N ≤ N ∧
    (depthY N:ℝ) ≤ (N:ℝ)^(0.28566:ℝ) ∧
    0.285655*log N ≤ log (depthY N) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop 200000] with N hn ht'
  change 200000 ≤ log N at ht'
  have hx : (depthY N:ℝ) ≤ (N:ℝ)^(0.28566:ℝ) := by
    rw [show (0.28566:ℝ) = 0.28565+0.00001 by norm_num]
    exact ceiling_size hn ht' (by norm_num : (0:ℝ) ≤ 0.28565)
  have hy : depthY N ≤ N := Nat.cast_le (α:=ℝ) |>.mp (hx.trans
    (rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)))
  obtain ⟨h₁,h₂,-⟩ := ceiling_bounds ht' (by norm_num : (0:ℝ) ≤ 0.28565)
  refine ⟨h₁,hy,hx,?_⟩
  have h := log_le_log (exp_pos _) h₂.le
  rw [log_exp,show (0.28565:ℝ)+0.000005=0.285655 by norm_num] at h
  exact h

lemma depthY_grows : Tendsto depthY atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (by norm_num : (0:ℝ)<0.28565+0.000005)))))
  exact Eventually.of_forall fun _ => Nat.le_succ _


theorem value (p : Setting) (j : ℕ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 2 ≤ depthY N ∧ wheel B ≤ depthY N ∧
    wheel B*N ≤ depthY N ^ 5 ∧ depthY N ≤ limit (wheel B*N) ∧
    log (wheel B*N : ℕ) ≤ 3.501 * sizeOfSet (full B (depthY N) p.width j) := by
  obtain ⟨C,hC,hc⟩ := profile_approx hB
  have w₀ := wheel_pos hB
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,depthY_bounds,depthY_grows.eventually_ge_atTop (wheel B),
    depthY_grows.eventually (sharp_mass hB),
    hl.eventually_ge_atTop (200000*(1+C+log (wheel B)))] with N hn hy hw hs hm
  have hlog : log (↑(wheel B*N : ℕ)) = log (wheel B)+log N := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  change 200000*(1+C+log (wheel B)) ≤ log N at hm
  have hnn := log_natCast_nonneg (wheel B)
  have hw' := hy.2.2.2
  refine ⟨hn,hy.1,hw,?_,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply (log_le_log_iff (by positivity) (by have := hy.1;positivity)).mp
    rw [hlog,Nat.cast_pow,log_pow]
    push_cast
    linarith only [hm,hw',hC,hnn]
  · have h := (ceiling_bounds (show 200000 ≤ log (↑(wheel B*N : ℕ)) by
      linarith only [hm,hC,hlog,hnn]) (by norm_num : (0:ℝ) ≤ 0.4748)).2.1
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_trans _ h.le
    apply hy.2.2.1.trans
    rw [rpow_def_of_pos (by positivity),exp_le_exp]
    linarith only [hm,hC,hlog,hnn]
  · have he := Hybrid.strong_price p.pos (fun _ => top _) p.cost hs j
    rw [Hybrid.price,mass_id] at he
    have t := mul_le_mul_of_nonneg_left he (zero_le_one.trans (residue_ge B))
    rw [mul_left_comm (residueMass B)] at t
    have q := (abs_le.mp (hc _ (w₀.trans_le hw))).1
    have he' := mul_le_mul_of_nonneg_left
      (price_floor (band B (depthY N)) hy.1 (fun _ => top _) p.width j)
      (zero_le_one.trans (residue_ge B))
    rw [size_full hB]
    linarith only [t,q,hlog,hm,hC,hw',hnn,he']


end
end Linnik2.Fen

end

/- FenRoom -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Skew.Band (ceiling ceiling_size ceiling_bounds smoothLength cutoff size a)

def shortR (X : ℕ) := ceiling (log X) 0
def longS (X : ℕ) := ceiling (log X) 0.28566

lemma limit_low (h : Large X) : (X:ℝ)^(0.474805:ℝ) < limit X := by
  have hx := h.pos
  rw [Real.rpow_def_of_pos (by positivity),mul_comm,show (0.474805:ℝ)=0.4748+0.000005 by norm_num]
  exact (ceiling_bounds h.log (by norm_num : (0:ℝ) ≤ 0.4748)).2.1

lemma length_low (h : Large X) : (X:ℝ)^(0.594805:ℝ) ≤ length X := by
  have hx := h.pos
  have hl : (X:ℝ)^(0.12:ℝ) ≤ smoothLength X := by
    rw [smoothLength,cutoff,show size a = 0.12499 by norm_num [size,a],
      Real.rpow_def_of_pos (by positivity),mul_comm]
    have hh : 2 ≤ exp (0.00499*log X) := by
      linarith [h.log,add_one_le_exp (0.00499*log X)]
    have hh' : 1 ≤ exp (0.12*log X) :=
      one_le_exp_iff.mpr (mul_nonneg (by norm_num) (log_natCast_nonneg _))
    have he := mul_le_mul_of_nonneg_left hh (zero_le_one.trans hh')
    rw [←exp_add,←add_mul,show (0.12:ℝ)+0.00499 = 0.12499 by norm_num] at he
    linarith only [he,hh',Nat.lt_floor_add_one (exp (0.12499*log X))]
  rw [length,Nat.cast_mul,show (0.594805:ℝ) = 0.474805+0.12 by norm_num,
    Real.rpow_add (by positivity)]
  exact mul_le_mul (limit_low h).le hl (by positivity) (by positivity)

structure Room (X R S : ℕ) : Prop where
  low : 2 ≤ R
  high : 2 ≤ S
  level : ((R*S:ℕ):ℝ) ≤ (X:ℝ)^(0.28568:ℝ)
  slope : ((R*S*R:ℕ):ℝ) ≤ (X:ℝ)^(0.2857:ℝ)
  cap : R*S ≤ limit X
  total : (R*S)*(R*S) ≤ length X

lemma room (h : Large X) : Room X (shortR X) (longS X) := by
  have hx := h.pos
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hr : (shortR X:ℝ) ≤ (X:ℝ)^(0.00001:ℝ) :=
    by simpa [shortR] using ceiling_size hx h.log (le_refl 0)
  have hs : (longS X:ℝ) ≤ (X:ℝ)^(0.28567:ℝ) :=
    by rw [show (0.28567:ℝ) = 0.28566+0.00001 by norm_num]
       exact ceiling_size hx h.log (by norm_num : (0:ℝ) ≤ 0.28566)
  have he : ((shortR X*longS X:ℕ):ℝ) ≤ (X:ℝ)^(0.28568:ℝ) := by
    rw [Nat.cast_mul,show (0.28568:ℝ) = 0.00001+0.28567 by norm_num,Real.rpow_add (by positivity)]
    exact mul_le_mul hr hs (by positivity) (by positivity)
  refine ⟨(ceiling_bounds h.log (le_refl 0)).1,
    (ceiling_bounds h.log (by norm_num : (0:ℝ) ≤ 0.28566)).1,he,?_,?_,?_⟩
  · rw [Nat.cast_mul]
    refine (mul_le_mul he hr (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx' (by norm_num)
  · exact Nat.cast_le.mp (he.trans ((rpow_le_rpow_of_exponent_le hx' (by norm_num)).trans
      (limit_low h).le))
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    refine (mul_le_mul he he (by positivity) (by positivity)).trans (le_trans ?_ (length_low h))
    rw [← Real.rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx' (by norm_num)


end
end Linnik2.Fen

end

/- FenSupport -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Skew.Band (ceiling_bounds)

lemma base_range (hb : 0 < B) (hy : 1 < y) (hc : (K:ℝ)*carry j ≤ 0.00001)
    (hR : (wheel B:ℝ)*(y:ℝ)^(0.00001:ℝ) < R) :
    baseSet B y K j ⊆ Ico 1 R := by
  intro d hd
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hd
  obtain ⟨ha,hb'⟩ := mem_product.mp h
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hb'
  have hw := wheel_pos hb
  have he := (hub_iff hw).mp ha
  refine mem_Ico.mpr ⟨Nat.mul_pos (Nat.pos_of_ne_zero he.1.ne_zero) (modOf_pos _ _),?_⟩
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [AP.join,Nat.cast_mul]
  refine lt_of_le_of_lt (mul_le_mul (Nat.cast_le.mpr (Nat.le_of_dvd hw he.2))
    ?_ (by positivity) (by positivity)) hR
  exact (Hybrid.cost_of_tail (by omega : 0 < y) (fun _ => top _) hA).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hy.le) hc)

lemma right_range (hy : 1 < y) (hS : (y:ℝ)^(1.00001:ℝ) < S) :
    rightSet B y j ⊆ Ico 1 S := by
  intro d hd
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
  exact mem_Ico.mpr ⟨modOf_pos _ _,by exact_mod_cast (kept_small hy ha).trans_lt hS⟩

lemma joined_range (hp : P ⊆ Ico 1 R) (hq : Q ⊆ Ico 1 S) :
    joined P Q ⊆ Ico 1 (R*S) := by
  intro d hd
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hd
  obtain ⟨ha,hb⟩ := mem_Ico.mp (hp (mem_product.mp h).1)
  obtain ⟨hc,he⟩ := mem_Ico.mp (hq (mem_product.mp h).2)
  exact mem_Ico.mpr ⟨Nat.mul_pos ha hc,Nat.mul_lt_mul_of_lt_of_lt hb he⟩

lemma box_control (h : P ⊆ Ico 1 R) : Controlled R (box P) :=
  ⟨_,_,h,fun _ _ => by simp,rfl⟩

lemma squared (hb : 0 < B) (hy : 1 < y) (hc : (K:ℝ)*carry j ≤ 0.00001)
    (hR : (wheel B:ℝ)*(y:ℝ)^(0.00001:ℝ) < R) (hS : (y:ℝ)^(1.00001:ℝ) < S)
    (h : Room X R S) :
    let V := box (full B y K j)
    Square (slots j) X (Skew.Band.Mean.normalize X (V*V)) := by
  intro V
  obtain ⟨u,hu,he⟩ := kept_rated (j:=j) (band B y) hy h.high hS
  have ha := base_range hb hy hc hR
  have hf := box_control (joined_range ha (right_range (B:=B) (j:=j) hy hS))
  change Controlled _ (box (full B y K j)) at hf
  rw [box_full hb] at hf
  refine ⟨R,S,_,u,_,_,h.low,hu,he,box_control ha,hf,h.cap,h.total,h.slope,?_⟩
  rw [show V = _ from box_full hb y K j]
  rfl


end
end Linnik2.Fen

end

/- FenFit -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Skew.Band (ceiling_bounds)

structure Fits (B N y : ℕ) : Prop where
  low : 1 < y
  large : Large (wheel B*N)
  bottom : (wheel B:ℝ)*(y:ℝ)^(0.00001:ℝ) < shortR (wheel B*N)
  top : (y:ℝ)^(1.00001:ℝ) < longS (wheel B*N)
  total : (y:ℝ)^(0.00001:ℝ)*(y:ℝ)^(1.00001:ℝ) < limit N
  cap : wheel B * N ≤ y^5

lemma fitted (hb : 0 < B) : ∀ᶠ N : ℕ in atTop, Fits B N (depthY N) := by
  have hw := wheel_pos hb
  have hw' := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.000002)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,(dilation hw).eventually large,depthY_bounds,
    hw'.eventually_ge_atTop (wheel B:ℝ)] with N H H' hy hw''
  have hn := H.pos
  have hx : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have ho : (wheel B:ℝ) ≤ (N:ℝ)^(0.000002:ℝ) := hw''
  have hd : (N:ℝ) ≤ (↑(wheel B*N:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hw)
  have upper {t : ℝ} (ht : 0 ≤ t) :
      (depthY N:ℝ)^t ≤ (N:ℝ)^((0.28566:ℝ)*t) := by
    rw [Real.rpow_mul (by positivity)]
    exact rpow_le_rpow (Nat.cast_nonneg _) hy.2.2.1 ht
  have lo {t : ℝ} (ht : 0 ≤ t) :
      (N:ℝ)^(t+0.000005) < Skew.Band.ceiling (log (wheel B*N:ℕ)) t := by
    refine lt_of_le_of_lt (rpow_le_rpow (by positivity) hd (by positivity)) ?_
    rw [Real.rpow_def_of_pos (by positivity),mul_comm]
    exact (ceiling_bounds H'.log ht).2.1
  refine ⟨hy.1,H',?_,?_,?_,?_⟩
  · refine (mul_le_mul ho (upper (by norm_num)) (by positivity) (by positivity)).trans_lt
      (lt_of_le_of_lt ?_ (lo (le_refl 0)))
    rw [← Real.rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  · exact (upper (by norm_num)).trans_lt ((rpow_le_rpow_of_exponent_le hx (by norm_num)).trans_lt
      (lo (by norm_num : (0:ℝ) ≤ 0.28566)))
  · refine (mul_le_mul (upper (by norm_num)) (upper (by norm_num))
      (by positivity) (by positivity)).trans_lt (lt_of_le_of_lt ?_ (limit_low H))
    rw [← Real.rpow_add (by positivity)]
    exact rpow_le_rpow_of_exponent_le hx (by norm_num)
  · apply Nat.cast_le (α:=ℝ) |>.mp
    have hp := hy.1
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Nat.cast_mul,Nat.cast_pow,log_pow,log_mul (by positivity) (by positivity)]
    have ht := log_le_log (Nat.cast_pos.mpr hw) ho
    rw [Real.log_rpow (by positivity)] at ht
    push_cast
    linarith only [hy.2.2.2,ht,H.log]

variable (p₀ : Setting)
def labels (j B N : ℕ) := full B (depthY N) p₀.width j

lemma support (j : ℕ) (hb : 0 < B) (hc : (p₀.width:ℝ)*carry j ≤ 0.00001)
    (hf : Fits B N (depthY N)) : labels p₀ j B N ⊆ Ico 1 (limit (wheel B*N)) :=
  (joined_range (base_range hb hf.low hc hf.bottom) (right_range hf.low hf.top)).trans
    (Ico_subset_Ico_right (room hf.large).cap)


end
end Linnik2.Fen

end

/- FenPeriod -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open GBLin.ShiftDisp GBLin.ShiftSel

lemma divides_wheel (hq : Squarefree q) (hn : q ≤ n) : q ∣ wheel n.factorial := by
  have he : q.primeFactors ⊆ (wheel n.factorial).primeFactors := by
    intro p hp
    have hq' := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hq',wheel_dvd hq'
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans hn),
      (wheel_pos (Nat.factorial_pos _)).ne'⟩
  have hh := (prod_dvd_prod_of_subset _ _ id he).trans (Nat.prod_primeFactors_dvd _)
  exact (Nat.prod_primeFactors_of_squarefree hq) ▸ hh

lemma periodic_ram (hq : Squarefree q) (hn : q ≤ n) :
    Periodic (fun z : ℤ => (ramSum q z.natAbs:ℝ)) (wheel n.factorial:ℤ) := by
  intro z
  have he : q ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.pos_of_ne_zero hq.ne_zero,hn⟩
  dsimp only
  rw [div_ram he,div_ram he]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ∣ q
  · simp only [dvd_add_left (Int.natCast_dvd_natCast.mpr (hd.trans (divides_wheel hq hn)))]
  · simp [Skew.Band.Mean.coeff,hd]

variable {F : ℤ → ℝ}

theorem project_low (h : Spectrum X C F) (hc : 0 < C) {Y : ℕ} (hr : Y ≤ R) :
    ∃ W : ℤ → ℝ, ShortPoly R (projCost R C) W ∧ (∀ (n : ℕ), R ≤ n → Periodic W (wheel n.factorial:ℤ)) ∧ Residual X Y C (F-W) := by
  obtain ⟨s,w,hs,hw,hf⟩ := h
  let t := s.filter (· ≤ Y)
  have ht : t ⊆ Icc 1 R := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (hs ha)).1).1,hb.trans hr⟩
  have hp (q : ℕ) (hq : q ∈ t) : |w q| ≤ 1+C*3^R := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (ht hq)
    have hφ : 1 ≤ (q.totient:ℝ) := by exact_mod_cast (Nat.totient_pos.mpr h1)
    refine (hw q (mem_filter.mp hq).1).trans ?_
    refine (div_le_self (by positivity) hφ).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (nfactor h1 h2)) hc.le).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨_,ram_poly ht w (by positivity : 0 ≤ 1+C*3^R) hp,
    ?_,s.filter (fun p => ¬p ≤ Y),w,?_,fun q hq => hw q (mem_filter.mp hq).1,?_⟩
  · intro n hn z
    refine sum_congr rfl fun q hq => ?_
    have h₁ := (mem_filter.mp (hs (mem_filter.mp hq).1)).2
    exact congrArg (w q * ·) (periodic_ram h₁ ((mem_Icc.mp (ht hq)).2.trans hn) z)
  · intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    obtain ⟨ha',hc'⟩ := mem_filter.mp (hs ha)
    exact mem_filter.mpr ⟨ha',hc',lt_of_not_ge hb⟩
  · intro n
    rw [Pi.sub_apply,hf,← sum_filter_add_sum_filter_not _ (fun q => q ≤ Y)]
    exact add_sub_cancel_left _ _


end
end Linnik2.Fen

end

/- FenProbe -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {c : ℤ}
open GBLin.RowWeight

theorem wash_project (M : ℕ) (hd : 0 < d) (hc : c ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, Square M X F →
        ∃ W : ℤ → ℝ, (∀ (n : ℕ), R ≤ n → Periodic W (wheel n.factorial:ℤ)) ∧ ms X (wash (jump d c X) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := twin_spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(GBLin.RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := diffuse hd hc hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := twin_diagonal R D
  obtain ⟨E,hE,h⟩ := prepared M w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1,repeated hd hc (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.twin
  obtain ⟨W,hw',hw₀,hg⟩ := project_low (hc' H hp) hC (Nat.le_succ Y)
  refine ⟨W,hw₀,?_⟩
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (mean_estimate H.pos ht ht' hw hE (jump d c X) h₄ e e' r (h₂ hp hw') hg).trans ?_
  have hl : leakage X Y (jump d c X) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * Skew.Band.Mean.atom (jump d c X) ≤ ε/3 := h₆
  have hh : GBLin.RowWeight.mass w * (C^2 * leakage X Y (jump d c X)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]

theorem sq_test (M : ℕ) (hd : 0 < d)
    (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {n : ℕ} {F : ℤ → ℝ}
      {g : ZMod X → ℝ} {R : ℝ}, Square M X F → wheel n.factorial ∣ X → K ≤ n → Centered (wheel n.factorial) g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * jumpMean (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := wash_project M hd hc (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := twin_coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ n F g R hF ht hT h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F hF.twin).eval (by positivity)
  have hj (i : Walker d X) : (jump d c X i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (control (capX_nonneg X hp.le) hf hj hw' hh.le h₁ ht (hw n hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR


end
end Linnik2.Fen

end

/- FenTilt -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

open GBLin.RowWeight GBLin.RowTail
variable {ι : Type} [Fintype ι] {L E : ℝ} {w : 𝓢(ℝ,ℂ)}
variable {F W : ℤ → ℝ}

def tilt (b : ι → ℝ) (a : ι → ℤ) (F : ℤ → ℝ) (n : ℤ) := 𝔼 i, b i * F (n+a i)
def Weigh (b : ι → ℝ) := ∀ i, 0 ≤ b i ∧ b i ≤ 1

private theorem tilt_pair {w : 𝓢(ℝ,ℂ)} {L : ℝ} {X : ℕ}
    (hw : Window w L) (hx : 1 ≤ X) (a : ι → ℤ) (f : ℤ → ℝ) (b : ι → ℝ) :
    (∑ n ∈ Icc (1:ℤ) X, (𝔼 i, b i * f (n + a i))^2) ≤
      𝔼 i, 𝔼 j, b i*b j*RowWeight.pair w X f f (a i) (a j) := by
  calc
    _ = ∑ n ∈ Icc (1:ℤ) X, (w ((n:ℝ)/X)).re * (𝔼 i, b i * f (n + a i))^2 := by
      refine sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      have h1 : |(n:ℝ)/X| ≤ 1 := by
        have hp : (0:ℝ) < X := by exact_mod_cast hx
        have hn : (0:ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n from by omega)
        rw [abs_of_nonneg (div_nonneg hn hp.le), div_le_one hp]
        exact_mod_cast hu
      rw [hw.one _ h1, one_mul]
    _ ≤ ∑ n ∈ Icc (-2*(X:ℤ)) (2*X), (w ((n:ℝ)/X)).re * (𝔼 i, b i * f (n + a i))^2 := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (hw.nn _) (sq_nonneg _))
      intro n hn
      rw [mem_Icc] at hn ⊢
      omega
    _ = _ := by
      simp only [RowWeight.pair, mul_sum,expect_sum_comm,sq,expect_mul_expect]
      simp only [mul_expect]
      exact sum_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

theorem tilt_mean [Nonempty ι] {Y : ℕ} (hx : 1 ≤ X) (ht : 1 ≤ T)
    (hm : ∀ q ∈ Icc 1 X, q ∣ T) (hw : Window w L) (he : 0 < E) (a : ι → ℤ)
    (ha : ∀ i, ((a i).natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ)/2)
    (hp : Function.Periodic F (T:ℤ)) (hp' : Function.Periodic W (T:ℤ))
    (hr : Ready w X T F W (E*(X:ℝ)^(0.999999:ℝ)))
    (hb : realBulk X (trim F) + realBulk X W ≤ B * X * log X^18)
    (hg : Residual X Y C (F-W)) (hB : 0 < B) {b : ι → ℝ} (hβ : Weigh b) :
    ms X (tilt b a (trim F-W)) ≤
      RowWeight.mass w * (C^2 * leakage X Y a) + glitch E L B X + (2*B)*log X^18 * atom a := by
  have ha' : 2*((X:ℝ)^(0.0627:ℝ)/2) ≤ (X:ℝ)^(0.0627:ℝ) := by linarith
  have hL := zero_lt_one.trans_le hw.size
  have hm' := mass_nonneg hw
  let Z := 4*(2*(E*(X:ℝ)^(0.999999:ℝ)) + L*((X:ℝ)^(0.0627:ℝ)/2)/X*(2*(B*X*log X^18)))
  let D := 2*(B*X*log X^18)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hd : 0 ≤ D := by unfold D; positivity
  have h (i j : ι) :
      b i*b j*RowWeight.pair w X (trim F-W) (trim F-W) (a i) (a j) ≤
        (X:ℝ)*RowWeight.mass w*(C^2*tail X Y (a i-a j))+Z+
          D*(if a i=a j then (1:ℝ) else 0) := by
    have hp₁ := hr.pairs hw hx ht (by positivity) (by positivity) ha' hp hp' hb _ _ (ha i) (ha j)
    have ht₁ := hg.crt_le ht hm (a i) (a j)
    have hr₁ := hp₁.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left ht₁ (by positivity)) le_rfl) le_rfl)
    refine (mul_le_mul_of_nonneg_left hr₁ (mul_nonneg (hβ i).1 (hβ j).1)).trans ?_
    refine mul_le_of_le_one_left ?_ ((mul_le_of_le_one_right (hβ i).1 (hβ j).2).trans (hβ i).2)
    have hn : 0 ≤ tail X Y (a i-a j) := by unfold tail; split <;> positivity
    have hi : 0 ≤ (if a i=a j then (1:ℝ) else 0) := by split <;> norm_num
    change 0 ≤ _ + Z + D * _
    positivity
  have hh := (tilt_pair hw hx a (trim F-W) b).trans
    (expect_le_expect fun i _ => expect_le_expect fun j _ => h i j)
  simp only [expect_add_distrib, Fintype.expect_const, ←mul_expect] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/X)).trans_eq ?_
  have hX : (X:ℝ) ≠ 0 := by positivity
  change _ = _ + Z / (X:ℝ) + _
  unfold leakage Mean.atom
  dsimp only [D]
  field_simp


end
end Linnik2.Fen

end

/- FenTiltEdge -/
section
namespace Linnik2.Fen
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {ι : Type} [Fintype ι] {r : ℕ} {b : ι → ℝ} {a : ι → ℤ}
variable {F W : ℤ → ℝ} {g : ZMod X → ℝ}
variable [NeZero X]

def weighted (b : ι → ℝ) (a : ι → ℤ) (g : ZMod X → ℝ) (x : ZMod X) := 𝔼 i, b i*g (x-a i)
def rew (b : ι → ℝ) (a : ι → ℤ) (F : ℤ → ℝ) (x : ZMod X) :=
  𝔼 i, b i*F (((rep x+a i:ℤ):ZMod X).val)

theorem pull (b : ι → ℝ) (a : ι → ℤ) (F : ℤ → ℝ) (g : ZMod X → ℝ) :
    (𝔼 x : ZMod X, F x.val * weighted b a g x) =
      𝔼 x : ZMod X, rew b a F x * g (x+1) := by
  simp only [weighted,rew,mul_expect,expect_mul]
  rw [expect_comm,expect_comm (f:=fun (x : ZMod X) (i : ι) =>
    b i * F (((rep x+a i:ℤ):ZMod X).val) * g (x+1))]
  refine expect_congr rfl fun i _ => ?_
  symm
  exact Fintype.expect_equiv (Equiv.addRight (1+(a i:ZMod X))) _ _ fun x => by
    simp [rep_cast]
    ring

lemma tilt_near [Nonempty ι] (hb : Weigh b) (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (x : ZMod X) :
    |rew b a F x - tilt b a (trim F) (rep x)| ≤
      if rep x ∈ edge X r then 2*C else 0 := by
  rw [rew,tilt,←expect_sub_distrib]
  apply (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro i _
  rw [←mul_sub,abs_mul,abs_of_nonneg (hb i).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hb i).2).trans
  split
  · refine (abs_sub _ _).trans ?_
    linarith only [hf (((rep x+a i:ℤ):ZMod X).val),
      (trim_abs F (rep x+a i)).trans (hf _)]
  · next hn =>
    have hi := mem_Icc.mp (in_rep x)
    simp only [edge,mem_union,mem_Icc] at hn
    have := ha i
    have hl : 0 < rep x + a i := by omega
    have hu : rep x + a i < X := by omega
    rw [cast_interior (F:=F) hl hu,sub_self,abs_zero]

lemma tilt_period (a : ι → ℤ) (hw : Function.Periodic W (T:ℤ)) :
    Function.Periodic (tilt b a W) (T:ℤ) := by
  intro n
  apply expect_congr rfl
  intro i _
  rw [add_right_comm,hw _]

lemma tilt_sub (a : ι → ℤ) (F W : ℤ → ℝ) (x : ℤ) :
    tilt b a F x - tilt b a W x = tilt b a (F-W) x := by
  simp only [tilt,mul_sub,Pi.sub_apply,expect_sub_distrib]

lemma tilt_rim [Nonempty ι] (hb : Weigh b) (hC : 0 ≤ C) (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (h : ms X (tilt b a (trim F-W)) ≤ ε^2) (he : 0 ≤ ε) :
    (𝔼 x : ZMod X, |rew b a F x - tilt b a W (rep x)|) ≤
      ((2*(r:ℝ)+1)*(2*C))/X + ε := by
  refine le_trans ?_ (add_le_add (edge_avg r (show 0 ≤ 2*C by positivity))
    (ms_abs h he))
  rw [←expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  rw [←tilt_sub]
  exact (abs_sub_le _ (tilt b a (trim F) (rep x)) _).trans
    (add_le_add (tilt_near hb hf ha x) le_rfl)

theorem tilt_control [Nonempty ι] (hb : Weigh b) (hC : 0 ≤ C) (hf : ∀ z, |F z| ≤ C)
    (ha : ∀ i, (a i).natAbs ≤ r) (h : ms X (tilt b a (trim F-W)) ≤ ε^2) (he : 0 ≤ ε)
    (hc : Centered T g) (ht : T ∣ X) (hw : Function.Periodic W (T:ℤ))
    (hR : 0 ≤ Y) (hg : ∀ x, |g x| ≤ Y) :
    |𝔼 x : ZMod X, F x.val * weighted b a g x| ≤
      (((2*(r:ℝ)+1)*(2*C))/X + ε) * Y := by
  rw [pull,←sub_zero (𝔼 x : ZMod X, rew b a F x * g (x+1)),←hc.orth ht (tilt_period (b:=b) a hw),
    ←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (tilt_rim hb hC hf ha h he) hR))
  rw [expect_mul]
  exact expect_le_expect fun x _ => by
    rw [←sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hg _) (abs_nonneg _)


end
end Linnik2.Fen

end

/- FenTiltTest -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

variable {c : ℤ}
open GBLin.RowWeight

theorem tilt_project (M : ℕ) (hd : 0 < d) (hc : c ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, ∃ D : ℝ, 2 ≤ R ∧ 1 ≤ D ∧
      ∀ᶠ X : ℕ in atTop, ∀ {F : ℤ → ℝ}, Square M X F →
        ∃ W : ℤ → ℝ, (∀ (n : ℕ), R ≤ n → Periodic W (wheel n.factorial:ℤ)) ∧
          ∀ b : Walker d X → ℝ, Weigh b → ms X (tilt b (jump d c X) (trim F-W)) ≤ ε := by
  obtain ⟨w,L,hw⟩ := window_exists
  obtain ⟨C,hC,hc'⟩ := twin_spectrum
  have hm := mass_nonneg hw
  let δ := (ε/3)/(GBLin.RowWeight.mass w*C^2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,hY,hy⟩ := diffuse hd hc hδ
  let R := Y+1
  have hr : 2 ≤ R := Nat.succ_le_succ hY
  let D := projCost R C
  have hD : 1 ≤ D := cost_one (by omega) hC
  obtain ⟨B,hB,hb⟩ := twin_diagonal R D
  obtain ⟨E,hE,h⟩ := prepared M w hw.support (fun x => by rw [abs_of_nonneg (hw.nn _)]; exact hw.le _)
    R D hr hD
  have h₀ : 0 < ε/3 := by positivity
  refine ⟨R,D,hr,hD,?_⟩
  filter_upwards [large,hy,hb,h,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1,repeated hd hc (show 0 < 2*B by positivity) h₀,
    (fades E L B).eventually_le_const h₀] with X H h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro F hf
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨T,ht,ht'⟩ := period_exists X
  have hp := hf.twin
  obtain ⟨W,hw',hw₀,hg⟩ := project_low (hc' H hp) hC (Nat.le_succ Y)
  refine ⟨W,hw₀,?_⟩
  intro b hβ
  obtain ⟨e,e',r⟩ := h₃ hf hw' ht ht'
  refine (tilt_mean H.pos ht ht' hw hE (jump d c X) h₄ e e' r (h₂ hp hw') hg hB hβ).trans ?_
  have hl : leakage X Y (jump d c X) ≤ δ := h₁ X
  have ha : 2*B*log X^18 * Skew.Band.Mean.atom (jump d c X) ≤ ε/3 := h₆
  have hh : GBLin.RowWeight.mass w * (C^2 * leakage X Y (jump d c X)) ≤ ε/3 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    unfold δ
    exact mul_div_cancel₀ _ (by positivity)
  linarith only [ha,hh,h₇]

theorem weighted_test (M : ℕ) (hd : 0 < d)
    (hc : c ≠ 0) (he : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X] {n : ℕ} {F : ℤ → ℝ}
      {b : Walker d X → ℝ} {g : ZMod X → ℝ} {R : ℝ}, Square M X F → wheel n.factorial ∣ X → K ≤ n → Weigh b → Centered (wheel n.factorial) g →
      0 ≤ R → (∀ x, |g x| ≤ R) →
      |𝔼 x : ZMod X, F x.val * weighted b (jump d c X) g x| ≤ ε*R := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨K,D,_,_,h⟩ := tilt_project M hd hc (pow_pos hh 2)
  obtain ⟨C,hC,hc'⟩ := twin_coefficients
  have hp := zero_lt_one.trans_le hC
  refine ⟨K,?_⟩
  filter_upwards [large,h,hc',rim_small hp hh,span_size hd c 20,
    (span_grows hd).eventually_ge_atTop 1] with X H ha h' he' hs hg
  intro _ n F b g R hF ht hT hβ h₁ hR h₂
  let : NeZero (span d X) := ⟨by omega⟩
  obtain ⟨W,hw,hw'⟩ := ha hF
  have hf : ∀ z, |F z| ≤ capX C X := (h' F hF.twin).eval (by positivity)
  have hj (i : Walker d X) : (jump d c X i).natAbs ≤ radius X := Nat.le_floor (hs i)
  refine (tilt_control hβ (capX_nonneg X hp.le) hf hj (hw' b hβ) hh.le h₁ ht (hw n hT) hR h₂).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he']) hR


end
end Linnik2.Fen

end

/- FenBare -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

def raw (B y K j : ℕ) := joined (numbers (band B y) (Hybrid.rest _ y K j)) (rightSet B y j)

lemma raw_free (B y K j : ℕ) : Clear (raw B y K j) :=
  (kept_off (band B y) y K j).free (numbers_clear _ _) (numbers_clear _ _)

lemma raw_prod (B y K j : ℕ) :
    box (raw B y K j) = box (numbers (band B y) (Hybrid.rest _ y K j)) * box (rightSet B y j) :=
  (kept_off (band B y) y K j).eq (numbers_clear _ _)

lemma raw_price (B y K j : ℕ) :
    sizeOfSet (raw B y K j) = Hybrid.price (band B y) (Hybrid.rest _ y K j) *
      Hybrid.price (band B y) (kept _ y j) := by
  rw [sizeOfSet,←(raw_free _ _ _ _).eval,raw_prod,Pi.mul_apply,numbers_price,rightSet,numbers_price]

lemma raw_min (B y K j : ℕ) : 1 ≤ sizeOfSet (raw B y K j) := by
  rw [raw_price]
  exact one_le_mul_of_one_le_of_one_le (mass_lower (band ..).law (Hybrid.tail_zero ..))
    (mass_lower (band ..).law (kept_empty ..))

lemma full_raw (hb : 0 < B) (y K j : ℕ) :
    box (full B y K j) = box (hub (wheel B)) * box (raw B y K j) := by
  rw [box_full hb,box_base hb,raw_prod,mul_assoc]

lemma raw_size (hb : 0 < B) (y K j : ℕ) :
    sizeOfSet (full B y K j) = residueMass B * sizeOfSet (raw B y K j) := by
  rw [size_full hb,raw_price,mul_comm (Hybrid.price _ (Hybrid.rest ..))]

lemma raw_subset (hf : Fits B N y) (hc : (K:ℝ)*carry j ≤ 0.00001) :
    raw B y K j ⊆ Icc 1 (limit N) := by
  intro q hq
  have hv := (raw_free _ _ _ _) _ hq
  refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero hv.ne_zero,?_⟩
  obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp hq
  obtain ⟨ha,hb⟩ := mem_product.mp he
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hb
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [AP.join,Nat.cast_mul]
  refine (mul_le_mul ?_ (kept_small hf.low hC) (by positivity) (by positivity)).trans hf.total.le
  exact (Hybrid.cost_of_tail (lt_trans zero_lt_one hf.low) (fun _ => top _) hA).trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hf.low.le) hc)

lemma num_dvd {Z : Sieve.Shell.Band} {U : Finset (Finset Z.Idx)} (h : q ∈ numbers Z U) :
    q ∣ modOf Z univ := by
  obtain ⟨A,_,rfl⟩ := mem_image.mp h
  exact prod_dvd_prod_of_subset _ _ _ (subset_univ A)

lemma raw_dvd (h : q ∈ raw B y K j) : q ∣ modOf (band B y) univ := by
  obtain ⟨⟨a,b⟩,he,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp he
  exact (kept_off _ _ _ _ _ ha _ hb).mul_dvd_of_dvd_of_dvd (num_dvd ha) (num_dvd hb)


end
end Linnik2.Fen

end

/- FenTranslate -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

lemma inverse_exists {a m : ℕ} (hc : a.Coprime m) (hm : 0 < m) (r : ℕ) :
    ∃ e : ℕ, a*e ≡ r [MOD m] := by
  have hp := Nat.totient_pos.mpr hm
  have h := (Nat.ModEq.pow_totient hc).mul_right r
  rw [one_mul] at h
  refine ⟨a^(m.totient-1)*r,?_⟩
  rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel hp]
  exact h

lemma raw_translate (B y K j r : ℕ) : ∃ e : ℕ, ∀ n : ℕ,
    box (raw B y K j) (r+wheel B*n:ℕ) = box (raw B y K j) ((e:ℤ)+n) := by
  let Z := band B y
  have hw : Nat.Coprime (wheel B) (modOf Z univ) :=
    Nat.coprime_prod_right_iff.mpr fun p _ =>
      ((Z.prime p).coprime_iff_not_dvd.mpr (factor_clear p)).symm
  obtain ⟨e,he⟩ := inverse_exists hw (modOf_pos ..) r
  refine ⟨e,fun n => ?_⟩
  have h : r+wheel B*n ≡ wheel B*(e+n) [MOD modOf Z univ] := by
    rw [mul_add]
    exact he.symm.add_right _
  apply sum_congr rfl
  intro q hq
  have hfree := raw_free _ _ _ _ q hq
  rw [wave_factors hfree,wave_factors hfree,←Nat.cast_add]
  simp only [Int.natAbs_natCast]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  have hd := (Nat.dvd_of_mem_primeFactors hp).trans (raw_dvd hq)
  have hc := hw.symm.of_dvd_left hd
  have eq : p ∣ r+wheel B*n ↔ p ∣ e+n :=
    (h.dvd_iff hd).trans ⟨hc.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  simp only [GBLin.ShiftDisp.aloc,eq]

lemma translated_mean (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ P ⊆ Icc 1 (limit N), ∀ w : ℕ,
      |(𝔼 x : ZMod N, box P ((w:ℤ)+x.val)^2) - sizeOfSet P| ≤ ε := by
  filter_upwards [tiny 1 he] with N h
  intro _ P hP w
  have e := (pulse_calc hP zero_le_one (f:=fun _ => 1) (fun _ _ => abs_one.le) N w).trans h
  have hx : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hg : sizeOfSet P = gram P (fun _ => 1) := by simp [sizeOfSet,gram,worth]
  rw [avg_eq (fun x => box P (w+x)^2),hg,div_sub' hx.ne',abs_div,abs_of_pos hx,div_le_iff₀ hx]
  exact e


end
end Linnik2.Fen

end

/- FenWeight -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

def weight (X : ℕ) (P : Finset ℕ) (x : ZMod X) :=
  box P (x.val:ℤ)^2 / sizeOfSet P

def rich (B N y K j : ℕ) := weight (wheel B*N) (full B y K j)
def broad (p₀ : Setting) (j : ℕ) : Stream :=
  fun n N => rich n.factorial N (depthY N) p₀.width j

lemma rich_nn (hb : 0 < B) (N y K j : ℕ) (x : ZMod (wheel B*N)) :
    0 ≤ rich B N y K j x :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (size_min hb y K j))

lemma prime_weight [NeZero X] (hs : P ⊆ Ico 1 (limit X)) (hp : 1 ≤ sizeOfSet P)
    (hc : log X ≤ 3.501 * sizeOfSet P) (x : ZMod X) :
    Cubes.Full.Half.P X x ≤ 3.501 * weight X P x := by
  rw [Half.P,Full.prime,weight]
  split
  next h =>
    have he : box P (x.val:ℤ) = sizeOfSet P :=
      pulse_prime h.1 (hs.trans (Ico_subset_Ico_right h.2.le)) _
    rw [he,sq,mul_self_div_self]
    exact (Real.log_le_log (Nat.cast_pos.mpr h.1.pos) (Nat.cast_le.mpr x.val_lt.le)).trans hc
  exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (zero_le_one.trans hp))

lemma prime_dom (p₀ : Setting) (hc : (p₀.width:ℝ)*carry j ≤ 0.00001) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      Half.P (wheel n.factorial*N) x ≤ 3.501 * broad p₀ j n N x := by
  have hb := Nat.factorial_pos n
  filter_upwards [fitted hb,value p₀ j hb] with N hf hv
  intro _ x
  exact prime_weight (support p₀ j hb hc hf) (size_min hb _ _ _) hv.2.2.2.2.2 x

lemma rich_class (hb : 0 < B) [NeZero N] {r : ℕ} (hr : r < wheel B) (y K j : ℕ)
    (x : ZMod N) :
    rich B N y K j (embed (wheel B) r x) =
      Full.scale B r * (box (raw B y K j) (r+wheel B*x.val:ℕ)^2 / sizeOfSet (raw B y K j)) := by
  rw [rich,weight,embed_id hr,full_raw hb,Pi.mul_apply,raw_size hb]
  have he : box (hub (wheel B)) (r+wheel B*x.val:ℕ) = Full.scale B r := by
    rw [Half.box,hub_value hb]
    simp [Full.scale]
  rw [he,Full.scale]
  split
  · have hh := zero_lt_one.trans_le (residue_ge B)
    rw [mul_pow,div_mul_eq_div_div,sq (residueMass B),mul_assoc,mul_div_cancel_left₀ _ hh.ne',
      mul_div_assoc]
  · simp


end
end Linnik2.Fen

end

/- FenClass -/
section
namespace Linnik2.Fen
open Finset Real Filter Function Wheel Sieve Sieve.Shell Sieve.Shell.Bins Cubes Cubes.AP Cubes.Full Cubes.Full.Half
open Skew Skew.UnitHeight Skew.Band.Mean GridCS
open scoped Topology BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z y p K W N B : ℕ} {u : ℝ → ℝ} {C D Y ε : ℝ} {P Q : Finset ℕ}

open Model

lemma scalar_bound {a b c H : ℝ} (ha : 0 ≤ a) (hh : 1 ≤ H) (he : 0 < ε)
    (hb : |b-H| ≤ ε) (hv : |c| ≤ C) :
    |(a*(b/H)-a)*c| ≤ a*(ε*C) := by
  have hp := zero_lt_one.trans_le hh
  rw [←mul_sub_one,abs_mul,abs_mul,abs_of_nonneg ha,←mul_assoc]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ ha) hv (abs_nonneg _) (mul_nonneg ha he.le)
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) hh).trans hb

lemma scalar_expect {ι : Type} [Fintype ι] [Nonempty ι] {a c H : ℝ} {b : ι → ℝ}
    (ha : 0 ≤ a) (hh : 1 ≤ H) (he : 0 < ε)
    (hb : |(𝔼 i, b i)-H| ≤ ε) (hv : |c| ≤ C) :
    |𝔼 i, (a*(b i/H)-a)*c| ≤ a*(ε*C) := by
  rw [←expect_mul,expect_sub_distrib,←mul_expect,←expect_div,expect_const univ_nonempty]
  exact scalar_bound ha hh he hb hv

lemma class_mean [NeZero (wheel B)] (hb : 0 < B) (hc : (K:ℝ)*carry j ≤ 0.00001) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ {C : ℝ} {f : ZMod (wheel B*N) → ℝ},
      Invariant (wheel B) f → 0 ≤ C → (∀ x, |f x| ≤ C) →
      |Model.pair (rich B N (depthY N) K j-omegaW B) f| ≤ ε*C := by
  filter_upwards [fitted hb,translated_mean he] with N hf ht
  intro _ C f hi _ hF
  let y := depthY N
  rw [Model.pair,classes_avg]
  apply (abs_expect_le _ _).trans
  calc
    _ ≤ 𝔼 r : Fin (wheel B), Full.scale B r.val * (ε*C) := by
      refine expect_le_expect fun r _ => ?_
      obtain ⟨e,he'⟩ := raw_translate B y K j r.val
      have hu (x : ZMod N) : f (embed (wheel B) r.val x) = f r.val := by
        rw [embed,Nat.cast_add,Nat.cast_mul,hi]
      have h0 := raw_min B y K j
      have h₁ := ht _ (raw_subset hf hc) e
      have e₁ := scalar_expect (b:=fun x : ZMod N => box (raw B y K j) ((e:ℤ)+x.val)^2)
        (scale_nn B r.val) h0 he h₁ (hF r.val)
      refine le_of_eq_of_le (congrArg abs (expect_congr rfl fun x _ => ?_)) e₁
      rw [hu,Pi.sub_apply,rich_class hb r.isLt,omegaW,lift_embed _ r.isLt]
      rw [he' x.val]
    _ = _ := by rw [←expect_mul,mean_scale hb,one_mul]

lemma mass_bound (p₀ : Setting) (hc : (p₀.width:ℝ)*carry j ≤ 0.00001) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Model.mass (broad p₀ j n N-omegaW n.factorial) ≤ 3 := by
  have hb := Nat.factorial_pos n
  let : NeZero (wheel n.factorial) := ⟨(wheel_pos hb).ne'⟩
  filter_upwards [class_mean hb hc zero_lt_one] with N hm
  intro _
  have hh := hm (f:=fun _ => 1) (fun _ _ => rfl) zero_le_one (fun _ => abs_one.le)
  simp only [Model.pair,Pi.sub_apply,mul_one,expect_sub_distrib,wheel_mean hb] at hh
  have h₁ : (𝔼 x, (broad p₀ j n N x + omegaW n.factorial x)) ≤ 3 := by
    rw [expect_add_distrib,wheel_mean hb,broad]
    linarith only [(abs_le.mp hh).2]
  refine le_trans (expect_le_expect fun x _ => ?_) h₁
  have h₂ : 0 ≤ omegaW n.factorial x := scale_nn _ _
  have h₃ : 0 ≤ broad p₀ j n N x := rich_nn hb _ _ _ _ _
  exact (abs_sub (broad p₀ j n N x) (omegaW n.factorial x)).trans_eq (by rw [abs_of_nonneg h₃,abs_of_nonneg h₂])


end
end Linnik2.Fen

end
