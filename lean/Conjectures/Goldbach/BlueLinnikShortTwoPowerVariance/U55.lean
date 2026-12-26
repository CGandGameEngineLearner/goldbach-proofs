import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U54
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger055 for the common LinnikFiveUnconditional environment.

/- BasilJensen -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W : ZMod N → ℝ}

lemma pair_avg (z : ZMod N → ℝ) (w : I → ZMod N → ℝ) :
    pair z (fun x => 𝔼 i, w i x) = 𝔼 i, pair z (w i) := by
  simp only [pair,mul_expect]
  rw [expect_comm]

lemma jensen_var (D : ℕ) (hY : ∀ x, 0 ≤ Y x) (G : ZMod N → ℝ) :
    pair Y (act (variance D N) G * act (variance D N) G) ≤
      𝔼 j, pair (shift (-(drum N D j)) Y)
        (shift (-(drum N D j)) G * shift (-(drum N D j)) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  rw [act_var]
  refine le_trans (b:=pair Y (fun x => 𝔼 j, shift (a j) (g j*g j) x)) ?_ ?_
  · apply expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hY x)
    rw [Pi.mul_apply,←sq]
    apply (sq_avg (fun j => shift (a j) (g j) x)).trans
    apply expect_le_expect
    intro j _
    simpa only [shift_at,Pi.mul_apply,sq] using sq_avg (fun i => g j (x+a j i))
  rw [pair_avg Y (fun j => shift (a j) (g j*g j))]
  apply le_of_eq
  refine expect_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm]


omit [NeZero N] in
lemma inv_back (hv : Invariant (wheel D) W) (h₀ : ℕ)
    (x : ZMod N) (j : Fin (span D N)) :
    W (x+(-ray N D h₀) j) = W (x-↑(h₀*2:ℕ)) := by
  have he : ray N D h₀ j = (wheel D:ZMod N)*↑(atom D (h₀*2) j.val) + ↑(h₀*2:ℕ) := by
    simp only [ray,←Nat.cast_mul,←Nat.cast_add,atom_eq D (dvd_mul_left 2 h₀),pow_succ]
    ring
  rw [Pi.neg_apply,he,show x+ -((wheel D:ZMod N)*↑(atom D (h₀*2) j.val) + ↑(h₀*2:ℕ)) =
      x-↑(h₀*2:ℕ)+(wheel D:ZMod N)*(-↑(atom D (h₀*2) j.val)) by ring]
  exact hv _ _

omit [NeZero N] in
lemma inv_product [NeZero (span D N)] (hv : Invariant (wheel D) W) (h₀ : ℕ)
    (G : ZMod N → ℝ) : shift (-ray N D h₀) (W*G) =
    shift (-ray N D h₀) W * shift (-ray N D h₀) G := by
  funext x
  simp only [Pi.mul_apply,shift_at,inv_back hv,expect_const univ_nonempty,mul_expect]

lemma collapse_var [NeZero (span D N)] (hv : Invariant (wheel D) W) (G : ZMod N → ℝ) :
    (𝔼 j, pair (shift (-(drum N D j)) W)
      (shift (-(drum N D j)) G * shift (-(drum N D j)) G)) =
      pair W (G*act (variance D N) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  have he : pair W (G*act (variance D N) G) = pair (W*G) (act (variance D N) G) := by
    simp only [pair,Pi.mul_apply,mul_assoc]
  rw [he,act_var,pair_avg (W*G) (fun j => shift (a j) (g j))]
  refine expect_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm (g j)]
  simp only [g,a,drum,inv_product hv,pair,Pi.mul_apply,mul_assoc]

end
end Linnik2.Finch.Basil

end

/- BasilRate -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {R : ℝ}

def total (i : ℕ) (x : ℝ) := 3*(Rye.charge i*x)

lemma charge_min (i : ℕ) : 1 ≤ Rye.charge i :=
  one_le_pow₀ (by norm_num)

lemma total_le (i : ℕ) (hx : 0 ≤ x) : x ≤ total i x := by
  have h := le_mul_of_one_le_left hx (charge_min i)
  unfold total
  linarith

structure Budget (i : ℕ) (R a b δ ε : ℝ) : Prop where
  big : 1 ≤ R
  first : 0 < a
  second : 0 < b
  rad : 0 < δ
  high : R*(R*a)+chargeError R (Rye.charge i) δ ≤ ε
  low : total i R*(total i R*b)+chargeError (total i R) 1 (total i δ) ≤ ε
  one : total i R*b+3*total i δ ≤ ε

theorem budget (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, ∃ b δ : ℝ, Budget i R a b δ ε := by
  have half : 0 < ε/2 := by positivity
  obtain ⟨a,ha,_,ha'⟩ := tiny_continuous (f:=fun a => R*(R*a))
    (by fun_prop) (by simp) half
  refine ⟨a,ha,fun i => ?_⟩
  let U := total i R
  let g := fun x => max (chargeError R (Rye.charge i) x)
    (max (U*(U*x)+chargeError U 1 (total i x)) (U*x+3*total i x))
  have hg : Continuous g := by unfold g U chargeError total; fun_prop
  obtain ⟨b,hb,_,hb'⟩ := tiny_continuous hg (by simp [g,chargeError,total]) half
  simp only [g,max_le_iff] at hb'
  obtain ⟨hi,hj,hk⟩ := hb'
  exact ⟨b,b,hR,ha,hb,hb,by linarith only [ha',hi],hj.trans (half_le_self he.le),
    hk.trans (half_le_self he.le)⟩

omit [NeZero N] in
lemma unit_near [NeZero (span d₀ N)] (hb₀ : 0 < b₀) (hR : 1 ≤ R) (hδ : 0 ≤ δ) :
    Near d₀ k b₀ R δ (1 : ZMod N → ℝ) := by
  have h := row_unit (d:=d₀) (a:=fun _ : Fin k => 1) (fun _ => Nat.one_pos)
    (fun _ => hb₀) (f:=(1 : ZMod N → ℝ)) (Model.cube.mpr fun _ => by simp)
  change shift (multiSteps N d₀ _) 1 ∈ _ at h
  rw [shift_one] at h
  exact ⟨_,(Blend.one h).weaken hR,Model.cube.mpr (fun _ => by simpa using hδ)⟩

end
end Linnik2.Finch.Basil

end

/- BasilQuadratic -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

lemma young (hh : 0 ≤ x) (hl : x ≤ 3.2043*y) (c : ℝ) :
    2*x*c ≤ 1.2043*x + y + 2*y*c + y*(c*c) := by
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (1+c)),
    mul_nonneg hh (sq_nonneg (2.2043-c))]

lemma charge_upper (hn : ∀ x, 0 ≤ P x) (hu : ∀ x, P x ≤ 3.2043*Y x)
    (F : ZMod N → ℝ) :
    2*pair (P-Ω) F ≤ 1.2043*pair P 1 + pair Y 1 + 2*pair (Y-Ω) F + pair Y (F*F) := by
  simp only [pair,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,mul_one,mul_expect,←expect_add_distrib]
  apply expect_le_expect
  intro x _
  linarith only [young (hn x) (hu x) (F x)]

lemma pair_expand (z H B₁ : ZMod N → ℝ) :
    pair z ((H+B₁)*(H+B₁)) = pair z (H*H) + 2*pair z (H*B₁) + pair z (B₁*B₁) := by
  simp only [pair,Pi.mul_apply,Pi.add_apply,mul_expect,←expect_add_distrib]
  refine expect_congr rfl fun _ _ => ?_
  ring

def defect (W H G B₁ : ZMod N → ℝ) :=
  pair W (H*H) + 2*pair W (H*B₁) + pair W (G*B₁)

lemma combine_price {B₁ : ZMod N → ℝ}
    (hn : ∀ x, 0 ≤ P x) (hu : ∀ x, P x ≤ 3.2043*Y x)
    (ho : pair (Y-Ω) 1 ≤ ε) (hf : pair (Y-Ω) (H+B₁) ≤ ε)
    (hh : pair (Y-Ω) (H*H) ≤ ε) (hc : pair (Y-Ω) (H*B₁) ≤ 2*ε)
    (hg : pair Y (B₁*B₁) ≤ pair W (G*B₁)+2*ε)
    (hh' : pair (Ω-W) (H*H) ≤ ε) (hc' : pair (Ω-W) (H*B₁) ≤ ε) :
    2*pair (P-Ω) (H+B₁) ≤ 1.2043*pair P 1 + pair Ω 1 + defect W H G B₁ + 13*ε := by
  have h := charge_upper (Ω:=Ω) hn hu (H+B₁)
  rw [pair_expand] at h
  rw [pair_sub] at ho hh hc hh' hc'
  unfold defect
  linarith only [h,ho,hf,hh,hc,hg,hh',hc']

end
end Linnik2.Finch.Basil

end

/- BasilExchangeRate -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]

omit [NeZero D] [NeZero (span D N)] in
lemma Budget.control (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q')
    (hz : Read d₀ k b₀ D i z s u a b) :
    |pair z (act (p i) f * act (q' i) f)| ≤ ε :=
  (hf.price hf (zero_lt_one.trans_le ht.big) ht.rad
    (hp.shape _ le_rfl).symm (hq.shape _ le_rfl).symm
    (hp.shape _ le_rfl).price (hq.shape _ le_rfl).price
    hz.cost (hz.high p q' hp hq) ht.first.le).trans ht.high

lemma Budget.cross (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q') (hu : u ≤ s)
    (hz : Read d₀ k b₀ D i z s u a b) :
    |pair z (act (p i) f * act (variance D N) (act (q' i) f - act (p i) f))| ≤ 2*ε := by
  have h := ht.control hf hp (var_path hq) hz
  have h' := ht.control hf hp (var_path (path_le hp hu)) hz
  rw [act_mul (sym_var _ _) (hq.shape _ le_rfl).symm] at h
  rw [act_mul (sym_var _ _) (hp.shape _ le_rfl).symm] at h'
  have hd : act (variance D N) (act (q' i) f - act (p i) f) =
      act (variance D N) (act (q' i) f) - act (variance D N) (act (p i) f) :=
    map_sub (linear (sym_var _ _)) _ _
  rw [hd,mul_sub,pair_symm,pair_sub,pair_symm _ z,pair_symm _ z,two_mul]
  exact (abs_sub _ _).trans (add_le_add h h')

omit [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)] in
lemma Budget.single (ht : Budget i R a b δ ε)
    (hf : Near d₀ k b₀ (total i R) (total i δ) f) (hz : Read d₀ k b₀ D i z s u a b) :
    |pair z f| ≤ ε :=
  (hf.simple hz.cost hz.single ht.second.le).trans ht.one

lemma Budget.base (ht : Budget i R a b δ ε)
    (hf : Near d₀ k b₀ (total i R) (total i δ) f)
    (hg : Near d₀ k b₀ (total i R) (total i δ) g)
    (hz : Model.mass z ≤ 3) (hh : Plain N d₀ k b₀ z b) :
    |pair z (f*g)| ≤ ε :=
  (hf.plain hg hz hh ht.second.le).trans ht.low

lemma Budget.twin (ht : Budget i R a b δ ε)
    (hg : Near d₀ k b₀ (total i R) (total i δ) G)
    (hr : Review d₀ k b₀ D i P Y Ω W s u a b) :
    pair Y (act (variance D N) G * act (variance D N) G) ≤
      pair W (G*act (variance D N) G) + 2*ε := by
  have hY (x) : 0 ≤ Y x := by linarith only [hr.nn x,hr.upper x]
  refine (jensen_var D hY G).trans ?_
  rw [←collapse_var hr.period]
  conv_rhs => rhs; rw [←expect_const (univ_nonempty (α:=Fin D)) (2*ε)]
  rw [←expect_add_distrib]
  refine expect_le_expect fun j _ => ?_
  have h := hg.shift (-drum N D j)
  have h₁ := le_of_abs_le (ht.base h h ((shift_mass _ _).trans hr.read.cost) (hr.read.outer j))
  have h₂ := le_of_abs_le (ht.base h h ((shift_mass _ _).trans hr.live)
    (hr.wheel.shifted (drum N D j)))
  rw [map_sub,pair_sub] at h₁ h₂
  linarith only [h₁,h₂]

end
end Linnik2.Finch.Basil

end

/- BasilReceipt -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

structure Report (P Ω W H G B₁ f : ZMod N → ℝ) (ε : ℝ) : Prop where
  price : 2*pair (P-Ω) (H+B₁) ≤ 1.2043*pair P 1 + pair Ω 1 + defect W H G B₁ + 13*ε
  mass : |pair (Ω-W) 1| ≤ ε
  signal : |pair (Ω-W) (f*(H+B₁))| ≤ ε
  size : |pair (Ω-W) ((H+B₁)*(H+B₁))| ≤ ε

variable [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]

theorem Budget.report (ht : Budget i R a b δ ε) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q') (hu : u ≤ s)
    (hr : Review d₀ k b₀ D i P Y Ω W s u a b) :
    Report P Ω W (act (p i) f) (act (q' i) f - act (p i) f)
      (act (variance D N) (act (q' i) f - act (p i) f)) f ε := by
  have hP := hp.shape i le_rfl
  have hQ := hq.shape i le_rfl
  have h := hf.act hP.symm hP.price (charge_pos i) ht.rad
  have j := hf.act hQ.symm hQ.price (charge_pos i) ht.rad
  have g := j.plus h.negative
  have c := g.act (sym_var _ _) (fare_var D N) zero_lt_one
    (add_pos (mul_pos (charge_pos _) ht.rad) (mul_pos (charge_pos _) ht.rad))
  rw [one_mul,one_mul] at c
  have hx (x : ℝ) (h : 0 ≤ x) : Rye.charge i*x ≤ total i x ∧
      Rye.charge i*x+Rye.charge i*x ≤ total i x ∧
      Rye.charge i*x+(Rye.charge i*x+Rye.charge i*x) ≤ total i x := by
    have hh := mul_nonneg (charge_pos i).le h
    unfold total
    constructor
    · linarith only [hh]
    exact ⟨by linarith only [hh],by linarith only [hh]⟩
  have hr' := zero_le_one.trans ht.big
  obtain ⟨l,m,n⟩ := hx _ hr'
  obtain ⟨l',m',n'⟩ := hx _ ht.rad.le
  have one := unit_near (N:=N) (k:=k) (d₀:=d₀) hb₀
    (ht.big.trans (total_le i hr')) (ht.rad.le.trans (total_le i ht.rad.le))
  have endp := (h.plus c).weaken n n'
  have hh := h.weaken l l'
  have hc := c.weaken m m'
  have he := ht.base one one hr.live hr.wheel
  rw [one_mul] at he
  exact ⟨combine_price hr.nn hr.upper
    (le_of_abs_le (ht.single one hr.read)) (le_of_abs_le (ht.single endp hr.read))
    (le_of_abs_le (ht.control hf hp (path_le hp hu) hr.read))
    (le_of_abs_le (ht.cross hf hp hq hu hr.read)) (ht.twin (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he,
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end
end Linnik2.Finch.Basil

end

/- BasilAction -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

structure Level (D : ℕ) (F : ZMod N → ℝ) : Prop where
  even : Sym F
  fixed : ∀ {v : ZMod N}, v ∈ Orbit.ann N (wheel D) → ∀ x, F (x-v) = F x

lemma Level.lens [NeZero D] (p : Lens r s ε) (i : ℕ) : Level D (p.form i D N) :=
  ⟨p.even i,fun hv => p.fixed hv i⟩

lemma Level.unit (D N : ℕ) [NeZero N] : Level D (1 : ZMod N → ℝ) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

lemma Level.var (D N : ℕ) [NeZero N] : Level D (variance D N) :=
  ⟨sym_var D N,fun hv x => by
    simp only [variance,Orbit.intensity,Orbit.symb_twist (dvd_refl (wheel D)) hv]⟩

lemma Level.plus (h : Level D F) (g : Level D G) : Level D (F+G) :=
  ⟨fun x => by simp only [Pi.add_apply,h.even x,g.even x],
    fun hv x => by simp only [Pi.add_apply,h.fixed hv,g.fixed hv]⟩

lemma Level.sub (h : Level D F) (g : Level D G) : Level D (F-G) :=
  ⟨fun x => by simp only [Pi.sub_apply,h.even x,g.even x],
    fun hv x => by simp only [Pi.sub_apply,h.fixed hv,g.fixed hv]⟩

lemma Level.times (h : Level D F) (g : Level D G) : Level D (F*G) :=
  ⟨fun x => by simp only [Pi.mul_apply,h.even x,g.even x],
    fun hv x => by simp only [Pi.mul_apply,h.fixed hv,g.fixed hv]⟩

lemma Level.push (h : Level D F) (hw : Invariant (wheel D) W) (f : ZMod N → ℝ) :
    act F (f*W) = act F f * W := by
  apply Flax.ext_coeff
  intro x
  rw [Flax.coeff_act h.even,Orbit.coeff_mul,Orbit.coeff_mul,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ Orbit.ann N (wheel D)
  · rw [Flax.coeff_act h.even,h.fixed hy,mul_left_comm]
  rw [Orbit.vanish W (wheel D) (mt Orbit.mem_ann.mpr hy) (fun z => by simpa using hw z 1),
    zero_mul,zero_mul,mul_zero]

lemma one_apply (f : ZMod N → ℝ) : act 1 f = f := by
  apply Flax.ext_coeff
  intro x
  rw [Flax.coeff_act (Level.unit 1 N).even,Pi.one_apply,Complex.ofReal_one,one_mul]

lemma act_plus (h : Level D F) (g : Level D G) (f : ZMod N → ℝ) :
    act (F+G) f = act F f + act G f := by
  apply Flax.ext_coeff
  intro x
  rw [Flax.coeff_act (h.plus g).even,coeff_add,Flax.coeff_act h.even,
    Flax.coeff_act g.even,Pi.add_apply,Complex.ofReal_add,add_mul]

end
end Linnik2.Finch.Basil

end

/- BasilSpectrum -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

def veil (W : ZMod N → ℝ) := fun x => √(W x)

def spectrum (W f : ZMod N → ℝ) (x : ZMod N) := ‖coeff (f*veil W) x‖^2

lemma spec_nn (W f : ZMod N → ℝ) (x : ZMod N) : 0 ≤ spectrum W f x := sq_nonneg _

lemma veil_pair (hw : ∀ x, 0 ≤ W x) (f g : ZMod N → ℝ) :
    pair W (f*g) = pair (f*veil W) (g*veil W) := by
  refine expect_congr rfl fun x _ => ?_
  simp only [veil,Pi.mul_apply]
  rw [mul_mul_mul_comm,←sq,Real.sq_sqrt (hw x),mul_comm]

lemma spectral (h : Level D F) (j : Level D G) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    pair W (act F f * act G f) = ∑ x, F x * G x * spectrum W f x := by
  have hv : Invariant (wheel D) (veil W) := fun x y => congrArg Real.sqrt (hp x y)
  rw [veil_pair hw,←h.push hv,←j.push hv]
  apply Complex.ofReal_injective
  rw [parseval,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Flax.coeff_act h.even,Flax.coeff_act j.even,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,spectrum,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  ring

lemma wsize_pair (W f : ZMod N → ℝ) : wsize W f = pair W (f*f) := by
  simp only [wsize,pair,Pi.mul_apply,sq]

lemma sum_spec (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    ∑ x, spectrum W f x = wsize W f := by
  rw [wsize_pair,veil_pair hw,pair_self,parseval_size]
  rfl

lemma Level.contract (h : Level D F) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (f : ZMod N → ℝ) :
    wsize W (act F f) ≤ wsize W f := by
  rw [wsize_pair,spectral h h hp hw,←sum_spec hw]
  refine sum_le_sum fun x _ => mul_le_of_le_one_left (spec_nn ..) ?_
  exact (mul_le_of_le_one_left (hf x).1 (hf x).2).trans (hf x).2

end
end Linnik2.Finch.Basil

end

/- BasilFuse -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

def fuse (D : ℕ) (F G : ZMod N → ℝ) := F + variance D N * (G-F)

lemma Level.fuse (hf : Level D F) (hg : Level D G) : Level D (Basil.fuse D F G) :=
  hf.plus ((Level.var D N).times (hg.sub hf))

lemma fuse_val [NeZero D] (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, G x ∈ Set.Icc (0:ℝ) 1) (x : ZMod N) :
    fuse D F G x ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 ≤ variance D N x ∧ variance D N x ≤ 1 := Orbit.intensity_unit 1 x
  simp only [fuse,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h.2) (hf x).1,mul_nonneg h.1 (hg x).1]
  linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (hf x).2),
    mul_nonneg h.1 (sub_nonneg.mpr (hg x).2)]

lemma fuse_pay [NeZero D] [NeZero (span D N)] (hf : Fare F b) (hg : Fare G b) :
    Fare (fuse D F G) (b+1*(b+b)) :=
  (Fare.rule N).add hf ((Fare.rule N).mul (fare_var D N) ((Fare.rule N).sub hg hf))

lemma fuse_eq (hf : Level D F) (hg : Level D G) (f : ZMod N → ℝ) :
    act (fuse D F G) f = act F f + act (variance D N) (act G f - act F f) := by
  rw [fuse,act_plus hf ((Level.var D N).times (hg.sub hf)),
    act_mul (sym_var _ _) (hg.sub hf).even,act_sub hg.even hf.even]

def joint (D : ℕ) (F G : ZMod N → ℝ) (x : ZMod N) :=
  (1-variance D N x)*(2*F x-F x^2) + variance D N x*(2*G x-G x^2)

def trace (W f F : ZMod N → ℝ) := ∑ x, F x*spectrum W f x

lemma trace_eq (hf : Level D F) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    trace W f F = pair W (f * act F f) := by
  simpa only [one_apply,Pi.one_apply,one_mul,trace] using
    (spectral (Level.unit D N) hf hp hw f).symm

lemma joint_eq (hf : Level D F) (hg : Level D G) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    trace W f (joint D F G) =
      2*pair W (f * act (fuse D F G) f) -
        defect W (act F f) (act G f - act F f)
          (act (variance D N) (act G f - act F f)) := by
  let hV := Level.var D N
  have hU := hV.times (hg.sub hf)
  rw [←trace_eq (hf.fuse hg) hp hw,defect,←act_sub hg.even hf.even,
    ←act_mul hV.even (hg.sub hf).even,spectral hf hf hp hw,
    spectral hf hU hp hw,spectral (hg.sub hf) hU hp hw]
  simp only [trace,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [joint,fuse,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

end
end Linnik2.Finch.Basil

end

/- BasilBound -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}

lemma Report.bound {B₁ : ZMod N → ℝ} (h : Report P Ω W H G B₁ f ε)
    (hn : ∀ x, 0 ≤ Ω x) (hp : pair P 1 ≤ R+ε) (hΩ : pair Ω 1 ≤ R)
    (hr : |pair ((P-Ω)-Ω*z) (H+B₁)| ≤ ε)
    (hc : wsize Ω (z-f) ≤ δ) (hs : wsize W (H+B₁) ≤ 6)
    (he : ε ≤ 1) (hd : √(δ*7) ≤ ε) :
    2*pair W (f*(H+B₁)) - defect W H G B₁ ≤ 2.2043*R + 21*ε := by
  have ht := h.size
  rw [pair_sub,←wsize_pair,←wsize_pair] at ht
  have h₀ : wsize Ω (H+B₁) ≤ 7 := by linarith only [he,hs,le_of_abs_le ht]
  have h₁ := (weighted_cs hn hc h₀).trans hd
  rw [mul_sub,pair_sub] at h₁
  rw [pair_sub] at hr
  have hf := h.signal
  rw [pair_sub,show pair Ω (f*(H+B₁)) = pair (Ω*f) (H+B₁) by
    simp only [pair,Pi.mul_apply,mul_assoc] ] at hf
  have hε := (abs_nonneg _).trans hr
  linarith only [h.price,hp,hΩ,(abs_le.mp hr).1,(abs_le.mp h₁).1,(abs_le.mp hf).1,hε]

theorem charge_trace [NeZero D] (p : Level D F) (q' : Level D G)
    (hp : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (hq : ∀ x, G x ∈ Set.Icc (0:ℝ) 1)
    (hW : Invariant (wheel D) W) (hw : ∀ x, 0 ≤ W x)
    (h : Report P Ω W (act F f) (act G f - act F f)
      (act (variance D N) (act G f - act F f)) f ε)
    (hn : ∀ x, 0 ≤ Ω x) (hP : pair P 1 ≤ R+ε) (hΩ : pair Ω 1 ≤ R)
    (hr : |pair ((P-Ω)-Ω*z) (act (fuse D F G) f)| ≤ ε)
    (hc : wsize Ω (z-f) ≤ δ) (hs : wsize W f ≤ 6)
    (he : ε ≤ 1) (hd : √(δ*7) ≤ ε) :
    trace W f (joint D F G) ≤ 2.2043*R + 21*ε := by
  have ht := ((p.fuse q').contract hW hw (fuse_val hp hq) f).trans hs
  rw [joint_eq p q' hW hw]
  rw [fuse_eq p q'] at hr ht ⊢
  exact h.bound hn hP hΩ hr hc ht he hd

end
end Linnik2.Finch.Basil

end

/- BasilColors -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}

omit [NeZero N] in
lemma array_nn (s : Finset (ZMod M₀)ˣ) (x : ZMod N) : 0 ≤ arrayPaint s x := by
  rcases arrayPaint_values s x with h|h <;> simp [h]

lemma sum_masks (s : Finset (ZMod M₀)ˣ) (W g : ZMod N → ℝ) :
    (∑ l ∈ s, pair (color l*W) g) = (M₀.totient:ℝ)*pair (arrayPaint s*W) g := by
  simp only [pair,←expect_sum_comm,mul_expect]
  refine expect_congr rfl fun y _ => ?_
  simp only [Pi.mul_apply,color,arrayPaint,←sum_mul,←mul_sum,mul_assoc]

lemma Level.joint (h : Level D F) (j : Level D G) :
    Level D (Basil.joint D F G) := by
  have k := Level.var D N
  exact ⟨fun x => by simp only [Basil.joint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Basil.joint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

lemma sum_trace (h : Level D F) (hw : M₀ ∣ wheel D)
    (hn : wheel D ∣ N) (hp : Invariant (wheel D) W)
    (hW : ∀ x, 0 ≤ W x) (s : Finset (ZMod M₀)ˣ) (f : ZMod N → ℝ) :
    (∑ l ∈ s, trace (color l*W) f F) =
      (M₀.totient:ℝ)*trace (arrayPaint s*W) f F := by
  have hi : Invariant (wheel D) (arrayPaint s : ZMod N → ℝ) :=
    inv_widen hw fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hw.trans hn) _ _)
  rw [trace_eq h (inv_times hi hp) (fun x => mul_nonneg (array_nn s x) (hW x)),
    ←sum_masks]
  refine sum_congr rfl fun l _ => trace_eq h
    (inv_times (inv_widen hw (color_inv l (hw.trans hn))) hp)
      (fun x => mul_nonneg (color_nn l x) (hW x)) _

def portionSize [NeZero M₀] (s : Finset (ZMod M₀)ˣ) := (s.card:ℝ)/M₀.totient

lemma residue_take [NeZero M₀] (s : Finset (ZMod M₀)ˣ) :
    M₀.totient*portionSize s = (s.card:ℝ) :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M₀)).ne')

lemma partial_trace [NeZero M₀] (h : Level D F) (hw : M₀ ∣ wheel D)
    (hn : wheel D ∣ N) (hp : Invariant (wheel D) W)
    (hW : ∀ x, 0 ≤ W x)
    (hh : ∀ s : Finset (ZMod M₀)ˣ, trace (arrayPaint s*W) f F ≤ R*portionSize s + ε) :
    ∃ e : (ZMod M₀)ˣ → ℝ, SmallError ε e ∧
      ∀ l, trace (color l*W) f F ≤ R + e l := by
  let g := fun l : (ZMod M₀)ˣ => trace (color l*W) f F - R
  let s := univ.filter fun l => 0 < g l
  refine ⟨fun l => max (g l) 0,⟨fun l => le_max_right ..,?_⟩,
    fun l => by linarith only [show trace (color l*W) f F - R ≤ max (g l) 0 from le_max_left ..]⟩
  have he : ∑ l, max (g l) 0 = ∑ l ∈ s, g l := by
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split
    · exact max_eq_left (by assumption : 0 < g l).le
    exact max_eq_right (le_of_not_gt (by assumption))
  rw [he]
  unfold g
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_trace h hw hn hp hW,←residue_take s]
  linarith only [mul_le_mul_of_nonneg_left (hh s) (Nat.cast_nonneg M₀.totient (α:=ℝ))]

end
end Linnik2.Finch.Basil

end

/- BasilCount -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}

variable [NeZero M₀]

lemma live_portion {x : Sample} (hw : M₀ ∣ wheel x.level.factorial) (s : Finset (ZMod M₀)ˣ) :
    pair (arrayPaint s * liveWeight x) 1 = portionSize s := by
  have ht : 0 < (M₀.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  apply mul_left_cancel₀ ht.ne'
  rw [←sum_masks,residue_take]
  have h (l : (ZMod M₀)ˣ) : pair (color l*liveWeight x) 1 = 1 := by
    simp only [pair,Pi.mul_apply,Pi.one_apply,mul_one]
    rw [show liveWeight x = omegaW x.level.factorial (N:=x.period) from funext wheelRaw_eq]
    exact mass_unit hw l
  simp only [h,sum_const,nsmul_eq_mul,mul_one]

lemma portion_upper (o : Run g₀ (t₀+1) neutral ε) (hη : 0 < η) :
    ∀ᶠ x in o.models, ∀ s : Finset (ZMod M₀)ˣ,
      pair (arrayPaint s*primeField x) 1 ≤ portionSize s + η := by
  have ht : 0 < (M₀.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  filter_upwards [eventually_all.mpr (fun l : (ZMod M₀)ˣ =>
    o.space_tends.eventually (Half.colored_PNT l hη))] with x hx
  intro s
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,residue_take,←sum_masks]
  have h (l : (ZMod M₀)ˣ) : pair (color l*primeField x) 1 ≤ 1+η := by
    simp only [pair,Pi.mul_apply,Pi.one_apply,mul_one]
    exact sub_le_iff_le_add'.mp (le_of_abs_le (hx l))
  refine (sum_le_sum (s:=s) (fun l _ => h l)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_add,mul_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ hη.le
  exact Nat.cast_le.mpr (by simpa only [ZMod.card_units_eq_totient] using card_le_univ s)

lemma read_portion (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hs : Represents 𝒱 (k+1) (primeField-liveWeight) totalResidue)
    (hw : M₀ ∣ wheel r₀.factorial) (hV : StableBound 𝒱 (k+1) V₀) (hη : 0 < η) :
    ∀ᶠ x in 𝒱, ∀ s : Finset (ZMod M₀)ˣ,
      |pair (arrayPaint s*primeField x-arrayPaint s*liveWeight x -
        (arrayPaint s*liveWeight x)*totalResidue x) (V₀ x)| ≤ η := by
  apply eventually_all.mpr
  intro s
  let X : FieldAt := fun _ => arrayPaint s
  have hh : ∀ᶠ x in 𝒱, X x ∈ Cube x.Space 1 ∧ Invariant (wheel r₀.factorial) (X x) := by
    filter_upwards [(o.tends.eventually_ge_atTop r₀).filter_mono hv] with x hx
    have h := arrayPaint_sheet (x:=x) hw ((wheel_chain hx).trans (dvd_mul_right _ _)) s
    exact ⟨h.small,h.period⟩
  filter_upwards [hs.reads _ (hV.cover zero_lt_one hh) _ hη] with x hx
  refine le_trans (le_of_eq (congrArg abs ?_)) hx
  refine expect_congr rfl fun y _ => ?_
  simp only [X,Pi.mul_apply,Pi.sub_apply]
  ring

end
end Linnik2.Finch.Basil

end

/- BasilArea -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}

lemma shave (s : Finset (ZMod M₀)ˣ) (f : ZMod N → ℝ) :
    wsize (arrayPaint s*W) f = wsize W (arrayPaint s*f) := by
  refine expect_congr rfl fun y _ => ?_
  rcases arrayPaint_values s y with e|e <;> simp [e]

lemma coat_size [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) :
    ∀ᶠ j in ℱ, ∀ᶠ r₀ : ℕ in atTop, ∀ᶠ x in 𝒱,
      ∀ χ, Sheet r₀ x χ → wsize (fixedWeight r₀ x) (χ*A₁ j x) ≤ 6 := by
  filter_upwards [(h.offset hv).sheets hv (Nat.succ_pos k) zero_lt_one] with j hj
  filter_upwards [hj] with r hr
  filter_upwards [hr,o₀.total_energy.filter_mono hv] with x hx he
  intro χ hχ
  exact sub_le_iff_le_add'.mp (le_of_abs_le (hx χ hχ)) |>.trans
    (by linarith only [(hχ.contract _).trans he])

structure Area (D M₀ : ℕ) [NeZero M₀] (P Ω W f z : ZMod N → ℝ) (δ η : ℝ) : Prop where
  hw : M₀ ∣ wheel D
  hn : wheel D ∣ N
  inv : Invariant (wheel D) W
  wpos : ∀ x, 0 ≤ W x
  opos : ∀ x, 0 ≤ Ω x
  cap : ∀ s : Finset (ZMod M₀)ˣ, pair (arrayPaint s*P) 1 ≤ portionSize s + η
  value : ∀ s : Finset (ZMod M₀)ˣ, pair (arrayPaint s*Ω) 1 ≤ portionSize s
  close : ∀ s : Finset (ZMod M₀)ˣ, wsize (arrayPaint s*Ω) (z-f) ≤ δ
  energy : ∀ s : Finset (ZMod M₀)ˣ, wsize (arrayPaint s*W) f ≤ 6

lemma area [NeZero M₀] (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hw : M₀ ∣ wheel r₀.factorial) (hη : 0 < η)
    (hc : ∀ᶠ x in 𝒱, wsize (liveWeight x) (totalResidue x-V₀ x) ≤ δ)
    (hs : ∀ᶠ x in 𝒱, ∀ χ, Sheet r₀ x χ → wsize (fixedWeight r₀ x) (χ*V₀ x) ≤ 6) :
    ∀ᶠ x in 𝒱, Area r₀.factorial M₀ (primeField x) (liveWeight x) (fixedWeight r₀ x)
      (V₀ x) (totalResidue x) δ η := by
  filter_upwards [hc,hs,(o.tends.eventually_ge_atTop r₀).filter_mono hv,
    (portion_upper (M₀:=M₀) o hη).filter_mono hv] with x hx hy hn hp
  have hz := (wheel_chain hn).trans (dvd_mul_right _ x.period)
  refine ⟨hw,hz,raw_inv hz,fun y => raw_nn _ _ y,live_nn x,hp,
    fun s => (live_portion (hw.trans (wheel_chain hn)) s).le,fun s => ?_,fun s => ?_⟩
  · rw [shave]
    exact ((arrayPaint_sheet (x:=x) hw hz s).contract _).trans hx
  rw [shave]
  exact hy _ (arrayPaint_sheet (x:=x) hw hz s)

end
end Linnik2.Finch.Basil

end

/- BasilSettle -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}

variable [NeZero M₀]

def Enough (M₀ : ℕ) [NeZero M₀] (W f F : ZMod N → ℝ) (R ε : ℝ) :=
  ∃ e : (ZMod M₀)ˣ → ℝ, SmallError ε e ∧
    ∀ l, trace (color l*W) f F ≤ R + e l

def Listens (M₀ : ℕ) [NeZero M₀] (P Ω z u : ZMod N → ℝ) (ε : ℝ) :=
  ∀ s : Finset (ZMod M₀)ˣ,
    |pair (arrayPaint s*P-arrayPaint s*Ω - (arrayPaint s*Ω)*z) u| ≤ ε

theorem settle [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
    (hu : u ≤ s) (he : ε ≤ 1) (hd : √(δ*7) ≤ ε)
    (hb : Budget i R a b η ε) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R η f) (hp : Path D s i p) (hq : Path D u i q')
    (hF : Level D (p i)) (hG : Level D (q' i))
    (hp' : ∀ x, p i x ∈ Set.Icc (0:ℝ) 1) (hq' : ∀ x, q' i x ∈ Set.Icc (0:ℝ) 1)
    (hh : Area D M₀ P Ω W f z δ ε)
    (hr : ∀ χ : ZMod N → ℝ, χ ∈ Cube (ZMod N) 1 → Invariant (wheel D) χ → (∀ y, 0 ≤ χ y) →
      Review d₀ k b₀ D i (χ*P) (χ*Y) (χ*Ω) (χ*W) s u a b)
    (hl : Listens M₀ P Ω z (act (fuse D (p i) (q' i)) f) ε) :
    Enough M₀ W f (joint D (p i) (q' i)) 2.2043 (21*ε) := by
  refine partial_trace (hF.joint hG) hh.hw hh.hn hh.inv hh.wpos ?_
  intro S
  have hv : Invariant (wheel D) (arrayPaint S : ZMod N → ℝ) :=
    inv_widen hh.hw fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hh.hw.trans hh.hn) _ _)
  have hc : (arrayPaint S : ZMod N → ℝ) ∈ Cube (ZMod N) 1 := by
    refine Model.cube.mpr fun x => ?_
    rcases arrayPaint_values S x with hx|hx <;> simp [hx]
  have ht := hb.report hb₀ hf hp hq hu (hr _ hc hv (array_nn S))
  exact charge_trace hF hG hp' hq' (inv_times hv hh.inv)
    (fun x => mul_nonneg (array_nn _ _) (hh.wpos x)) ht
    (fun x => mul_nonneg (array_nn _ _) (hh.opos x)) (hh.cap S) (hh.value S)
    (hl S) (hh.close S) (hh.energy S) he hd

end
end Linnik2.Finch.Basil

end

/- BasilArmed -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}

def Ready (p₀ : Lens s r μ) (i : ℕ) :=
  ∀ D [NeZero D] N [NeZero N], Path D s i (fun j => p₀.form j D N)

def select (p₀ : Lens s r μ) (q₀ : Lens u t μ) (i D : ℕ) : FieldAt :=
  fun x => fuse D (p₀.form i D x.modulus) (q₀.form i D x.modulus)

def scoreAt (p₀ : Lens s r μ) (q₀ : Lens u t μ) (i D : ℕ) : FieldAt :=
  fun x => joint D (p₀.form i D x.modulus) (q₀.form i D x.modulus)

theorem stable_fuse [NeZero D] (h : Family 𝒱 k V₀) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hp : Ready p₀ i) (hq : Ready q₀ i) :
    StableBound 𝒱 k (fun x => act (select p₀ q₀ i D x) (V₀ x)) := by
  apply Family.stable
  refine h.act (b:=Rye.charge i + 1*(Rye.charge i + Rye.charge i)) ?_ ?_
  · filter_upwards [(o.span (NeZero.pos D)).filter_mono hv] with x hx
    let : NeZero (span D x.modulus) := ⟨hx.ne'⟩
    exact ⟨((Level.lens p₀ i).fuse (Level.lens q₀ i)).even,
      fuse_pay ((hp D x.modulus).shape i le_rfl).price ((hq D x.modulus).shape i le_rfl).price⟩
  linarith only [charge_min i]

theorem armed [NeZero M₀] (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : Depth k) (h : Family 𝒱 (k+1) V₀)
    (hp : Ready p₀ i) (hq : Ready q₀ i) (hw : M₀ ∣ wheel r₀.factorial)
    (hη : 0 < η) :
    ∀ᶠ x in 𝒱, Listens M₀ (primeField x) (liveWeight x) (totalResidue x)
      (act (select p₀ q₀ i r₀.factorial x) (V₀ x)) η :=
  read_portion hv (o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)) hw
    (stable_fuse h hv hp hq) hη

end
end Linnik2.Finch.Basil

end

/- BasilStep -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}

def gate (r a : ℝ) := if r ≤ a then (1:ℝ) else 0

def sector (D : ℕ) (r t : ℝ) (x : ZMod N) :=
  (1-variance D N x)*gate r (mean D x) + variance D N x*gate t (mean D x)

lemma gate_nn (r a : ℝ) : 0 ≤ gate r a := by unfold gate; split <;> simp

lemma sector_nn [NeZero D] (r t : ℝ) (x : ZMod N) : 0 ≤ sector D r t x := by
  have h : 0 ≤ variance D N x ∧ variance D N x ≤ 1 := Orbit.intensity_unit 1 x
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (gate_nn ..)) (mul_nonneg h.1 (gate_nn ..))

lemma gate_le [NeZero D] (p₀ : Lens s r μ) (hi : ScreenOp.lowFee i ≤ μ/2) (x : ZMod N) :
    (1-μ)*gate r (mean D x) ≤ 2*p₀.form i D N x - p₀.form i D N x ^ 2 := by
  have h := p₀.bounds i (D:=D) x
  have h' := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  unfold gate
  split
  · next hx => linarith only [p₀.above hi x hx,h']
  linarith only [h.1,h']

lemma sector_le [NeZero D] (p₀ : Lens s r μ) (q₀ : Lens u t μ)
    (hi : ScreenOp.lowFee i ≤ μ/2) (x : ZMod N) :
    (1-μ)*sector D r t x ≤ joint D (p₀.form i D N) (q₀.form i D N) x := by
  have h : 0 ≤ variance D N x ∧ variance D N x ≤ 1 := Orbit.intensity_unit 1 x
  unfold sector joint
  rw [mul_add,mul_left_comm (1-μ),mul_left_comm (1-μ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (gate_le p₀ hi x) (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left (gate_le q₀ hi x) h.1)

end
end Linnik2.Finch.Basil

end

/- BasilJoint -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}

theorem joint_limit [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (p₀ : Lens s r μ) (q₀ : Lens u t μ)
    (hs : s ≤ 1) (hu : u ≤ s) (hh : 1.451 < s+u)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ j in ℱ, ∀ᶠ i : ℕ in atTop, ∀ᶠ r₀ : ℕ in atTop,
    ∀ M₀ [NeZero M₀], M₀ ∣ wheel r₀.factorial →
    ∀ᶠ x in 𝒱, Enough M₀ (fixedWeight r₀ x) (A₁ j x)
      (scoreAt p₀ q₀ i r₀.factorial x) 2.2043 (21*η) := by
  obtain ⟨P₀⟩ := Acorn.choose_net
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) hη
  filter_upwards [coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends g₀).eventually (trained ..)] with j hj hc hj'
  have hf := of_trained hj' hv
  obtain ⟨r₁,b₀,hb₀,R,hR,hr⟩ := hf.exists
  have h₁ := Nat.factorial_pos r₁
  obtain ⟨a,ha,ht⟩ := budget hR hη
  filter_upwards [p₀.path,q₀.path,prepared P₀ o₀ h₁ hk b₀ hs (hu.trans hs) hh ha]
    with i hp hq hi
  obtain ⟨b,τ,hb⟩ := ht i
  filter_upwards [hi b hb.second,hj] with r₀ hr₀ hs₀
  intro M₀ _ hw
  filter_upwards [hr₀.filter_mono hv,area hv hw hη hc hs₀,
    armed hv hk hf (p₀:=p₀) (q₀:=q₀) hp hq hw hη,hr τ hb.rad,
    (o₀.span h₁).filter_mono hv,(o₀.span (Nat.factorial_pos r₀)).filter_mono hv]
    with x hx hA hB hC hx₁ hx₂
  let : NeZero (span r₁.factorial x.modulus) := ⟨hx₁.ne'⟩
  let : NeZero (span r₀.factorial x.modulus) := ⟨hx₂.ne'⟩
  exact settle (p:=fun j => p₀.form j r₀.factorial x.modulus)
    (q':=fun j => q₀.form j r₀.factorial x.modulus) (M₀:=M₀) (P:=primeField x) (Ω:=liveWeight x) (Y:=wide P₀ x) (W:=fixedWeight r₀ x)
    (z:=totalResidue x) (f:=A₁ j x) (s:=s) (u:=u) (D:=r₀.factorial)
    (d₀:=r₁.factorial) (k:=k+1) (b₀:=b₀) (N:=x.modulus) hu hη' hd hb hb₀ hC (hp r₀.factorial x.modulus) (hq r₀.factorial x.modulus)
    (Level.lens p₀ i) (Level.lens q₀ i) (p₀.bounds (D:=r₀.factorial) (N:=x.modulus) i) (q₀.bounds (D:=r₀.factorial) (N:=x.modulus) i) hA hx hB

end
end Linnik2.Finch.Basil

end

/- BasilExact -/
section
namespace Linnik2.Finch.Basil
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Loam Tung Rye
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Flax (Sym act act_sub scaled small)
variable {D d₀ m₀ r₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {i j k b₀ : ℕ} {x y : ℝ}
variable {U₀ : Set (ZMod N → ℝ)}
open Landing Wheel.Mixed
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ L₁ L₂ : FieldAt} {g₀ t₀ : ℕ}
variable {o : Run g₀ (t₀+1) neutral ε}
variable {h₀ : ℕ}
open GridCS
open Sieve.Shell (exponent)

variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {p q' : ℕ → ZMod N → ℝ} {R : ℝ}
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}

variable [NeZero M₀]

lemma Enough.floor (h : Enough M₀ W f F 2.2043 (21*η))
    (hη : 0 < η) (hv : η ≤ 1/2) (he : 47*η ≤ ε)
    (hh : ∀ x, (1-η)*G x ≤ F x) :
    Enough M₀ W f G 2.2043 ε := by
  obtain ⟨e,⟨hn,hb⟩,hl⟩ := h
  refine ⟨fun l => 2*e l+5*η,⟨fun l => by have := hn l; positivity,?_⟩,fun l => ?_⟩
  · rw [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    linarith only [hb,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M₀.totient (α:=ℝ))]
  have h₁ : (1-η)*trace (color l*W) f G ≤ trace (color l*W) f F := by
    rw [trace,trace,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh x) (spec_nn ..)
  apply le_of_mul_le_mul_left _ (show 0 < 1-η by linarith only [hv])
  linarith only [h₁,hl l,hη,mul_nonneg (sub_nonneg.mpr hv) (hn l),
    mul_nonneg (sub_nonneg.mpr hv) hη.le]

lemma choose_window (ht : 0.468 < t) (hr : t ≤ r) (hh : 1.451 < r+t) :
    ∃ s u, 0.468 ≤ u ∧ u ≤ s ∧ s < r ∧ u < t ∧ 1.451 < s+u := by
  let z := min ((t-0.468)/2) ((r+t-1.451)/4)
  have hz : 0 < z := lt_min (by linarith only [ht]) (by linarith only [hh])
  have h₁ : z ≤ (t-0.468)/2 := min_le_left _ _
  have h₂ : z ≤ (r+t-1.451)/4 := min_le_right _ _
  exact ⟨r-z,t-z,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem exact_sector [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : 1.451 < r+t) (he : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ M [NeZero M], M ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough M (fixedWeight q x) (A₁ j x)
        (sector q.factorial r t) 2.2043 ν := by
  let η := min (ν/47) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  obtain ⟨s,u,h₁,hu,h₂,h₃,h₄⟩ := choose_window ht hr hh
  obtain ⟨p₀⟩ := lens_exists (h₁.trans hu) h₂ hs hη
  obtain ⟨q₀⟩ := lens_exists h₁ h₃ (hr.trans hs) hη
  filter_upwards [joint_limit h hv hk p₀ q₀ (h₂.le.trans hs) hu h₄ hη
    (hη'.trans (by norm_num))] with j hj
  obtain ⟨i,hi,hn⟩ := (hj.and (lowFee_tends.eventually (ge_mem_nhds (half_pos hη)))).exists
  filter_upwards [hi] with q hq
  intro M _ hw
  filter_upwards [hq M hw] with x hx
  exact hx.floor hη hη' hη'' (sector_le (D:=q.factorial) (N:=x.modulus) p₀ q₀ hn)

end
end Linnik2.Finch.Basil

end

/- BlueThird -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {r₁ t₁ : ℝ}
def strong : Program := fun d a => (2+plain d a+2*squared d a)/5

lemma strong_mean [NeZero X] [NeZero d] (y : ZMod X) :
    strong d (envelope d y) = Finch.Tung.mean d y := by
  simp only [strong,plain,squared,envelope,Finch.Tung.mean,Finch.Tung.mass,Finch.Loam.pulse,
    Complex.norm_conj,←expect_div,expect_add_distrib,←mul_expect,expect_const,
    univ_nonempty]
  ring

lemma strong_gate [NeZero X] [NeZero d] (r t : ℝ) :
    weightAt (lowerGate strong r t) d X = Finch.Basil.sector d r t := by
  funext y
  rw [weightAt,lowerGate,strong_mean,Finch.Basil.sector]
  rfl

lemma strong_cost (ht : 0.468 < t₁) (hr : t₁ ≤ r₁) (hs : r₁ ≤ 1) (hh : 1.451 < r₁+t₁) :
    Pays (lowerGate strong r₁ t₁) 2.2043 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  simp_rw [strong_gate]
  exact Finch.Basil.exact_sector h hv hk ht hr hs hh hν

def thirdSector (ht : 0.468 < t₁) (hr : t₁ ≤ r₁) (hs : r₁ ≤ 1) (hh : 1.451 < r₁+t₁) :
    Label := ⟨lowerGate strong r₁ t₁,2.2043,by norm_num,strong_cost ht hr hs hh,by
    intro d X _ _ y
    rw [strong_gate]
    exact Finch.Basil.sector_nn ..⟩

end
end Linnik2.Blue

end

/- BlueRuler -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

lemma enough_mean [Nonempty I] [NeZero w] [NeZero X]
    {T : I → ZMod X → ℝ} (h : ∀ i, Enough w W f (T i) C ε)
    (hl : ∀ y, G y ≤ 𝔼 i, T i y) : Enough w W f G C ε := by
  unfold Enough at *
  choose e he hv using h
  refine ⟨fun l => 𝔼 i, e i l,⟨fun l => expect_nonneg fun i _ => (he i).1 l,?_⟩,?_⟩
  · rw [← expect_sum_comm univ univ e]
    exact expect_le univ_nonempty fun i _ => (he i).2
  intro l
  have hh := expect_le_expect (s:=univ) fun i _ => hv i l
  rw [expect_add_distrib,expect_const univ_nonempty] at hh
  refine le_trans ?_ hh
  unfold Finch.Pecan.trace
  rw [expect_sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← expect_mul]
  exact mul_le_mul_of_nonneg_right (hl y) (spec_nn ..)

theorem pays_mean [Nonempty I] {P : I → Program} {Q : Program}
    (h : ∀ i, Pays (P i) C)
    (hl : ∀ d X [NeZero d] [NeZero X] (y : ZMod X),
      weightAt Q d X y ≤ 𝔼 i, weightAt (P i) d X y) : Pays Q C := by
  intro ι ℱ _ L₁ 𝒱 k o hL hv hk hg ν hν
  filter_upwards [eventually_all.mpr (fun i => h i hL hv hk hg ν hν)] with j hj
  filter_upwards [eventually_all.mpr hj] with q hq
  intro w _ hw
  filter_upwards [eventually_all.mpr (fun i => hq i w hw)] with x hx
  exact enough_mean hx (hl q.factorial x.modulus)

end
end Linnik2.Blue

end

/- BlueStair -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pecan (gate)

def climb (t : ℝ) : ℝ := max 0 (min 1 t)
lemma climb_mem (t : ℝ) : climb t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

lemma step_size (n : ℕ) (t : ℝ) :
    n*climb t = max 0 (n*t) - max 0 (n*t-n) := by
  have he : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  unfold climb
  rcases le_total t 0 with h|h
  · rw [min_eq_right (h.trans zero_le_one),max_eq_left h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos he h),
        max_eq_left (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos he h).trans he))]
    ring
  rw [max_eq_right (mul_nonneg he h)]
  rcases le_total t 1 with u|u
  · rw [max_eq_left (sub_nonpos.mpr (mul_le_of_le_one_right he u)),min_eq_right u,max_eq_right h,sub_zero]
  rw [min_eq_left u,max_eq_right zero_le_one,
    max_eq_right (sub_nonneg.mpr (le_mul_of_one_le_right he u))]
  ring

lemma unit_step (a : ℝ) (i : ℕ) :
    max 0 (a-i) - max 0 (a-↑(i+1)) ≤ gate i a := by
  rw [gate,Nat.cast_add,Nat.cast_one]
  split_ifs with h
  · have hh := le_max_right 0 (a-(i+1))
    rw [max_eq_right (sub_nonneg.mpr h)]
    linarith only [hh]
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]
  exact sub_nonpos.mpr (le_max_left ..)

def mark {n : ℕ} (i : Fin n) : ℝ := i.val/(n:ℝ)
lemma climb_floor (n : ℕ) [NeZero n] (t : ℝ) :
    climb t ≤ 𝔼 i : Fin n, gate (mark i) t := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,le_div_iff₀ hn,mul_comm,step_size]
  have hh : ∀ i : Fin n, gate (mark i) t = gate i.val (n*t) := by
    intro i
    simp only [gate,mark,div_le_iff₀ hn,mul_comm t]
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range (fun i => gate i (n*t))]
  have hl := sum_le_sum (s:=range n) (fun i _ => unit_step (n*t) i)
  rw [sum_range_sub' (fun i => max 0 (n*t-i)) n,Nat.cast_zero,sub_zero] at hl
  exact hl

lemma climb_rev (n : ℕ) [NeZero n] (t : ℝ) :
    climb t ≤ 𝔼 i : Fin n, gate (mark i.rev) t := by
  have h := climb_floor n t
  rw [expect_eq_sum_div_card] at h ⊢
  rw [← Equiv.sum_comp (Fin.revPerm (n:=n)) (fun i => gate (mark i) t)] at h
  exact h

end
end Linnik2.Blue

end

/- BlueRamp -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pecan (gate)

variable {H : ℝ}

def rise (H R : ℝ) (i : Fin n) := H + R*mark i
def fall (H R : ℝ) (i : Fin n) := H - R + R*mark i.rev

lemma mark_mem (i : Fin n) : mark i ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  unfold mark
  exact ⟨by positivity,(div_le_one h).mpr (by exact_mod_cast i.isLt.le)⟩

lemma wedges (hR : 0 < R) (H : ℝ) (i : Fin n) :
    H-R ≤ fall H R i ∧ fall H R i ≤ rise H R i ∧ rise H R i ≤ H+R := by
  obtain ⟨h₁,h₂⟩ := mark_mem i
  obtain ⟨h₃,h₄⟩ := mark_mem i.rev
  unfold fall rise
  exact ⟨le_add_of_nonneg_right (mul_nonneg hR.le h₃),
    by linarith only [mul_le_of_le_one_right hR.le h₄,mul_nonneg hR.le h₁], add_le_add_right (mul_le_of_le_one_right hR.le h₂) H⟩

lemma wedge_sum (H R : ℝ) (i : Fin n) :
    rise H R i + fall H R i = 2*H - R/n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hh : (i.val:ℝ)+i.rev.val+1=n := by
    exact_mod_cast (show i.val + i.rev.val + 1 = n from by rw [Fin.val_rev];omega)
  unfold rise fall mark
  field_simp
  linarith only [congrArg (fun a => R*a) hh]

def mixRamp (H R x V : ℝ) :=
  (1-V)*climb ((x-H)/R) + V*climb ((x-(H-R))/R)

def ramp (P : Program) (H R : ℝ) : Program :=
  fun d a => mixRamp H R (P d a) (squared d a)

lemma ramp_nn (H R x : ℝ) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ mixRamp H R x v := add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) (climb_mem _).1)
    (mul_nonneg hv.1 (climb_mem _).1)

lemma scaled_gate (x H t : ℝ) (hR : 0 < R) :
    gate t ((x-H)/R) = gate (H+R*t) x := by
  simp only [gate,le_div_iff₀ hR,mul_comm t,le_sub_iff_add_le,add_comm (R*t)]

lemma ramp_mean (H x v : ℝ) (hR : 0 < R) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) [NeZero n] :
    mixRamp H R x v ≤ 𝔼 i : Fin n,
      ((1-v)*gate (rise H R i) x + v*gate (fall H R i) x) := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (climb_floor n ((x-H)/R)) (sub_nonneg.mpr hv.2))
    (mul_le_mul_of_nonneg_left (climb_rev n ((x-(H-R))/R)) hv.1)
  simp_rw [scaled_gate _ _ _ hR, mul_expect,← expect_add_distrib] at h
  exact h

end
end Linnik2.Blue

end

/- BlueGlide -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pecan (gate)

variable {H : ℝ}
def FanCost (P : Program) (D : ℝ) :=
  ∀ {r t : ℝ}, 0.468 < t → t ≤ r → r ≤ 1 → D < r+t → Pays (lowerGate P r t) 2.2043

lemma ramp_pays {P : Program} (hh : FanCost P D) (hr : 0 < R)
    (hlo : 0.468 < H-R) (hhi : H+R ≤ 1) (hgap : D < 2*H) :
    Pays (ramp P H R) 2.2043 := by
  have hu := sub_pos.mpr hgap
  obtain ⟨n,hn⟩ := exists_nat_gt (R/(2*H-D))
  have h₁ : 0 < (n:ℝ) := lt_trans (div_pos hr hu) hn
  have hn' : 0 < n := by exact_mod_cast h₁
  let : NeZero n := ⟨hn'.ne'⟩
  have h₂ : R / n < 2*H-D := (div_lt_iff₀ h₁).mpr
    ((div_lt_iff₀ hu).mp hn |>.trans_eq (mul_comm ..))
  have h₃ (i : Fin n) : Pays (lowerGate P (rise H R i) (fall H R i)) 2.2043 := by
    obtain ⟨h₄,h₅,h₆⟩ := wedges hr H i
    apply hh (hlo.trans_le h₄) h₅ (h₆.trans hhi)
    rw [wedge_sum]
    linarith only [h₂]
  apply pays_mean h₃
  intro d X _ _ y
  have h₄ : squared d (envelope d y) ∈ Set.Icc (0:ℝ) 1 := Orbit.intensity_unit (d:=d) 1 y
  exact ramp_mean H (P d (envelope d y)) _ hr h₄ n

def pricedRamp {P : Program} (hh : FanCost P D) (hr : 0 < R)
    (hlo : 0.468 < H-R) (hhi : H+R ≤ 1) (hgap : D < 2*H) : Label :=
  ⟨ramp P H R,2.2043,by norm_num,ramp_pays hh hr hlo hhi hgap,by
   intro d X _ _ y
   exact ramp_nn _ _ _ _ (Orbit.intensity_unit (d:=d) 1 y)⟩

lemma plain_window : FanCost plain 1.350732 := fun {_ _} => plain_cost
lemma joint_window : FanCost joint 1.401 := fun {_ _} => joint_cost
lemma strong_window : FanCost strong 1.451 := fun {_ _} => strong_cost

end
end Linnik2.Blue

end

/- BlueColumn -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Sieve.Shell (exponent)
variable {d₀ j₀ s t : ℕ} {o : Run s (k+1) neutral η}
variable {𝒰 : Ultrafilter Half.Site} {𝒱 : Ultrafilter Sample}
variable {Y Z U V : FieldAt} {x : Sample}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt}

open Finch.Pecan (variance drum Family)
open Finch.Laurel (act Sym)
open Finch.Elm (Shape Path charge)
open Mesa.ScreenOp (lowFee)
open Spectral

open Finch.Pecan (Level)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Finch.Holly (mean)
open Mesa.ScreenOp (lowFee_pos)

open Mesa (row_unit Tight)
open Mesa.ScreenOp (height height_grows)
open Marina (row doubled upper_ge upper sector_bound)
open Finch.Pecan (Near Base)
open Finch.Elm (tailCost tailCost_tends rate_pos)
variable {u : Chart} {r : ℕ}

open Finch.Pecan (mirrored_plain wheel_mass chargeError Plain spectrum wsize_pair trace_eq)
open Finch.Holly (Fare)
open Finch.Pecan (Enough partial_trace array_nn spectral spec_nn)
variable {ν : ℝ}

open Finch.Pecan (sum_spec shave live_portion)
open Strong.Origin
variable {σ : ℝ}

open Mesa (Depth)
open Finch.Pecan (gate)

variable {a : J → Fin d → ℝ} {g g' : J → (ZMod w)ˣ → ℝ}
variable {L : I → Label} {e : (ZMod w)ˣ → ℝ} {b : (ZMod w)ˣ}

def quoteAt (L : I → Label) (c : I → (ZMod w)ˣ → ℝ) (v : Fin d → ℝ) (b : (ZMod w)ˣ) :=
  ∑ i, c i b * (L i).test d v

def Column (L : I → Label) (d w : ℕ) [NeZero w] (c : I → (ZMod w)ˣ → ℝ) :=
  ∀ {v : Fin d → ℝ} {u : (ZMod w)ˣ → ℝ},
    (∀ i, v i ∈ Set.Icc (0:ℝ) 1) → admissible v → PathRule v → (∀ b, 0 ≤ u b) →
    board w v u ≤ 𝔼 b, quoteAt L c v b * u b ^ 2

lemma quote_cap {c : I → (ZMod w)ˣ → ℝ} (ha : Allowed L a g)
    (hc : ∀ i b, 0 ≤ c i b) (b : (ZMod w)ˣ) :
    (∑ y, quoteAt L c (a y) b * g y b ^ 2) ≤ ∑ i, c i b * (L i).price := by
  simp_rw [quoteAt,sum_mul,mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (ha.priced i b) (hc i b)

lemma Column.apply [NeZero w] {c : I → (ZMod w)ˣ → ℝ} (hs : Column L d w c)
    (ha : Allowed L a g) (y : J) :
    board w (a y) (g y) ≤ 𝔼 b, quoteAt L c (a y) b * g y b ^ 2 := by
  by_cases hu : ∃ b, 0 < g y b
  · obtain ⟨b,hb⟩ := hu
    exact hs (ha.box y) (ha.low y b hb) (ha.path y) (ha.nn y)
  push Not at hu
  have hz (b) := le_antisymm (hu b) (ha.nn y b)
  simp [board,hz,expect_eq_sum_div_card]

lemma Column.toCost [NeZero w] {c : I → (ZMod w)ˣ → ℝ} (hs : Column L d w c)
    (hc : ∀ i b, 0 ≤ c i b)
    (hp : (𝔼 b, ∑ i, c i b * (L i).price) ≤ A*board w (1 : Fin d → ℝ) 1 + ε) :
    FiniteCost L d w A ε := by
  intro J _ a g ha
  refine (sum_le_sum (fun y _ => hs.apply ha y)).trans (le_trans ?_ hp)
  rw [← expect_sum_comm univ univ (fun b y => quoteAt L c (a y) b * g y b ^ 2)]
  exact expect_le_expect fun b _ => quote_cap ha hc b

end
end Linnik2.Blue

end

/- BlueArc -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pecan (gate)

open Skew.Band.Mean
variable {L : I → Label} {c : I → (ZMod w)ˣ → ℝ}
variable {s t g h₀ : (ZMod w)ˣ → ℝ} {v : Fin d → ℝ}

def linkWeight (v : Fin d → ℝ) (b c : (ZMod w)ˣ) :=
  𝔼 p : Slot d, 𝔼 u : Slot d, edge p u b c * fourMag v p u

lemma link_nn (hv : ∀ i, 0 ≤ v i) (b c : (ZMod w)ˣ) : 0 ≤ linkWeight v b c :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (edge_nn ..) (mul_nonneg (mul_nonneg (hv _) (hv _)) (mul_nonneg (hv _) (hv _)))

lemma link_flip (v : Fin d → ℝ) (b c : (ZMod w)ˣ) : linkWeight v b c = linkWeight v c b := by
  rw [linkWeight,linkWeight,expect_comm]
  exact expect_congr rfl fun u _ => expect_congr rfl fun p _ =>
    congrArg₂ (· * ·) (edge_symm p u b c) (mul_comm ..)

lemma board_link [NeZero w] (v : Fin d → ℝ) (g : (ZMod w)ˣ → ℝ) :
    board w v g = 𝔼 b, 𝔼 c, linkWeight v b c * (g b*g c) := by
  simp_rw [linkWeight,expect_mul]
  simp only [mul_assoc]
  unfold board
  have perm {T U : Type} [Fintype T] [Fintype U] (f : T → T → U → U → ℝ) :
      (𝔼 i, 𝔼 j, 𝔼 a, 𝔼 b, f i j a b) = 𝔼 a, 𝔼 b, 𝔼 i, 𝔼 j, f i j a b := by
    have mid (i : T) : (𝔼 j, 𝔼 a, 𝔼 b, f i j a b) = 𝔼 a, 𝔼 b, 𝔼 j, f i j a b := by
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm ..
    simp_rw [mid]
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm ..
  exact perm (fun p u b c => edge p u b c * (fourMag v p u * (g b*g c)))

end
end Linnik2.Blue

end

/- BlueSchur -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pecan (gate)

open Skew.Band.Mean
variable {L : I → Label} {c : I → (ZMod w)ˣ → ℝ}
variable {s t g h₀ : (ZMod w)ˣ → ℝ} {v : Fin d → ℝ}

lemma half_bound (x y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    2*(x*y) ≤ v*(x^2/u) + u*(y^2/v) := by
  field_simp
  nlinarith only [sq_nonneg (v*x-u*y)]

def degree [NeZero w] (v : Fin d → ℝ) (s : (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) :=
  𝔼 c : (ZMod w)ˣ, linkWeight v b c * s c

lemma link_average [NeZero w] (v : Fin d → ℝ) (s t : (ZMod w)ˣ → ℝ) :
    (𝔼 b, 𝔼 c, linkWeight v b c * (s b * t c)) = 𝔼 b, degree v s b * t b := by
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  rw [degree,expect_mul]
  exact expect_congr rfl fun a _ => by rw [link_flip,mul_assoc]

theorem schur [NeZero w] (hv : ∀ i, 0 ≤ v i) (hs : ∀ b, 0 < s b)
    (hd : ∀ b, degree v s b ≤ t b * s b) (g : (ZMod w)ˣ → ℝ) :
    board w v g ≤ 𝔼 b, t b * g b ^ 2 := by
  let k := fun b => g b ^ 2 / s b
  have h (b a) : 2*(linkWeight v b a * (g b*g a)) ≤
      linkWeight v b a * (s a * k b) + linkWeight v b a * (s b * k a) := by
    rw [mul_left_comm,←mul_add]
    exact mul_le_mul_of_nonneg_left (half_bound _ _ (hs _) (hs _)) (link_nn hv _ _)
  have hh := expect_le_expect (s:=univ) fun b _ => expect_le_expect (s:=univ) fun a _ => h b a
  have h₁ : (𝔼 b, 𝔼 a, linkWeight v b a * (s a*k b)) =
      𝔼 b, degree v s b * k b := by
    refine expect_congr rfl fun b _ => ?_
    simp only [degree,expect_mul,mul_assoc]
  simp_rw [←mul_expect,expect_add_distrib] at hh
  rw [h₁,link_average v s k] at hh
  rw [board_link]
  have ht : (𝔼 b, degree v s b * k b) ≤ 𝔼 b, t b * g b ^ 2 := by
    refine expect_le_expect fun b _ => ?_
    have hk : 0 ≤ k b := div_nonneg (sq_nonneg _) (hs b).le
    apply (mul_le_mul_of_nonneg_right (hd b) hk).trans_eq
    unfold k
    rw [mul_assoc,mul_div_cancel₀ _ (hs b).ne']
  linarith only [hh,ht]

end
end Linnik2.Blue

end

/- BlueBid -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pecan (gate)

open Skew.Band.Mean
variable {L : I → Label} {c : I → (ZMod w)ˣ → ℝ}
variable {s t g h₀ : (ZMod w)ˣ → ℝ} {v : Fin d → ℝ}

def Offer (L : I → Label) (d w : ℕ) [NeZero w] (c : I → (ZMod w)ˣ → ℝ) :=
  ∀ v : Fin d → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) 1) → admissible v → PathRule v →
  ∃ s : (ZMod w)ˣ → ℝ, (∀ b, 0 < s b) ∧ ∀ b, degree v s b ≤ quoteAt L c v b * s b

lemma Offer.column [NeZero w] (h : Offer L d w c) : Column L d w c := by
  intro v u hv ha hp _
  obtain ⟨s,hs,hd⟩ := h v hv ha hp
  exact schur (fun i => (hv i).1) hs hd u

def Bid (A : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (L : I → Label),
    ∀ᶠ q : ℕ in atTop, ∃ c : I → (ZMod (rack q))ˣ → ℝ,
      (∀ i b, 0 ≤ c i b) ∧
      (𝔼 b, ∑ i, c i b * (L i).price) ≤ A*board (rack q) (1 : Fin q.factorial → ℝ) 1 ∧
      Offer L q.factorial (rack q) c

theorem Bid.finite (h : Bid A) : FiniteStep A := by
  obtain ⟨I,hI,L,hL⟩ := h
  intro ε hε
  refine ⟨I,hI,L,?_⟩
  filter_upwards [hL] with q hq
  obtain ⟨c,hc,hp,ho⟩ := hq
  exact Column.toCost (Offer.column ho) hc (hp.trans (le_add_of_nonneg_right hε.le))

theorem Bid.done (h : Bid A) (ha : 0 ≤ A) (hA : A < 7/8) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S :=
  h.finite.done ha hA

end
end Linnik2.Blue

end

/- BlueSlope -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Half Spectral
open scoped ComplexConjugate

lemma step_price {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : 0 ≤ y)
    (hh : 2*x^2-1 ≤ y) :
    |x-y| ≤ 6.83*(x-x^2) - (x-y) := by
  have h₁ : 0 ≤ x-x^2 := by nlinarith only [hx.1,hx.2]
  have h₂ : x-y ≤ 3.415*(x-x^2) := by
    rcases le_total x 0.7071 with h|h
    · nlinarith only [hx.1,hy,mul_le_mul_of_nonneg_left h hx.1]
    nlinarith only [hh,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx.2),hx.2]
  exact abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₂]⟩

lemma step_complement {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : 0 ≤ y) :
    |x-y| ≤ 6.83*(x-x^2) - (x-y) + 2 := by
  have h₁ : 0 ≤ x-x^2 := by nlinarith only [hx.1,hx.2]
  exact abs_le.mpr ⟨by linarith only [h₁,hx.2,hy],by linarith only [h₁,hx.2,hy]⟩

def variation (z : Fin d → ℝ) := 𝔼 i, |z i - z (finRotate d i)|

lemma turn_bound {z : Fin (n+1) → ℝ} (hp : PathRule z) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1)
    (i : Fin (n+1)) :
    |z i - z (finRotate (n+1) i)| ≤
      6.83*(z i-z i^2) - (z i-z (finRotate (n+1) i)) + if i = Fin.last n then 2 else 0 := by
  split_ifs with h
  · exact step_complement (hz _) (hz _).1
  rw [add_zero]
  apply step_price (hz i) (hz _).1 (hp i _ _)
  have h₁ : i.val < n := by
    by_contra! hh
    apply h
    exact Fin.ext (show i.val = n from by omega)
  obtain ⟨k,hk⟩ := i
  rw [finRotate_of_lt (show k < n from h₁)]

end
end Linnik2.Blue

end

/- BlueTurn -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Half Spectral
open scoped ComplexConjugate

lemma turns (z : Fin d → ℝ) : (𝔼 i, z (finRotate d i)) = 𝔼 i, z i := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,Equiv.sum_comp (finRotate d) z]

lemma last_rate (n : ℕ) :
    (𝔼 i : Fin (n+1), if i = Fin.last n then (2:ℝ) else 0) = 2/(↑(n+1:ℕ):ℝ) := by
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  simp

theorem PathRule.variation_bound {z : Fin d → ℝ} (hp : PathRule z)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    variation z ≤ 6.83*(plain d z-squared d z) + 2/d := by
  cases d with
  | zero => simp [variation,plain,squared,expect_eq_sum_div_card]
  | succ n =>
    have hh := expect_le_expect (s:=univ) fun i _ => turn_bound hp hz i
    rw [expect_add_distrib,last_rate,expect_sub_distrib,←mul_expect,
      expect_sub_distrib,expect_sub_distrib,turns,sub_self,sub_zero] at hh
    exact hh

end
end Linnik2.Blue

end

/- JewelQuote -/
section
namespace Linnik2.Finch.Jewel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {F : Measure N}
def adjusted (k : ℤ) : Poly := [(Tag.py,0*k),(Tag.py1,4*k),(Tag.py2,-(2*k)),(Tag.qz,0*k),(Tag.qz1,4*k),(Tag.qz2,-(2*k))]
def invoice (D : Data) (k : ℤ) := bill D.z + total (adjusted k ++ D.poly)

def offer (F : Measure N) (x y : ZMod N) : ℂ := Complex.ofReal ((0*F Tag.py x y + 4*F Tag.py1 x y - 2*F Tag.py2 x y) +
    (0*F Tag.qz x y + 4*F Tag.qz1 x y - 2*F Tag.qz2 x y))

def Quote (r : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ, ∀ {I : Type} [Fintype I] [Nonempty I]
    {N : ℕ} [NeZero N] (S T : Set (ZMod N)) (H : I → ZMod N → ZMod N → Tag → ℂ),
    (∀ i, Layer (H i)) → Gate S T (mix (fun i => meter (H i))) m δ →
    Mark S T (offer (mix (fun i => meter (H i)))) r a

omit [NeZero N] in
lemma offer_eq (F : Measure N) {k : ℤ} (hk : 0 < (k:ℝ)) :
    (((k:ℝ)⁻¹:ℝ):ℂ) • pay F (adjusted k) = offer F := by
  funext x y
  simp only [offer,pay,adjusted,cash_cons,cash_nil,add_zero,Pi.smul_apply,smul_eq_mul,
    ← Complex.ofReal_mul,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_zero]
  congr 1
  field_simp
  ring

lemma allowance (b : ℝ) (h : s < r) :
    ∃ δ : ℝ, 0 < δ ∧ s+b*(4*δ) ≤ r := by
  have hh : Tendsto (fun x : ℝ => s+b*(4*x)) (𝓝 0) (𝓝 s) := by
    simpa using (show Continuous (fun x : ℝ => s+b*(4*x)) by fun_prop).continuousAt
      (x:=0) |>.tendsto
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact (hx.and
    ((hh.eventually (ge_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists

theorem quote_ok {D : Data} (hc : D.check = true) {k : ℤ} (hk : 0 < (k:ℝ))
    (h : (invoice D k:ℝ) < k*r) : Quote r := by
  let l := adjusted k ++ D.poly
  obtain ⟨δ,hδ,hg⟩ := allowance (budget l) h
  obtain ⟨a,ha⟩ := (checked hc).mix
  let w := (k:ℝ)⁻¹
  refine ⟨need l,δ,hδ,(w+w^2)*(2*(a+2*(tolls (canon l)+0))),?_⟩
  intro I _ _ N _ S T H hH hG
  have hm := (ha S T H hH).add (hG.price l le_rfl)
  unfold l at hm
  rw [pay_add,add_comm (pay _ (adjusted _)),neg_add_cancel_left] at hm
  have hu := hm.scale (inv_nonneg.mpr hk.le)
  rw [offer_eq _ hk] at hu
  refine hu.relax ?_ le_rfl
  rw [inv_mul_le_iff₀ hk]
  rw [invoice,Int.cast_add,add_assoc] at hg
  exact hg

end
end Linnik2.Finch.Jewel

end

/- JewelScore -/
section
namespace Linnik2.Finch.Jewel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Metre
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}
open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

def pulse (N : ℕ) [NeZero N] (D : ℕ) (x : ZMod N) (i : Fin D) :=
  conj (symb (ray N D (1*2^i.val)) x)

def tip (p : Note) (z : ℂ) : ℝ := (conj p.1 * z).re
def vote (p : Note) (z : ℂ) : ℝ := ((0+4*p.2)*tip p z + 2*(1-p.2^2))/4
def score (p : Fin D → Note) (x : ZMod N) := 𝔼 i, vote (p i) (pulse N D x i)

lemma repeat_self (p : Fin D → Note) (i : Fin D) : repeatAt p i.val = p i := by
  unfold repeatAt
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma field_py (hp : ∀ i, OK (p i)) (q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' Tag.py x y = 𝔼 i, tip (p i) (pulse N D y i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.py = conj (p i).1 := by
    simp [tag,play,level,Tag.py,Chord.nil,Amp.nil,repeat_self,Complex.inv_eq_conj (hp i).1]
  have ht (j : ℕ) : key j x y Tag.py = y * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [key,Tag.py]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]

lemma field_py1 (hp : ∀ i, OK (p i)) (q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' Tag.py1 x y = 𝔼 i, (p i).2 * tip (p i) (pulse N D y i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.py1 =
      conj (p i).1 * (p i).2 := by
    simp [tag,play,level,Tag.py1,Tag.py,Chord.nil,Amp.nil,repeat_self,
      Complex.inv_eq_conj (hp i).1]
  have ht (j : ℕ) : key j x y Tag.py1 = y * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [key,Tag.py1,Tag.py]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma field_py2 [NeZero (span D N)] (p q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' Tag.py2 x y = 𝔼 i, (p i).2^2 := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.py2 =
      Complex.ofReal ((p i).2^2) := by
    simp [tag,play,level,Tag.py2,Tag.neutral,Chord.nil,Amp.nil,repeat_self]
  have ht (j : ℕ) : key j x y Tag.py2 = 0 := by simp [key,Tag.py2,Tag.neutral]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp [tune,repeat_tag,he,ht,expect_const univ_nonempty]
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

lemma field_qz (p : Fin D → Note) (hq : ∀ i, OK (q' i)) (x y : ZMod N) :
    Metre.field N p q' Tag.qz x y = 𝔼 i, tip (q' i) (pulse N D (x-y) i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.qz = conj (q' i).1 := by
    simp [tag,play,level,Tag.qz,Chord.nil,Amp.nil,repeat_self,Complex.inv_eq_conj (hq i).1]
  have ht (j : ℕ) : key j x y Tag.qz = (x-y) * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [key,Tag.qz]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]

lemma field_qz1 (p : Fin D → Note) (hq : ∀ i, OK (q' i)) (x y : ZMod N) :
    Metre.field N p q' Tag.qz1 x y = 𝔼 i, (q' i).2 * tip (q' i) (pulse N D (x-y) i) := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.qz1 =
      conj (q' i).1 * (q' i).2 := by
    simp [tag,play,level,Tag.qz1,Tag.qz,Chord.nil,Amp.nil,repeat_self,
      Complex.inv_eq_conj (hq i).1]
  have ht (j : ℕ) : key j x y Tag.qz1 = (x-y) * (↑(1:ℕ):ZMod N) * 2^(j+1) := by
    simp [key,Tag.qz1,Tag.qz]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp only [tune,repeat_tag,he,ht,←mul_expect,pos_equiv,pulse,tip]
  rw [mul_right_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

lemma field_qz2 [NeZero (span D N)] (p q' : Fin D → Note) (x y : ZMod N) :
    Metre.field N p q' Tag.qz2 x y = 𝔼 i, (q' i).2^2 := by
  have he (i : Fin D) : tag (repeatAt p) (repeatAt q') i.val Tag.qz2 =
      Complex.ofReal ((q' i).2^2) := by
    simp [tag,play,level,Tag.qz2,Tag.neutral,Chord.nil,Amp.nil,repeat_self]
  have ht (j : ℕ) : key j x y Tag.qz2 = 0 := by simp [key,Tag.qz2,Tag.neutral]
  rw [unfold_field,real_avg]
  refine expect_congr rfl fun i _ => ?_
  simp [tune,repeat_tag,he,ht,expect_const univ_nonempty]
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

end
end Linnik2.Finch.Jewel

end

/- JewelRate -/
section
namespace Linnik2.Finch.Jewel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Metre
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

variable {P R : ℕ → Note} {j k M X h : ℕ}
open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}

def duet (p q' : Fin D → Note) (x y : ZMod N) :=
  Complex.ofReal (score p y + score q' (x-y))

def Law (r : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ,
    ∀ {D N : ℕ} [NeZero D] [NeZero N] [NeZero (span D N)]
    (S T : Set (ZMod N)) (p q' : Fin D → Note), (∀ i, OK (p i)) → (∀ i, OK (q' i)) →
    2/((span D N*D:ℕ):ℝ) ≤ δ → (∀ x ∈ S, Quiet D (m*2^D) δ x) →
    Mark S T (duet p q') r a

lemma score_view (p : Fin D → Note) (x : ZMod N) :
    score p x = (2 + (0*(𝔼 i, tip (p i) (pulse N D x i)) +
      4*(𝔼 i, (p i).2 * tip (p i) (pulse N D x i)) - 2*(𝔼 i, (p i).2^2)))/4 := by
  simp only [score,vote,←expect_div,add_mul,mul_sub,mul_one,mul_assoc,expect_add_distrib,
    expect_sub_distrib,←mul_expect,expect_const univ_nonempty]
  ring

lemma duet_view [NeZero (span D N)] (hp : ∀ i, OK (p i)) (hq : ∀ i, OK (q' i)) :
    duet (N:=N) p q' = (((1/4:ℝ):ℂ)) •
      (offer (Metre.field N p q') + ((4:ℝ):ℂ) • 1) := by
  funext x y
  rw [duet,score_view,score_view,Pi.smul_apply,Pi.smul_apply,Pi.add_apply,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,Pi.one_apply,Pi.one_apply,offer,field_py hp,field_qz _ hq,field_py1 hp,
    field_qz1 _ hq,field_py2,field_qz2,smul_eq_mul,smul_eq_mul,mul_one,
    ←Complex.ofReal_add,←Complex.ofReal_mul]
  congr 1
  ring

lemma law_of_quote (h : Quote 2.000004) : Law 1.500001 := by
  obtain ⟨m,δ,hδ,a,ha⟩ := h
  refine ⟨m,δ,hδ,((1/4)+(1/4:ℝ)^2)*(2*(a+(4+4^2)*0)),?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  rw [duet_view hp hq]
  have hf := ha S T (fun i : Fin (span D N*D) => tune (repeatAt p) (repeatAt q') i)
    (fun _ => tune_layer (repeat_unit hp) (repeat_unit hq) _)
    (field_gate hp hq hδ.le hm hs)
  have ht := (Mark.base (Finch.unit S T)).scale (by norm_num : (0:ℝ) ≤ 4)
  exact ((hf.add ht).scale (by norm_num : (0:ℝ) ≤ 1/4)).relax (by norm_num) le_rfl

end
end Linnik2.Finch.Jewel

end

/- JewelResult -/
section
namespace Linnik2.Finch.Jewel
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

def entry : Data :=
  ⟨[],[],[],[[
    (⟨1,0,Chord.nil,Chord.nil,Amp.nil,Amp.nil⟩,[-2]),
    (⟨0,0,⟨1,0,0,0,0⟩,Chord.nil,⟨1,0,0⟩,Amp.nil⟩,[2]),
    (⟨1,1,Chord.nil,⟨-1,0,0,0,0⟩,Amp.nil,⟨1,0,0⟩⟩,[2])] ]⟩

theorem coherent : entry.check = true := by decide +kernel
theorem columns : bill entry.z = 0 := by decide +kernel
theorem balance : total (adjusted 2 ++ entry.poly) = 4 := by decide +kernel

theorem offer2000004 : Quote 2.000004 := by
  apply quote_ok coherent (k:=2) (by norm_num)
  rw [invoice,columns,balance]
  norm_num

theorem joint1500001 : Law 1.500001 := law_of_quote offer2000004

end
end Linnik2.Finch.Jewel

end

/- VioletGain -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def mass (u : ℝ) := ((0:ℝ)*u+2*u^2+2)/4
def mean (D : ℕ) (x : ZMod N) := 𝔼 i, mass ‖pulse N D x i‖
def Aligned (p : Fin D → Note) := ∀ i, OK (p i)
def other (p : Note) : Note := (conj p.1,p.2)

omit [NeZero D] in
lemma Aligned.flip (hp : Aligned p) : Aligned (fun i => other (p i)) := by
  intro i
  exact ⟨(Complex.norm_conj _).trans (hp i).1,(hp i).2⟩

omit [NeZero D] in
lemma pulse_bound (x : ZMod N) (i : Fin D) : ‖pulse N D x i‖ ≤ 1 := by
  rw [pulse,Complex.norm_conj]
  exact symb_bound ..

lemma mass_le {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : mass x ≤ 1 := by
  unfold mass
  nlinarith [h.1,h.2]

lemma mean_le (x : ZMod N) : mean D x ≤ 1 := expect_le univ_nonempty fun _ _ =>
  mass_le ⟨norm_nonneg _,pulse_bound ..⟩

lemma vote_abs {p : Note} (hp : OK p) (z : ℂ) : |vote p z| ≤ mass ‖z‖ := by
  have ht : |tip p z| ≤ ‖z‖ := (Complex.abs_re_le_norm _).trans_eq (by
    rw [norm_mul,Complex.norm_conj,hp.1,one_mul])
  have h₁ : 0 ≤ 0 + 4*p.2 := by linarith only [hp.2.1]
  have h₂ : 0 ≤ 2*(1-p.2^2) := by nlinarith only [hp.2.1,hp.2.2]
  have hu := mul_le_mul_of_nonneg_left ht h₁
  rw [vote,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by norm_num)
  rw [abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
  nlinarith only [hu,sq_nonneg (‖z‖-p.2)]

omit [NeZero D] in
lemma Aligned.score_le (hp : Aligned p) (x : ZMod N) : |score p x| ≤ mean D x := by
  exact (abs_expect_le _ _).trans (expect_le_expect fun i _ => vote_abs (hp i) _)

omit [NeZero D] in
lemma pulse_neg (x : ZMod N) (i : Fin D) : pulse N D (-x) i = conj (pulse N D x i) := by
  simp only [pulse,symb,neg_mul,neg_neg,char_neg,map_div₀,map_sum,map_natCast,starRingEnd_self_apply]

omit [NeZero D] in
lemma score_neg (p : Fin D → Note) (x : ZMod N) : score p (-x) = score (fun i => other (p i)) x := by
  simp only [score,pulse_neg,vote,tip,other,starRingEnd_self_apply,←map_mul,Complex.conj_re]

omit [NeZero D] in
lemma mean_neg (x : ZMod N) : mean D (-x) = mean D x := by
  simp only [mean,pulse_neg,Complex.norm_conj]

lemma Aligned.abs (hp : Aligned p) (x : ZMod N) : |score p x| ≤ 1 :=
  (hp.score_le x).trans (mean_le _)

end
end Linnik2.Finch.Violet

end

/- VioletCut -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma drop_score (hp : Aligned p) (hl : l ≤ 1) (ht : ∀ y ∈ T, l ≤ score p y) :
    Mark S T (fun _ y => -Complex.ofReal (score p y)) (-l) 1 := by
  refine ⟨zero_le_one,?_⟩
  intro t h₁ h₂
  rw [mul_one] at h₂
  let f (y : ZMod N) : ℂ := Complex.ofReal (1-t*score p y)
  have hn : 0 ≤ 1-t*l := sub_nonneg.mpr ((mul_le_of_le_one_right h₁ hl).trans h₂)
  have hs : Seal S T (fun _ y => f y) (1-t*l) := by
    refine right_seal _ f hn fun y hy => ?_
    have he : 0 ≤ 1-t*score p y :=
      sub_nonneg.mpr ((mul_le_of_le_one_right h₁ (le_of_abs_le (hp.abs y))).trans h₂)
    dsimp only [f]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ht y hy) h₁) _
  have he : 1-t*l ≤ 1+t*(-l)+t^2*1 := by nlinarith
  convert hs.le he using 1
  funext x y
  simp [f,sub_eq_add_neg]

def shifted (F : ZMod N → ℝ) (x y : ZMod N) := Complex.ofReal (F (x-y))

lemma slope (h : Mark S T (duet p q') r a)
    (hp : Aligned p) (hl : l ≤ 1) (ht : ∀ y ∈ T, l ≤ score p y) :
    Mark S T (shifted (score q')) (r-l) (2*(a+1)) := by
  rw [sub_eq_add_neg]
  convert h.add (drop_score hp hl ht) using 1
  funext x y
  simp [duet,shifted,add_comm (score p y)]

end
end Linnik2.Finch.Violet

end

/- VioletRule -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

structure Rule (J : (ZMod N → ℝ) → ℝ → Prop) : Prop where
  mono : ∀ {f r s}, J f r → r ≤ s → J f s
  const : ∀ c : ℝ, J (fun _ => c) |c|
  add : ∀ {f g r s}, J f r → J g s → J (fun x => f x + g x) (r+s)
  mul : ∀ {f g r s}, J f r → J g s → J (fun x => f x * g x) (r*s)

variable {J' : (ZMod N → ℝ) → ℝ → Prop}

omit [NeZero N] in
lemma Rule.nn (j : Rule J') (ha : 0 ≤ a) : J' (fun _ => a) a := by
  simpa only [abs_of_nonneg ha] using j.const a

omit [NeZero N] in
lemma Rule.sub (j : Rule J') (hf : J' F r) (hg : J' G s) :
    J' (fun x => F x - G x) (r+s) := by
  simpa only [neg_one_mul,←sub_eq_add_neg,abs_neg,abs_one,one_mul] using
    j.add hf (j.mul (j.const (-1)) hg)

omit [NeZero N] in
lemma Rule.pow (j : Rule J') (hf : J' F r) (n : ℕ) :
    J' (fun x => F x ^ n) (r^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact j.nn zero_le_one
  | succ n ih => simp only [pow_succ]; exact j.mul ih hf

omit [NeZero N] [Fintype I] in
lemma Rule.sum (j : Rule J') {f : I → ZMod N → ℝ} {v : I → ℝ}
    (l : Finset I) (hf : ∀ i ∈ l, J' (f i) (v i)) :
    J' (fun x => ∑ i ∈ l, f i x) (∑ i ∈ l, v i) := by
  induction l using Finset.induction_on with
  | empty => simp only [sum_empty]; exact j.nn le_rfl
  | @insert i l hi ih =>
    simp only [sum_insert hi]
    exact j.add (hf i (mem_insert_self ..)) (ih fun k hk => hf k (mem_insert_of_mem hk))

omit [NeZero N] in
lemma Rule.avg (j : Rule J') [Nonempty I] (f : I → ZMod N → ℝ) (hf : ∀ i, J' (f i) r) :
    J' (fun x => 𝔼 i, f i x) r := by
  have he := j.sum (f:=f) (v:=fun _ => r) univ (fun i _ => hf i)
  have hu := j.mul (j.nn (by positivity : 0 ≤ (Fintype.card I:ℝ)⁻¹)) he
  simp only [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity : (Fintype.card I:ℝ) ≠ 0)] at hu
  simpa only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul] using hu

def Fare (F : ZMod N → ℝ) (c : ℝ) := Orbit.Binary.Price (fun x => (F x : ℂ)) c
def Tariff (S T : Set (ZMod N)) (F : ZMod N → ℝ) (c : ℝ) := Seal S T (shifted F) c

end
end Linnik2.Finch.Violet

end

/- VioletAffine -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def affine (t x : ℝ) := (1+t*x)/(1+t)

lemma affine_one (ht : 0 ≤ t) : affine t 1 = 1 := by
  rw [affine,mul_one,div_self (by positivity)]

lemma affine_inc (ht : 0 < t) : StrictMono (affine t) := by
  intro x y h
  rw [affine,affine]
  gcongr

lemma affine_mem (ht : 0 < t) (hu : t ≤ 1) {x : ℝ} (hx : |x| ≤ 1) :
    affine t x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (by nlinarith [(abs_le.mp hx).1]) (by positivity)
  exact ((affine_inc ht).monotone (le_of_abs_le hx)).trans_eq (affine_one ht.le)

omit [NeZero N] in
lemma Rule.affine {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J') (h : J' F 1)
    (ht : 0 ≤ t) : J' (fun x => Violet.affine t (F x)) 1 := by
  have h' := j.mul (j.add (j.nn zero_le_one) (j.mul (j.nn ht) h))
    (j.nn (show 0 ≤ (1+t)⁻¹ by positivity))
  simpa only [mul_one,mul_inv_cancel₀ (by positivity : 1+t ≠ 0),Violet.affine,div_eq_mul_inv] using h'

lemma small_tariff (h : Mark S T (shifted F) r a) (ht : 0 < t)
    (hu : t*a ≤ 1) (hv : r+t*a ≤ s) :
    Tariff S T (fun x => affine t (F x)) (affine t s) := by
  have hs := (h.2 t ht.le hu).le (show 1+t*r+t^2*a ≤ 1+t*s by
    nlinarith only [mul_le_mul_of_nonneg_left hv ht.le])
  have hh := hs.scale (Complex.ofReal (1+t)⁻¹)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),←div_eq_inv_mul] at hh
  unfold Tariff
  convert hh using 1
  funext x y
  simp only [shifted,affine,Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,
    div_eq_inv_mul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one]
  rfl

lemma short_time (a : ℝ) (hr : r < s) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t*a ≤ 1 ∧ r+t*a ≤ s := by
  have hf : Tendsto (fun x : ℝ => x*a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x)
      (𝓝[>] 0) (𝓝 0)).mul_const a)
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hi : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 :=
    (ge_mem_nhds zero_lt_one : ∀ᶠ x : ℝ in 𝓝 0, x ≤ 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hu,hv,hw⟩ := (hp.and (hi.and ((hf.eventually (ge_mem_nhds zero_lt_one)).and
    (hf.eventually (ge_mem_nhds (sub_pos.mpr hr)))))).exists
  exact ⟨t,ht,hu,hv,by linarith⟩

end
end Linnik2.Finch.Violet

end

/- VioletRules -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma Fare.rule (N : ℕ) [NeZero N] : Rule (Fare (N:=N)) := by
  constructor
  · exact fun h h' => Orbit.Binary.Price.relax h h'
  · intro c
    simpa only [Fare,Complex.norm_real,Real.norm_eq_abs] using Orbit.Binary.Price.constant (X:=N) (c:ℂ)
  · intro F G r s hf hg
    simp only [Fare,Complex.ofReal_add]
    exact Orbit.Binary.Price.add hf hg
  intro F G r s hf hg
  simp only [Fare,Complex.ofReal_mul]
  exact Orbit.Binary.Price.mul hf hg

lemma Tariff.rule (S T : Set (ZMod N)) : Rule (Tariff S T) := by
  constructor
  · exact fun h h' => Seal.le h h'
  · intro c
    have h := (Finch.unit S T).scale (c:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,mul_one] at h
    unfold Tariff
    convert h using 1
    funext x y
    simp [shifted]
  · intro F G r s hf hg
    unfold Tariff
    convert Seal.add hf hg using 1
    funext x y
    simp [shifted]
  intro F G r s hf hg
  unfold Tariff
  convert Seal.times hf hg using 1
  funext x y
  simp [shifted]

lemma score_fare (hp : Aligned p) : Fare (score (N:=N) p) 1 := by
  apply (Fare.rule N).avg (f:=fun i x => vote (p i) (pulse N D x i))
  intro i
  have hu := Orbit.Binary.Price.constant (X:=N) (conj (p i).1)
  rw [Complex.norm_conj,(hp i).1] at hu
  have hh := hu.mul (Orbit.Binary.Price.symbol (ray N D (1*2^i.val))).conjugate
  have hj : Fare (fun x => tip (p i) (pulse N D x i)) 1 := by
    simpa only [Fare,pulse,tip,one_mul] using hh.real
  have h₁ : 0 ≤ 0+4*(p i).2 := by linarith only [(hp i).2.1]
  have h₂ : 0 ≤ 2*(1-(p i).2^2) := by nlinarith only [(hp i).2.1,(hp i).2.2]
  have R := Fare.rule N
  simp only [vote,div_eq_mul_inv]
  exact R.mono (R.mul (R.add (R.mul (R.nn h₁) hj) (R.nn h₂))
    (R.nn (by norm_num : (0:ℝ) ≤ 4⁻¹))) (by nlinarith only [sq_nonneg (1-(p i).2)])

end
end Linnik2.Finch.Violet

end

/- VioletNet -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

structure Grid (D : ℕ) (W : Finset (Fin D → Note)) (r s : ℝ) : Prop where
  ne : W.Nonempty
  ok : ∀ p ∈ W, Aligned p
  hit : ∀ {N : ℕ} [NeZero N] (x : ZMod N), s ≤ mean D x → ∃ p ∈ W, r < score p x

def takeNote (z : ℂ) : Note := (if z = 0 then 1 else z / (‖z‖:ℂ), ‖z‖)

lemma ok_takeNote {z : ℂ} (hz : ‖z‖ ≤ 1) : OK (takeNote z) := by
  refine ⟨?_,norm_nonneg _,hz⟩
  by_cases h : z = 0
  · simp [takeNote,h]
  simp [takeNote,h]

lemma best_vote (z : ℂ) : vote (takeNote z) z = mass ‖z‖ := by
  have hh : tip (takeNote z) z = ‖z‖ := by
    by_cases h : z = 0
    · simp [tip,h]
    have ht : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    simp only [tip,takeNote,h,↓reduceIte,map_div₀,Complex.conj_ofReal]
    rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ ht,Complex.ofReal_re]
  rw [vote,hh,mass]
  simp only [takeNote]
  ring

lemma find_grid (D : ℕ) [NeZero D] (h : r < s) :
    ∃ W, Grid D W r s := by
  let K := Metric.closedBall (0 : Fin D → ℂ) 1 ∩
    {z | s ≤ 𝔼 i, mass ‖z i‖}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_le continuous_const
    simp only [mass,Fintype.expect_eq_sum_div_card]
    fun_prop
  let E := {p : Fin D → Note // Aligned p}
  let U (p : E) := {z : Fin D → ℂ | r < 𝔼 i, vote (p.val i) (z i)}
  have hU (p : E) : IsOpen (U p) := by
    apply isOpen_lt continuous_const
    simp only [vote,tip,Fintype.expect_eq_sum_div_card]
    fun_prop
  have hball (z : Fin D → ℂ) : z ∈ Metric.closedBall (0 : Fin D → ℂ) 1 ↔ ∀ i, ‖z i‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hsub : K ⊆ ⋃ p, U p := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨fun i => takeNote (z i),
      fun i => ok_takeNote ((hball z).mp hz.1 i)⟩, ?_⟩
    change r < 𝔼 i, vote (takeNote (z i)) (z i)
    simp only [best_vote]
    exact h.trans_le hz.2
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U hU hsub
  refine ⟨insert (fun _ => takeNote 0) (S.image Subtype.val),insert_nonempty ..,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact fun _ => ok_takeNote (by simp)
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  intro N _ x hx
  obtain ⟨p,hp,hz⟩ := Set.mem_iUnion₂.mp
    (hS ⟨(hball _).mpr (pulse_bound (D:=D) x),hx⟩)
  exact ⟨p.val,mem_insert_of_mem (mem_image_of_mem _ hp),hz⟩

end
end Linnik2.Finch.Violet

end

/- VioletDial -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def arc (p : Fin D → Note) (t : ℝ) (n : ℕ) (z : ZMod N) :=
  affine t (score p z) ^ n

def dial (W : Finset (Fin D → Note)) (t : ℝ) (n : ℕ) (z : ZMod N) :=
  𝔼 p : W, (arc p.val t n z + arc p.val t n (-z)) * (1/2)

omit [NeZero D] in
lemma dial_neg (W : Finset (Fin D → Note)) (t : ℝ) (n : ℕ) (z : ZMod N) :
    dial W t n (-z) = dial W t n z := by simp only [dial,neg_neg,add_comm]

omit [NeZero D] in
lemma Rule.dial {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J') (hw : Grid D W u v)
    (h : ∀ p : Fin D → Note, Aligned p → J' (fun z => Violet.affine t (score p z)) r) (n : ℕ) :
    J' (Violet.dial W t n) (r^n) := by
  let : Nonempty W := hw.ne.to_subtype
  unfold Violet.dial
  apply j.avg
  intro p
  have hp := hw.ok p.val p.property
  have he := j.mul (j.add (j.pow (h _ hp) n) (j.pow (h _ hp.flip) n))
    (j.nn (by norm_num : (0:ℝ) ≤ 1/2))
  rw [show (r^n+r^n)*(1/2) = r^n by ring] at he
  simp only [arc,score_neg]
  exact he

lemma arc_ok (hp : Aligned p) (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) (z : ZMod N) :
    arc p t n z ∈ Set.Icc (0:ℝ) 1 := by
  have h := affine_mem ht hu (hp.abs z)
  exact ⟨pow_nonneg h.1 _,pow_le_one₀ h.1 h.2⟩

lemma dial_ok (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1) (n : ℕ) (z : ZMod N) :
    dial W t n z ∈ Set.Icc (0:ℝ) 1 := by
  let : Nonempty W := hw.ne.to_subtype
  have he (p : W) : (arc p.val t n z + arc p.val t n (-z)) * (1/2) ∈ Set.Icc (0:ℝ) 1 := by
    have h₁ := arc_ok (hw.ok p.val p.property) ht hu n z
    have h₂ := arc_ok (hw.ok p.val p.property) ht hu n (-z)
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  exact ⟨expect_nonneg fun p _ => (he p).1,expect_le univ_nonempty fun p _ => (he p).2⟩

lemma dial_fee (hw : Grid D W u v) (ht : 0 < t) (n : ℕ) :
    Fare (dial (N:=N) W t n) 1 := by
  simpa only [one_pow] using (Fare.rule N).dial hw
    (fun _ hp => (Fare.rule N).affine (score_fare hp) ht.le) n

end
end Linnik2.Finch.Violet

end

/- VioletGap -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

lemma jump {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (ha : 0 < a) :
    ∃ n : ℕ, x^n < y^n/a := by
  have hy := hx.trans_lt hxy
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hy.le)
    ((div_lt_one hy).mpr hxy)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/a))).exists
  rw [div_pow,div_lt_iff₀ (by positivity),one_div,inv_mul_eq_div] at hn
  exact ⟨n,hn⟩

lemma dial_lower (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1) (h : 0 ≤ u)
    {z : ZMod N} (hz : v ≤ mean D z) (n : ℕ) :
    affine t u ^ n / (2 * Fintype.card W) ≤ dial W t n z := by
  let : Nonempty W := hw.ne.to_subtype
  obtain ⟨p,hp,hz'⟩ := hw.hit z hz
  have h₀ : 0 ≤ affine t u := by unfold affine; positivity
  have hl := pow_le_pow_left₀ h₀ ((affine_inc ht hz').le) n
  have hc (p : W) (x : ZMod N) : 0 ≤ arc p.val t n x :=
    (arc_ok (hw.ok _ p.property) ht hu n x).1
  rw [dial,Fintype.expect_eq_sum_div_card,←div_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ (single_le_sum
    (f:=fun p : W => (arc p.val t n z + arc p.val t n (-z)) * (1/2))
    (fun p _ => mul_nonneg (add_nonneg (hc p z) (hc p (-z))) (by norm_num))
    (mem_univ (⟨p,hp⟩ : W)))) (by positivity)
  simp only [mul_one_div]
  exact div_le_div_of_nonneg_right (hl.trans (le_add_of_nonneg_right (hc ⟨p,hp⟩ _))) (by norm_num)

lemma dial_upper (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1)
    {z : ZMod N} (hz : mean D z ≤ r) (n : ℕ) :
    dial W t n z ≤ affine t r ^ n := by
  let : Nonempty W := hw.ne.to_subtype
  have he (p : W) (x : ZMod N) (hx : mean D x ≤ r) :
      arc p.val t n x ≤ affine t r ^ n := by
    have hh := hw.ok _ p.property
    exact pow_le_pow_left₀ (affine_mem ht hu (hh.abs x)).1
      ((affine_inc ht).monotone ((le_of_abs_le (hh.score_le x)).trans hx)) _
  refine expect_le univ_nonempty fun i _ => ?_
  linarith only [he i z hz,he i (-z) (by rwa [mean_neg])]

end
end Linnik2.Finch.Violet

end

/- VioletShift -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def center (w x : ℝ) := (0.468 - w * (1/4)) + x*(1/4)

lemma center_inc (w : ℝ) : StrictMono (center w) := by
  intro x y h
  unfold center
  linarith only [h]

lemma center_ok (hw : w ∈ Set.Icc (0:ℝ) 1) (hx : u ∈ Set.Icc (0:ℝ) 1) :
    center w u ∈ Set.Icc (0:ℝ) 1 := by
  unfold center
  constructor <;> linarith only [hw.1,hw.2,hx.1,hx.2]

lemma center_self (w : ℝ) : center w w = 0.468 := by unfold center; ring

omit [NeZero N] in
lemma Rule.center {J' : (ZMod N → ℝ) → ℝ → Prop} (j : Rule J')
    (hw : w ≤ 1) (h : J' F u) :
    J' (fun x => Violet.center w (F x)) (Violet.center w u) := by
  exact j.add (j.nn (by linarith : 0 ≤ 0.468-w*(1/4))) (j.mul h
    (j.nn (by norm_num : (0:ℝ) ≤ 1/4)))

def peak (W : Finset (Fin D → Note)) (t u : ℝ) (n : ℕ) :=
  affine t u ^ n / (2 * Fintype.card W)

omit [NeZero D] in
lemma peak_ok (hw : Grid D W u v) (ht : 0 < t) (hu : t ≤ 1)
    (hx : u ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    peak W t u n ∈ Set.Icc (0:ℝ) 1 := by
  let : Nonempty W := hw.ne.to_subtype
  have ha := affine_mem ht hu (show |u| ≤ 1 by rw [abs_of_nonneg hx.1]; exact hx.2)
  refine ⟨div_nonneg (pow_nonneg ha.1 _) (by positivity),?_⟩
  apply (div_le_self (pow_nonneg ha.1 _) ?_).trans (pow_le_one₀ ha.1 ha.2)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr Fintype.card_pos)

omit [NeZero D] in
lemma pick_peak (hw : Grid D W u v) (ht : 0 < t) (hr : 0 ≤ r) (hu : r < u) :
    ∃ n, affine t r ^ n < peak W t u n := by
  let : Nonempty W := hw.ne.to_subtype
  exact jump (by unfold affine; positivity) (affine_inc ht hu) (by positivity)

end
end Linnik2.Finch.Violet

end

/- VioletWindow -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

structure Window (D : ℕ) (r s : ℝ) where
  view : ∀ (N : ℕ) [NeZero N], ZMod N → ℝ
  level : ℝ
  lt : 0.468 < level
  le : level ≤ 1
  safe : ∀ {N : ℕ} [NeZero N] (x : ZMod N), view N x ∈ Set.Icc (0:ℝ) 1
  fee : ∀ (N : ℕ) [NeZero N], Fare (view N) 1
  symm : ∀ {N : ℕ} [NeZero N] (x : ZMod N), view N (-x) = view N x
  low : ∀ {N : ℕ} [NeZero N] (x : ZMod N), mean D x ≤ r → view N x ≤ 0.468
  high : ∀ {N : ℕ} [NeZero N] (x : ZMod N), s ≤ mean D x → level ≤ view N x

lemma window (D : ℕ) [NeZero D] (ht : 0 < t) (hu : t ≤ 1)
    (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1) :
    ∃ B : Window D r s, ∀ {N : ℕ} [NeZero N] (S T : Set (ZMod N)),
      (∀ p : Fin D → Note, Aligned p →
        Tariff S T (fun z => affine t (score p z)) (affine t r)) →
      Tariff S T (B.view N) 0.468 := by
  obtain ⟨u,hru,hus⟩ := exists_between hs
  obtain ⟨W,hW⟩ := find_grid D hus
  obtain ⟨n,hn⟩ := pick_peak hW ht hr hru
  let w := affine t r ^ n
  have hm := affine_mem ht hu (show |r| ≤ 1 by rw [abs_of_nonneg hr]; exact hs.le.trans hv)
  have hw : w ∈ Set.Icc (0:ℝ) 1 := ⟨pow_nonneg hm.1 _,pow_le_one₀ hm.1 hm.2⟩
  have h₁ : 0.468 < center w (peak W t u n) :=
    (center_self w).symm.trans_lt (center_inc w hn)
  have h₂ := peak_ok hW ht hu ⟨hr.trans hru.le,hus.le.trans hv⟩ n
  refine ⟨⟨fun _ _ x => center w (dial W t n x),_,h₁,(center_ok hw h₂).2,
    fun x => center_ok hw (dial_ok hW ht hu n x),?_,?_,?_,?_⟩,?_⟩
  · intro N _
    exact (Fare.rule N).mono ((Fare.rule N).center hw.2 (dial_fee hW ht n))
      (center_ok hw (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).2
  · intro N _ x
    exact congrArg (center w) (dial_neg W t n x)
  · intro N _ x hx
    exact ((center_inc w).monotone (dial_upper hW ht hu hx n)).trans_eq (center_self w)
  · intro N _ x hx
    exact (center_inc w).monotone (dial_lower hW ht hu (hr.trans hru.le) hx n)
  intro N _ S T h
  have h' := (Tariff.rule S T).center hw.2 ((Tariff.rule S T).dial hW h n)
  rw [center_self] at h'
  exact h'

end
end Linnik2.Finch.Violet

end

/- VioletShield -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note}
variable {F G : ZMod N → ℝ} {W : Finset (Fin D → Note)}

def dim (N D m : ℕ) [NeZero N] (δ : ℝ) := {x : ZMod N | Quiet D m δ x}
def spot (N : ℕ) [NeZero N] (p : Fin D → Note) (l : ℝ) := {x : ZMod N | l ≤ score p x}
def hot (N D : ℕ) [NeZero N] (h : ℝ) := {x : ZMod N | h ≤ mean D x}

def Shield (B : Window D r s) (h : ℝ) :=
  ∃ m : ℕ, ∃ δ l : ℝ, ∃ W, 0 < δ ∧ Grid D W l h ∧
    ∀ (N : ℕ) [NeZero N] [NeZero (span D N)], 2/((span D N*D:ℕ):ℝ) ≤ δ →
    ∀ p ∈ W, Tariff (dim N D m δ) (spot N p l) (B.view N) 0.468

lemma any_window (D : ℕ) [NeZero D] (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1) :
    Nonempty (Window D r s) := by
  obtain ⟨B,_⟩ := window D zero_lt_one le_rfl hr hs hv
  exact ⟨B⟩

lemma shield (D : ℕ) [NeZero D] (hr : 0 ≤ r) (hs : r < s) (hv : s ≤ 1)
    (hh : h ≤ 1) (hgap : 1.500001 < r+h) : ∃ B : Window D r s, Shield B h := by
  let c := (1.500001:ℝ)
  obtain ⟨l,hl,hL⟩ := exists_between (by unfold c; linarith : c-r < h)
  obtain ⟨W,hW⟩ := find_grid D hL
  obtain ⟨m,δ,hδ,a,ha⟩ := joint1500001
  obtain ⟨t,ht,hu,he,ht'⟩ := short_time (2*(a+1)) (by linarith : c-l < r)
  obtain ⟨B,hB⟩ := window D ht hu hr hs hv
  refine ⟨B,m*2^D,δ,l,W,hδ,hW,?_⟩
  intro N _ _ hn p hp
  apply hB
  intro q hq
  exact small_tariff (slope (ha _ _ p q (hW.ok _ hp) hq hn (fun _ hx => hx))
    (hW.ok _ hp) (hL.le.trans hh) (fun _ hy => hy)) ht he ht'

end
end Linnik2.Finch.Violet

end

/- VioletCover -/
section
namespace Linnik2.Finch.Violet
open Function Finset Real Filter Cairn
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I U : Type} [Fintype I] {S T : Set I} {K : I → I → ℂ} {q : ℝ}

def chunk (f : I → U) (a : U) (h : I → ℂ) : I → ℂ :=
  fun i => if f i = a then h i else 0

lemma chunk_le (f : I → U) (a : U) (h : I → ℂ) :
    ell (chunk f a h) ≤ ell h := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun i _ => ?_
  unfold chunk
  split
  · exact le_rfl
  simp

lemma split_hit {E : Finset U} {f : I → U} (he : ∀ i, f i ∈ E)
    (K : I → I → ℂ) (w h : I → ℂ) :
    hit K w h = ∑ a ∈ E, hit K w (chunk f a h) := by
  unfold hit
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←mul_sum]
  simp only [chunk,sum_ite_eq,ite_eq_left (he j)]

lemma cover {E : Finset U} {U₀ : U → Set I} (he : E.Nonempty)
    (hc : ∀ i ∈ T, ∃ a ∈ E, i ∈ U₀ a)
    (hb : ∀ a ∈ E, Bound S (U₀ a) K q) (hq : 0 ≤ q) :
    Bound S T K (E.card*q) := by
  have hh (i : I) : ∃ a ∈ E, i ∈ T → i ∈ U₀ a := by
    by_cases hi : i ∈ T
    · obtain ⟨a,ha,h⟩ := hc i hi
      exact ⟨a,ha,fun _ => h⟩
    obtain ⟨a,ha⟩ := he
    exact ⟨a,ha,fun ht => (hi ht).elim⟩
  choose f hf hg using hh
  intro w h hw ht
  rw [split_hit hf]
  refine (norm_sum_le _ _).trans ?_
  have ha (a : U) (he' : a ∈ E) : ‖hit K w (chunk f a h)‖ ≤ q*ell w*ell h := by
    have hh' : On (U₀ a) (chunk f a h) := by
      intro i hi
      unfold chunk at hi
      split at hi
      · subst a
        exact hg i (ht _ hi)
      exact (hi rfl).elim
    exact (hb a he' _ _ hw hh').trans (mul_le_mul_of_nonneg_left
      (chunk_le ..) (mul_nonneg hq (ell_nn _)))
  refine (sum_le_sum ha).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end
end Linnik2.Finch.Violet

end

/- HyssopInvert -/
section
namespace Linnik2.Finch.Hyssop
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span)
open Inlet Model Cubes.Full.Half
variable {D : ℕ} {F G f g : ZMod N → ℝ} {B₀ : Violet.Window D r s}

def Sym (F : ZMod N → ℝ) := ∀ x, F (-x) = F x

def raw (F f : ZMod N → ℝ) (x : ZMod N) :=
  ∑ y, ((F y:ℂ)*coeff f y)*stdAddChar (-(y*x))

def act (F f : ZMod N → ℝ) (x : ZMod N) := (raw F f x).re

lemma conjugate_coeff (f : ZMod N → ℝ) (x : ZMod N) : coeff f (-x) = conj (coeff f x) := by
  simp only [coeff,map_div₀,map_sum,map_mul,Complex.conj_ofReal,map_natCast,neg_mul,char_neg]

lemma conj_raw (hF : Sym F) (f : ZMod N → ℝ) (x : ZMod N) :
    conj (raw F f x) = raw F f x := by
  rw [raw,map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun y => ?_
  simp only [Equiv.neg_apply,hF y,conjugate_coeff,neg_mul,neg_neg,
    char_neg,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]

lemma act_cast (hF : Sym F) (f : ZMod N → ℝ) (x : ZMod N) :
    (act F f x : ℂ) = raw F f x := by
  rw [act,Complex.re_eq_add_conj,conj_raw hF]
  ring

lemma coeff_act (hF : Sym F) (f : ZMod N → ℝ) (y : ZMod N) :
    coeff (act F f) y = (F y:ℂ)*coeff f y := by
  rw [coeff]
  simp only [act_cast hF,raw,sum_mul,mul_assoc,←AddChar.map_add_eq_mul,
    neg_add_eq_sub,←sub_mul]
  rw [sum_comm]
  simp only [←mul_sum, mul_comm (y - _) _, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card,
    sub_eq_zero, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [←mul_assoc]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne N : (N:ℂ) ≠ 0)

lemma ext_coeff (h : ∀ y, coeff f y = coeff g y) : f = g := by
  funext x
  exact Complex.ofReal_injective (by rw [←Spectral.inverse,←Spectral.inverse]; simp only [h])

end
end Linnik2.Finch.Hyssop

end
