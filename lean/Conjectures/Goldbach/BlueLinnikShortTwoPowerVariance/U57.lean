import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U56
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger057 for the common LinnikFiveUnconditional environment.

/- PoppyQuadratic -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
end Linnik2.Finch.Poppy

end

/- PoppyExchangeRate -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
end Linnik2.Finch.Poppy

end

/- PoppyReceipt -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
  have hx (x : ℝ) (h : 0 ≤ x) : Saffron.charge i*x ≤ total i x ∧
      Saffron.charge i*x+Saffron.charge i*x ≤ total i x ∧
      Saffron.charge i*x+(Saffron.charge i*x+Saffron.charge i*x) ≤ total i x := by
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
end Linnik2.Finch.Poppy

end

/- PoppyAction -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
  apply Hyssop.ext_coeff
  intro x
  rw [Hyssop.coeff_act h.even,Orbit.coeff_mul,Orbit.coeff_mul,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ Orbit.ann N (wheel D)
  · rw [Hyssop.coeff_act h.even,h.fixed hy,mul_left_comm]
  rw [Orbit.vanish W (wheel D) (mt Orbit.mem_ann.mpr hy) (fun z => by simpa using hw z 1),
    zero_mul,zero_mul,mul_zero]

lemma one_apply (f : ZMod N → ℝ) : act 1 f = f := by
  apply Hyssop.ext_coeff
  intro x
  rw [Hyssop.coeff_act (Level.unit 1 N).even,Pi.one_apply,Complex.ofReal_one,one_mul]

lemma act_plus (h : Level D F) (g : Level D G) (f : ZMod N → ℝ) :
    act (F+G) f = act F f + act G f := by
  apply Hyssop.ext_coeff
  intro x
  rw [Hyssop.coeff_act (h.plus g).even,coeff_add,Hyssop.coeff_act h.even,
    Hyssop.coeff_act g.even,Pi.add_apply,Complex.ofReal_add,add_mul]

end
end Linnik2.Finch.Poppy

end

/- PoppySpectrum -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
  simp only [Hyssop.coeff_act h.even,Hyssop.coeff_act j.even,map_mul,Complex.conj_ofReal,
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
end Linnik2.Finch.Poppy

end

/- PoppyFuse -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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

lemma Level.fuse (hf : Level D F) (hg : Level D G) : Level D (Poppy.fuse D F G) :=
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
end Linnik2.Finch.Poppy

end

/- PoppyBound -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
end Linnik2.Finch.Poppy

end

/- PoppyColors -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
    Level D (Poppy.joint D F G) := by
  have k := Level.var D N
  exact ⟨fun x => by simp only [Poppy.joint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Poppy.joint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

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
end Linnik2.Finch.Poppy

end

/- PoppyCount -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
end Linnik2.Finch.Poppy

end

/- PoppyArea -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
end Linnik2.Finch.Poppy

end

/- PoppySettle -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
end Linnik2.Finch.Poppy

end

/- PoppyArmed -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
  refine h.act (b:=Saffron.charge i + 1*(Saffron.charge i + Saffron.charge i)) ?_ ?_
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
end Linnik2.Finch.Poppy

end

/- PoppyStep -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
end Linnik2.Finch.Poppy

end

/- PoppyJoint -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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
    (hs : s ≤ 1) (hu : u ≤ s) (hh : 1.500001 < s+u)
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
end Linnik2.Finch.Poppy

end

/- PoppyExact -/
section
namespace Linnik2.Finch.Poppy
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Jewel Violet Saffron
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
open Hyssop (Sym act act_sub scaled small)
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

lemma choose_window (ht : 0.468 < t) (hr : t ≤ r) (hh : 1.500001 < r+t) :
    ∃ s u, 0.468 ≤ u ∧ u ≤ s ∧ s < r ∧ u < t ∧ 1.500001 < s+u := by
  let z := min ((t-0.468)/2) ((r+t-1.500001)/4)
  have hz : 0 < z := lt_min (by linarith only [ht]) (by linarith only [hh])
  have h₁ : z ≤ (t-0.468)/2 := min_le_left _ _
  have h₂ : z ≤ (r+t-1.500001)/4 := min_le_right _ _
  exact ⟨r-z,t-z,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem exact_sector [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : 1.500001 < r+t) (he : 0 < ν) :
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
end Linnik2.Finch.Poppy

end

/- BlueFourth -/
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
def pureV : Program := fun d a => (2+0*plain d a+2*squared d a)/4

lemma pureV_mean [NeZero X] [NeZero d] (y : ZMod X) :
    pureV d (envelope d y) = Finch.Violet.mean d y := by
  simp only [pureV,plain,squared,envelope,Finch.Violet.mean,Finch.Violet.mass,Finch.Jewel.pulse,
    Complex.norm_conj,←expect_div,expect_add_distrib,←mul_expect,expect_const,
    univ_nonempty]
  ring

lemma pureV_gate [NeZero X] [NeZero d] (r t : ℝ) :
    weightAt (lowerGate pureV r t) d X = Finch.Poppy.sector d r t := by
  funext y
  rw [weightAt,lowerGate,pureV_mean,Finch.Poppy.sector]
  rfl

lemma pureV_cost (ht : 0.468 < t₁) (hr : t₁ ≤ r₁) (hs : r₁ ≤ 1) (hh : 1.500001 < r₁+t₁) :
    Pays (lowerGate pureV r₁ t₁) 2.2043 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  simp_rw [pureV_gate]
  exact Finch.Poppy.exact_sector h hv hk ht hr hs hh hν

def fourthSector (ht : 0.468 < t₁) (hr : t₁ ≤ r₁) (hs : r₁ ≤ 1) (hh : 1.500001 < r₁+t₁) :
    Label := ⟨lowerGate pureV r₁ t₁,2.2043,by norm_num,pureV_cost ht hr hs hh,by
    intro d X _ _ y
    rw [pureV_gate]
    exact Finch.Poppy.sector_nn ..⟩

end
end Linnik2.Blue

end

/- BlueBeryl -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pecan (gate)

lemma pureV_eq (v : Fin d → ℝ) : pureV d v = (1+squared d v)/2 := by
  unfold pureV
  ring

lemma pureV_switch (v : Fin d → ℝ) (r : ℝ) :
    gate ((1+r)/2) (pureV d v) = gate r (squared d v) := by
  rw [pureV_eq]
  have he : ((1+r)/2 ≤ (1+squared d v)/2) ↔ r ≤ squared d v := by
    constructor <;> intro h <;> linarith only [h]
  simp only [gate,he]

theorem square_cost {r t : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) (hs : r ≤ 1)
    (hd : 1.000002 < r+t) : Pays (lowerGate squared r t) 2.2043 := by
  have h : lowerGate squared r t = lowerGate pureV ((1+r)/2) ((1+t)/2) := by
    funext d v
    simp only [lowerGate,pureV_switch]
  rw [h]
  refine @pureV_cost ((1+r)/2) ((1+t)/2) ?_ ?_ ?_ ?_ <;> linarith only [ht,hr,hs,hd]

lemma square_window : FanCost squared 1.000002 := by
  intro r t ht hr hs hd
  exact @square_cost r t (by linarith only [ht]) hr hs hd

def squareRamp : Label :=
  pricedRamp (H:=0.500002) (R:=0.022058) square_window
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end Linnik2.Blue

end

/- BlueLathe -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

namespace Lathe

variable {x y u p z r t a b : ℝ}

structure Step (y t z : ℝ) : Prop where
  nn : 0 ≤ z
  left : y ≤ 0.5 → y*(1+t) ≤ z
  right : y ≤ 0.5 → y + (1-y)*t ≤ z
  top : 0.5 ≤ y → (1+t)/2 ≤ z

lemma step (hy : 0 ≤ y) (hv : y ≤ 1) (ht : t ≤ 1) :
    Step y t ((1-y)*climb t + y*climb (1+t)) := by
  rcases le_total t (-1) with hl|hl
  · have h : 1+t ≤ 0 := by linarith only [hl]
    have j : y+(1-y)*t ≤ y+(1-y)*(-1) := by gcongr
    rw [show climb t = 0 by
      exact max_eq_left ((min_le_right ..).trans (by linarith only [hl])),
      show climb (1+t) = 0 by exact max_eq_left ((min_le_right ..).trans h),mul_zero,mul_zero, add_zero]
    exact ⟨le_rfl,fun _ => mul_nonpos_of_nonneg_of_nonpos hy h,
      fun g => by linarith only [j,g],fun _ => by linarith only [h]⟩
  rcases le_total t 0 with h|h
  · rw [show climb t = 0 by exact max_eq_left ((min_le_right ..).trans h),
      show climb (1+t) = 1+t by
        rw [climb,min_eq_right (by linarith only [h]),max_eq_right (by linarith only [hl])],
      mul_zero,zero_add]
    exact ⟨mul_nonneg hy (by linarith only [hl]),fun _ => le_rfl,
      fun g => by nlinarith only [mul_nonneg (sub_nonneg.mpr g) (neg_nonneg.mpr h)],
      fun g => by nlinarith only
        [mul_nonneg (sub_nonneg.mpr g) (show 0 ≤ 1+t by linarith only [hl])]⟩
  rw [show climb t = t by rw [climb,min_eq_right ht,max_eq_right h],
    show climb (1+t) = 1 by
      rw [climb,min_eq_left (by linarith only [h]),max_eq_right zero_le_one],mul_one]
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hv) h) hy,
    fun g => by nlinarith only [mul_nonneg (sub_nonneg.mpr g) h], fun _ => le_of_eq (add_comm ..),
    fun g => by nlinarith only [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr ht)]⟩

lemma mixture (hy : 0 ≤ y) (hv : y ≤ 1) (ht : t ≤ 1)
    {X H R : ℝ} (hR : 0 < R) (hx : X-H = t*R) :
    Step y t (mixRamp H R X y) := by
  rw [mixRamp,(div_eq_iff hR.ne').mpr hx,show (X-(H-R))/R = 1+t by
    apply (div_eq_iff hR.ne').mpr
    linarith only [hx] ]
  exact step hy hv ht

end Lathe

end
end Linnik2.Blue

end

/- BlueLatheBasis -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

namespace Lathe

variable {x y u p z r t a b : ℝ}

structure Basis (x y u p z r : ℝ) : Prop where
  square : u = x^2
  zero : 0 ≤ x
  plain : x ≤ 0.71652
  nz : 0 ≤ y
  mean : 0 ≤ x-y
  jensen : 0 ≤ y-u
  cap : y ≤ 0.52206
  steel : 0 ≤ 3.2839-x-5*y
  first : Step y ((100000*x-67537)/4115) p
  second : Step y ((1000000*x+400000*y-860918)/61020) z
  third : Step y ((100000*x+200000*y-162755)/11595) r

lemma Basis.tangent (h : Basis x y u p z r) (t : ℝ) :
    0 ≤ u-2*t*x+t*t := by linarith only [h.square,sq_nonneg (x-t)]

lemma Basis.chord (h : Basis x y u p z r) (ha : a ≤ x) (hb : x ≤ b) :
    0 ≤ (a+b)*x-a*b-u := by
  linarith only [h.square,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

lemma Basis.low (h : Basis x y u p z r) (ha : a ≤ x) (h₀ : 0 ≤ a) :
    0 ≤ u-a*a := by rw [h.square,sq]; exact sub_nonneg.mpr (mul_self_le_mul_self h₀ ha)
lemma Basis.hi (h : Basis x y u p z r) (hb : x ≤ b) :
    0 ≤ b*b-u := by
  rw [h.square,sq]
  exact sub_nonneg.mpr (mul_self_le_mul_self h.zero hb)

def payment (y p z r : ℝ) :=
  0.54028*(y*(1.18-y)) + 0.02303*p + 0.02658*z + 0.02912*r

def want (y u : ℝ) := y^2 - 1.2*u*(y-u)

end Lathe

end
end Linnik2.Blue

end

/- BlueLatheSet -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

namespace Lathe

variable {x y u p z r t a b : ℝ}

def rayOne : Label := pricedRamp plain_window (H:=0.67537) (R:=0.04115)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def rayTwo : Label := pricedRamp joint_window (H:=0.70051) (R:=0.0339)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def rayThree : Label := pricedRamp strong_window (H:=0.72551) (R:=0.02319)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma first_step (hy : 0 ≤ y) (hu : y ≤ 1) (hx : x ≤ 0.71652) :
    Step y ((100000*x-67537)/4115) (mixRamp 0.67537 0.04115 x y) :=
  mixture hy hu (by linarith only [hx]) (by norm_num) (by ring)

lemma second_step (hy : 0 ≤ y) (hu : y ≤ 1) (hx : x ≤ 0.71652) (hs : 0 ≤ 3.2839-x-5*y) :
    Step y ((1000000*x+400000*y-860918)/61020)
      (mixRamp 0.70051 0.0339 ((2+5*x+2*y)/9) y) :=
  mixture hy hu (by linarith only [hx,hs]) (by norm_num) (by ring)

lemma third_step (hy : 0 ≤ y) (hu : y ≤ 1) (hx : x ≤ 0.71652) (hs : 0 ≤ 3.2839-x-5*y) :
    Step y ((100000*x+200000*y-162755)/11595)
      (mixRamp 0.72551 0.02319 ((2+x+2*y)/5) y) :=
  mixture hy hu (by linarith only [hx,hs]) (by norm_num) (by ring)

open Skew.Band.Mean
variable {v : Fin d → ℝ}

lemma prepared (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (ha : admissible v) :
    Basis (plain d v) (squared d v) (plain d v ^ 2)
      (rayOne.test d v) (rayTwo.test d v) (rayThree.test d v) := by
  obtain ⟨hx,hy,hz⟩ := ha
  unfold mixedFive at hz
  have h₀ : 0 ≤ plain d v := expect_nonneg (fun i _ => (hv i).1)
  have h₁ : 0 ≤ squared d v := expect_nonneg (fun _ _ => sq_nonneg _)
  have h₂ : squared d v ≤ 1 := hy.trans (by norm_num)
  have h₃ : 0 ≤ 3.2839-plain d v-5*squared d v := by linarith only [hz]
  refine ⟨rfl,h₀,hx,h₁,sub_nonneg.mpr ?_, sub_nonneg.mpr (sq_avg v),hy,h₃,
    first_step h₁ h₂ hx,second_step h₁ h₂ hx h₃,third_step h₁ h₂ hx h₃⟩
  exact expect_le_expect fun i _ => by simpa only [sq] using mul_le_of_le_one_right (hv i).1 (hv i).2

end Lathe

end
end Linnik2.Blue

end

/- BlueLathePay -/
section
namespace Linnik2.Blue.Lathe

variable {x y u p z r : ℝ}

lemma Basis.zone0 (h : Basis x y u p z r) (ha : 0 ≤ x) (hb : x ≤ 0.525)
    (hc : 0 ≤ y) (hd : y ≤ 0.5) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hc) h.mean,
    mul_nonneg (sub_nonneg.mpr hc) h.steel,
    mul_nonneg h.mean h.jensen,
    mul_nonneg (h.low ha (by norm_num)) (h.hi hb),
    mul_nonneg h.jensen h.steel,
    mul_nonneg h.jensen (h.tangent 0.525),
    h.first.nn,
    h.second.nn,
    h.third.left hd]

lemma Basis.zone1 (h : Basis x y u p z r) (ha : 0.525 ≤ x) (hb : x ≤ 0.625)
    (_hc : 0 ≤ y) (hd : y ≤ 0.5) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    h.chord ha hb,
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hd) (h.hi hb),
    mul_nonneg (sub_nonneg.mpr hd) h.jensen,
    mul_nonneg (h.low ha (by norm_num)) (h.hi hb),
    h.first.nn,
    h.second.nn,
    h.second.left hd,
    h.second.right hd,
    h.third.left hd]

lemma Basis.zone2 (h : Basis x y u p z r) (ha : 0.625 ≤ x) (hb : x ≤ 0.665)
    (hc : 0 ≤ y) (hd : y ≤ 0.5) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    mul_nonneg (sub_nonneg.mpr hc) (h.chord ha hb),
    mul_nonneg (sub_nonneg.mpr hd) h.jensen,
    mul_nonneg (h.low ha (by norm_num)) (h.hi hb),
    mul_nonneg (h.low ha (by norm_num)) h.jensen,
    h.first.nn,
    h.first.left hd,
    h.second.left hd,
    h.third.nn,
    h.third.left hd]

lemma Basis.zone3 (h : Basis x y u p z r) (ha : 0.665 ≤ x) (hb : x ≤ 0.695)
    (hc : 0 ≤ y) (hd : y ≤ 0.5) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    h.jensen,
    h.chord ha hb,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc),
    mul_nonneg (sub_nonneg.mpr ha) (h.low ha (by norm_num)),
    mul_nonneg h.mean h.jensen,
    mul_nonneg (h.low ha (by norm_num)) h.jensen,
    mul_nonneg h.jensen h.steel,
    mul_nonneg (h.chord ha hb) (h.tangent 0.71652),
    mul_nonneg h.steel (h.tangent 0.665),
    h.first.left hd,
    h.second.left hd,
    h.third.left hd]

lemma Basis.zone4 (h : Basis x y u p z r) (ha : 0.695 ≤ x) (hb : x ≤ 0.71652)
    (hc : 0 ≤ y) (hd : y ≤ 0.5) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    h.jensen,
    h.chord ha hb,
    mul_nonneg (sub_nonneg.mpr hc) (h.chord ha hb),
    mul_nonneg (sub_nonneg.mpr hd) (h.low ha (by norm_num)),
    mul_nonneg h.mean h.jensen,
    mul_nonneg (h.low ha (by norm_num)) h.jensen,
    mul_nonneg h.jensen h.steel,
    h.first.left hd,
    h.first.right hd,
    h.second.left hd,
    h.third.left hd]

lemma Basis.zone5 (h : Basis x y u p z r) (ha : 0.5 ≤ x) (hb : x ≤ 0.58)
    (hc : 0.5 ≤ y) (hd : y ≤ 0.52206) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    sub_nonneg.mpr hd,
    h.chord ha hb,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hd) (h.low ha (by norm_num)),
    mul_nonneg h.mean (h.hi hb),
    mul_nonneg h.mean h.jensen,
    mul_nonneg (h.low ha (by norm_num)) (h.chord ha hb),
    h.first.nn,
    h.second.nn,
    h.third.top hc]

lemma Basis.zone6 (h : Basis x y u p z r) (ha : 0.58 ≤ x) (hb : x ≤ 0.63422)
    (hc : 0.5 ≤ y) (hd : y ≤ 0.52206) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    sub_nonneg.mpr hd,
    h.chord ha hb,
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hd) h.jensen,
    mul_nonneg (h.low ha (by norm_num)) (h.hi hb),
    h.first.nn,
    h.second.nn,
    h.second.top hc,
    h.third.top hc]

lemma Basis.zone7 (h : Basis x y u p z r) (ha : 0.63422 ≤ x) (hb : x ≤ 0.67537)
    (hc : 0.5 ≤ y) (hd : y ≤ 0.52206) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    h.chord ha hb,
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd),
    mul_nonneg (sub_nonneg.mpr hd) h.jensen,
    mul_nonneg (h.low ha (by norm_num)) (h.hi hb),
    mul_nonneg (h.low ha (by norm_num)) h.jensen,
    h.first.nn,
    h.first.top hc,
    h.second.top hc,
    h.third.top hc]

lemma Basis.zone8 (h : Basis x y u p z r) (ha : 0.67537 ≤ x) (hb : x ≤ 0.71652)
    (hc : 0.5 ≤ y) (_hd : y ≤ 0.52206) : want y u ≤ payment y p z r := by
  unfold want payment
  linarith only [
    h.hi hb,
    h.chord ha hb,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr ha) (h.hi hb),
    mul_nonneg (sub_nonneg.mpr hc) h.steel,
    mul_nonneg h.mean h.jensen,
    mul_nonneg (h.low ha (by norm_num)) (h.hi hb),
    mul_nonneg h.jensen h.steel,
    mul_nonneg h.steel (h.tangent 0.71652),
    h.first.top hc,
    h.second.top hc,
    h.third.top hc]

theorem Basis.settle (h : Basis x y u p z r) : want y u ≤ payment y p z r := by
  rcases le_total y 0.5 with hv|hv
  · rcases le_total x 0.525 with hx|ha
    · exact h.zone0 h.zero hx h.nz hv
    rcases le_total x 0.625 with hx|hb
    · exact h.zone1 ha hx h.nz hv
    rcases le_total x 0.665 with hx|hc
    · exact h.zone2 hb hx h.nz hv
    rcases le_total x 0.695 with hx|hd
    · exact h.zone3 hc hx h.nz hv
    exact h.zone4 hd h.plain h.nz hv
  rcases le_total x 0.58 with hx|ha
  · exact h.zone5 (hv.trans (sub_nonneg.mp h.mean)) hx hv h.cap
  rcases le_total x 0.63422 with hx|hb
  · exact h.zone6 ha hx hv h.cap
  rcases le_total x 0.67537 with hx|hc
  · exact h.zone7 hb hx hv h.cap
  exact h.zone8 hc h.plain hv h.cap

end Linnik2.Blue.Lathe

end

/- BlueLatheTag -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

namespace Lathe
open Skew.Band.Mean
variable {v : Fin d → ℝ} {s z : (ZMod w)ˣ → ℝ}
variable {b : (ZMod w)ˣ} [NeZero w]

def labels : Fin 4 → Label := ![rebate,rayOne,rayTwo,rayThree]

def amounts (d : ℕ) (z : (ZMod w)ˣ → ℝ) (i : Fin 4) (b : (ZMod w)ˣ) :=
  ![0.54028*rowWeight d b + z b, 0.02303*rowWeight d b,
    0.02658*rowWeight d b,0.02912*rowWeight d b] i

lemma amounts_nn (hz : ∀ b, 0 ≤ z b) (i : Fin 4) (b : (ZMod w)ˣ) :
    0 ≤ amounts d z i b := by
  have h := row_nonneg d b
  have := hz b
  fin_cases i <;> simp [amounts] <;> positivity

lemma amounts_at (d : ℕ) (z : (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) :
    (∑ i, amounts d z i b * (labels i).price) =
      0.8643411442*rowWeight d b + 1.27859*z b := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (0.54028*rowWeight d b + z b)*1.27859 +
    (0.02303*rowWeight d b*2.2043 +
    (0.02658*rowWeight d b*2.2043 +
    0.02912*rowWeight d b*2.2043)) = _
  ring

def demand (v : Fin d → ℝ) := want (squared d v) (plain d v ^ 2)

lemma settle (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (ha : admissible v) :
    demand v ≤ payment (squared d v) (rayOne.test d v) (rayTwo.test d v) (rayThree.test d v) :=
  (prepared hv ha).settle

def budget (v : Fin d → ℝ) (z : (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) :=
  rowWeight d b*demand v + z b*tax d v

lemma budget_le (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (ha : admissible v)
    (z : (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) :
    budget v z b ≤ quoteAt labels (amounts d z) v b := by
  unfold budget
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (settle hv ha) (row_nonneg d b)) _).trans ?_
  unfold quoteAt
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change _ ≤ (0.54028*rowWeight d b + z b)*tax d v +
    (0.02303*rowWeight d b*rayOne.test d v +
    (0.02658*rowWeight d b*rayTwo.test d v +
    0.02912*rowWeight d b*rayThree.test d v))
  unfold tax payment
  apply le_of_eq
  ring

end Lathe

end
end Linnik2.Blue

end

/- BlueLathePlan -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

namespace Lathe
open Skew.Band.Mean
variable {v : Fin d → ℝ} {s z : (ZMod w)ˣ → ℝ}
variable {b : (ZMod w)ˣ} [NeZero w]

def Sufficient (d : ℕ) (z : (ZMod w)ˣ → ℝ) :=
  ∀ (v : Fin d → ℝ) (g : (ZMod w)ˣ → ℝ), (∀ i, v i ∈ Set.Icc (0:ℝ) 1) →
    admissible v → PathRule v → (∀ b, 0 ≤ g b) →
      board w v g ≤ 𝔼 b, budget v z b * g b ^ 2

lemma Sufficient.column (h : Sufficient d z) : Column labels d w (amounts d z) := by
  intro v g hv ha hp hg
  refine (h v g hv ha hp hg).trans (expect_le_expect fun b _ => ?_)
  exact mul_le_mul_of_nonneg_right (budget_le hv ha z b) (sq_nonneg _)

lemma offer (h : ∀ v : Fin d → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) 1) →
    admissible v → PathRule v → ∃ s : (ZMod w)ˣ → ℝ, (∀ b, 0 < s b) ∧
      ∀ b, degree v s b ≤ budget v z b * s b) : Sufficient d z := by
  intro v g hv ha hp _
  obtain ⟨s,hs,hb⟩ := h v hv ha hp
  exact schur (fun i => (hv i).1) hs hb g

lemma combine (h : (𝔼 b, z b) ≤ 0.008335*board w (1 : Fin d → ℝ) 1 + ε/2) (he : 0 < ε) :
    (𝔼 b, ∑ i, amounts d z i b*(labels i).price) ≤
      0.87499819185*board w (1 : Fin d → ℝ) 1 + ε := by
  simp only [amounts_at,expect_add_distrib,←mul_expect,rows_total]
  linarith only [h,he]

def Room :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∃ z : (ZMod (rack q))ˣ → ℝ,
    (∀ b, 0 ≤ z b) ∧
    (𝔼 b, z b) ≤ 0.008335*board (rack q) (1 : Fin q.factorial → ℝ) 1 + ε ∧
    Sufficient q.factorial z

theorem Room.finite (h : Room) : FiniteStep 0.87499819185 := by
  intro ε he
  refine ⟨Fin 4,inferInstance,labels,?_⟩
  filter_upwards [h (ε/2) (by positivity)] with q hq
  obtain ⟨z,hz,hb,hf⟩ := hq
  exact Column.toCost (Sufficient.column hf) (amounts_nn hz) (combine hb he)

theorem Room.done (h : Room) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S :=
  h.finite.done (by norm_num) (by norm_num)

end Lathe

end
end Linnik2.Blue

end

/- KilnBase -/
section
/-! The linear change of weights for the unequal residue problem at odd modulus 15. -/
namespace Linnik2.Kiln
open GBLin.Pressure Finset
noncomputable section

def poly (a b c d : ℝ) : ℕ → ℝ
  | 0 => a^2 - d^2
  | 1 => a*b - d^2
  | 2 => a*c - d^2
  | 3 => a*d - d^2
  | 4 => b^2 - d^2
  | 5 => b*c - d^2
  | 6 => b*d - d^2
  | 7 => c^2 - d^2
  | 8 => c*d - d^2
  | _ => 0

def form (H : List (List ℤ)) (a b c d : ℝ) :=
  ∑ i ∈ range 9, ∑ j ∈ range 9,
    (mat H i j : ℝ) * poly a b c d i * poly a b c d j

theorem form_nn (H : List (List ℤ)) (hs : symOK 9 H = true) (hp : bpsd 9 1 H = true)
    (a b c d : ℝ) : 0 ≤ form H a b c d :=
  bpsd_sound 9 1 H (by decide) hs hp (poly a b c d)

end
end Linnik2.Kiln

end

/- KilnGram0 -/
section
/-! The linear change of weights for the unequal residue problem at odd modulus 15. -/
namespace Linnik2.Kiln
open GBLin.Pressure Finset
noncomputable section

def matrix0 : List (List ℤ) := [
  [25660026, -17306222, -2807305, -13079926, 9674746, 7358677, -11636820, 8906420, -11193568],
  [-17306222, 31852780, -1723753, -3673028, -11088254, -8152616, 1340036, -1633884, 14933728],
  [-2807305, -1723753, 30250536, -1109982, 7029049, -12657711, -4596668, -405046, -10447856],
  [-13079926, -3673028, -1109982, 28729588, -7204307, 1137198, 9015678, -9539940, 2980374],
  [9674746, -11088254, 7029049, -7204307, 19358966, -700450, -16881964, 5883996, -11418370],
  [7358677, -8152616, -12657711, 1137198, -700450, 20494132, -10513170, -2977480, -7370326],
  [-11636820, 1340036, -4596668, 9015678, -16881964, -10513170, 35040192, -4988696, 15661148],
  [8906420, -1633884, -405046, -9539940, 5883996, -2977480, -4988696, 18632514, -11462760],
  [-11193568, 14933728, -10447856, 2980374, -11418370, -7370326, 15661148, -11462760, 37235000] ]

theorem cert0 : symOK 9 matrix0 = true ∧ bpsd 9 1 matrix0 = true := by
  decide +kernel

def part0 (a b c d : ℝ) : ℝ :=
  25660026*a^4 - 34612444*a^3*b - 5614610*a^3*c - 26159852*a^3*d + 51202272*a^2*b^2 + 11269848*a^2*b*c - 30619696*a^2*b*d + 48063376*a^2*c^2 - 24607100*a^2*c*d + 37577532*a^2*d^2 - 22176508*a*b^3 - 2247134*a*b^2*c - 11728542*a*b^2*d - 28583190*a*b*c^2 + 22948516*a*b*c*d + 8933782*a*b*d^2 - 810092*a*c^3 - 39975592*a*c^2*d - 1101780*a*c*d^2 - 14511310*a*d^3 + 19358966*b^4 - 1400900*b^3*c - 33763928*b^3*d + 32262124*b^2*c^2 - 43863080*b^2*c*d + 45733368*b^2*d^2 - 5954960*b*c^3 - 24718044*b*c^2*d + 58085788*b*c*d^2 - 24879472*b*d^3 + 18632514*c^4 - 22925520*c^3*d + 32404752*c^2*d^2 - 37834740*c*d^3 + 25955630*d^4

theorem eval0 (a b c d : ℝ) : form matrix0 a b c d = part0 a b c d := by
  simp only [form,sum_range_succ,sum_range_zero,zero_add]
  change ((25660026) * (a^2 - d^2) * (a^2 - d^2) + (-17306222) * (a^2 - d^2) * (a*b - d^2) + (-2807305) * (a^2 - d^2) * (a*c - d^2) + (-13079926) * (a^2 - d^2) * (a*d - d^2) + (9674746) * (a^2 - d^2) * (b^2 - d^2) + (7358677) * (a^2 - d^2) * (b*c - d^2) + (-11636820) * (a^2 - d^2) * (b*d - d^2) + (8906420) * (a^2 - d^2) * (c^2 - d^2) + (-11193568) * (a^2 - d^2) * (c*d - d^2)) +
    ((-17306222) * (a*b - d^2) * (a^2 - d^2) + (31852780) * (a*b - d^2) * (a*b - d^2) + (-1723753) * (a*b - d^2) * (a*c - d^2) + (-3673028) * (a*b - d^2) * (a*d - d^2) + (-11088254) * (a*b - d^2) * (b^2 - d^2) + (-8152616) * (a*b - d^2) * (b*c - d^2) + (1340036) * (a*b - d^2) * (b*d - d^2) + (-1633884) * (a*b - d^2) * (c^2 - d^2) + (14933728) * (a*b - d^2) * (c*d - d^2)) +
    ((-2807305) * (a*c - d^2) * (a^2 - d^2) + (-1723753) * (a*c - d^2) * (a*b - d^2) + (30250536) * (a*c - d^2) * (a*c - d^2) + (-1109982) * (a*c - d^2) * (a*d - d^2) + (7029049) * (a*c - d^2) * (b^2 - d^2) + (-12657711) * (a*c - d^2) * (b*c - d^2) + (-4596668) * (a*c - d^2) * (b*d - d^2) + (-405046) * (a*c - d^2) * (c^2 - d^2) + (-10447856) * (a*c - d^2) * (c*d - d^2)) +
    ((-13079926) * (a*d - d^2) * (a^2 - d^2) + (-3673028) * (a*d - d^2) * (a*b - d^2) + (-1109982) * (a*d - d^2) * (a*c - d^2) + (28729588) * (a*d - d^2) * (a*d - d^2) + (-7204307) * (a*d - d^2) * (b^2 - d^2) + (1137198) * (a*d - d^2) * (b*c - d^2) + (9015678) * (a*d - d^2) * (b*d - d^2) + (-9539940) * (a*d - d^2) * (c^2 - d^2) + (2980374) * (a*d - d^2) * (c*d - d^2)) +
    ((9674746) * (b^2 - d^2) * (a^2 - d^2) + (-11088254) * (b^2 - d^2) * (a*b - d^2) + (7029049) * (b^2 - d^2) * (a*c - d^2) + (-7204307) * (b^2 - d^2) * (a*d - d^2) + (19358966) * (b^2 - d^2) * (b^2 - d^2) + (-700450) * (b^2 - d^2) * (b*c - d^2) + (-16881964) * (b^2 - d^2) * (b*d - d^2) + (5883996) * (b^2 - d^2) * (c^2 - d^2) + (-11418370) * (b^2 - d^2) * (c*d - d^2)) +
    ((7358677) * (b*c - d^2) * (a^2 - d^2) + (-8152616) * (b*c - d^2) * (a*b - d^2) + (-12657711) * (b*c - d^2) * (a*c - d^2) + (1137198) * (b*c - d^2) * (a*d - d^2) + (-700450) * (b*c - d^2) * (b^2 - d^2) + (20494132) * (b*c - d^2) * (b*c - d^2) + (-10513170) * (b*c - d^2) * (b*d - d^2) + (-2977480) * (b*c - d^2) * (c^2 - d^2) + (-7370326) * (b*c - d^2) * (c*d - d^2)) +
    ((-11636820) * (b*d - d^2) * (a^2 - d^2) + (1340036) * (b*d - d^2) * (a*b - d^2) + (-4596668) * (b*d - d^2) * (a*c - d^2) + (9015678) * (b*d - d^2) * (a*d - d^2) + (-16881964) * (b*d - d^2) * (b^2 - d^2) + (-10513170) * (b*d - d^2) * (b*c - d^2) + (35040192) * (b*d - d^2) * (b*d - d^2) + (-4988696) * (b*d - d^2) * (c^2 - d^2) + (15661148) * (b*d - d^2) * (c*d - d^2)) +
    ((8906420) * (c^2 - d^2) * (a^2 - d^2) + (-1633884) * (c^2 - d^2) * (a*b - d^2) + (-405046) * (c^2 - d^2) * (a*c - d^2) + (-9539940) * (c^2 - d^2) * (a*d - d^2) + (5883996) * (c^2 - d^2) * (b^2 - d^2) + (-2977480) * (c^2 - d^2) * (b*c - d^2) + (-4988696) * (c^2 - d^2) * (b*d - d^2) + (18632514) * (c^2 - d^2) * (c^2 - d^2) + (-11462760) * (c^2 - d^2) * (c*d - d^2)) +
    ((-11193568) * (c*d - d^2) * (a^2 - d^2) + (14933728) * (c*d - d^2) * (a*b - d^2) + (-10447856) * (c*d - d^2) * (a*c - d^2) + (2980374) * (c*d - d^2) * (a*d - d^2) + (-11418370) * (c*d - d^2) * (b^2 - d^2) + (-7370326) * (c*d - d^2) * (b*c - d^2) + (15661148) * (c*d - d^2) * (b*d - d^2) + (-11462760) * (c*d - d^2) * (c^2 - d^2) + (37235000) * (c*d - d^2) * (c*d - d^2)) = _
  unfold part0
  ring

theorem bound0 (a b c d : ℝ) : 0 ≤ part0 a b c d :=
  (form_nn _ cert0.1 cert0.2 a b c d).trans_eq (eval0 a b c d)

end
end Linnik2.Kiln

end

/- KilnGram1 -/
section
/-! The linear change of weights for the unequal residue problem at odd modulus 15. -/
namespace Linnik2.Kiln
open GBLin.Pressure Finset
noncomputable section

def matrix1 : List (List ℤ) := [
  [9236828, 1075550, -1993734, -7135352, -946088, 3091832, -5914728, 750746, 4337014],
  [1075550, 21981396, 5047340, -198678, -6362126, 451666, -19665444, -972846, 4369810],
  [-1993734, 5047340, 21732082, 3362818, -3218930, -6052764, -4829864, -9179350, -3772640],
  [-7135352, -198678, 3362818, 28822394, -8548060, -1688606, 3030800, -5334286, 3847116],
  [-946088, -6362126, -3218930, -8548060, 12791016, -1631631, -739892, 5882928, -4460566],
  [3091832, 451666, -6052764, -1688606, -1631631, 14663332, -12012134, -1150203, 2529768],
  [-5914728, -19665444, -4829864, 3030800, -739892, -12012134, 39299638, 368356, -5418646],
  [750746, -972846, -9179350, -5334286, 5882928, -1150203, 368356, 17619788, -6132946],
  [4337014, 4369810, -3772640, 3847116, -4460566, 2529768, -5418646, -6132946, 21427602] ]

theorem cert1 : symOK 9 matrix1 = true ∧ bpsd 9 1 matrix1 = true := by
  decide +kernel

def part1 (a b c d : ℝ) : ℝ :=
  9236828*a^4 + 2151100*a^3*b - 3987468*a^3*c - 14270704*a^3*d + 20089220*a^2*b^2 + 16278344*a^2*b*c - 12226812*a^2*b*d + 23233574*a^2*c^2 + 15399664*a^2*c*d + 23818258*a^2*d^2 - 12724252*a*b^3 - 5534528*a*b^2*c - 56427008*a*b^2*d - 14051220*a*b*c^2 - 4297320*a*b*c*d - 5391736*a*b*d^2 - 18358700*a*c^3 - 18213852*a*c^2*d + 5504316*a*c*d^2 - 32316292*a*d^3 + 12791016*b^4 - 3263262*b^3*c - 1479784*b^3*d + 26429188*b^2*c^2 - 32945400*b^2*c*d + 53766336*b^2*d^2 - 2300406*b*c^3 + 5796248*b*c^2*d - 7239812*b*c*d^2 + 11763828*b*d^3 + 17619788*c^4 - 12265892*c^3*d + 17723228*c^2*d^2 - 33453024*c*d^3 + 29146536*d^4

theorem eval1 (a b c d : ℝ) : form matrix1 a b c d = part1 a b c d := by
  simp only [form,sum_range_succ,sum_range_zero,zero_add]
  change ((9236828) * (a^2 - d^2) * (a^2 - d^2) + (1075550) * (a^2 - d^2) * (a*b - d^2) + (-1993734) * (a^2 - d^2) * (a*c - d^2) + (-7135352) * (a^2 - d^2) * (a*d - d^2) + (-946088) * (a^2 - d^2) * (b^2 - d^2) + (3091832) * (a^2 - d^2) * (b*c - d^2) + (-5914728) * (a^2 - d^2) * (b*d - d^2) + (750746) * (a^2 - d^2) * (c^2 - d^2) + (4337014) * (a^2 - d^2) * (c*d - d^2)) +
    ((1075550) * (a*b - d^2) * (a^2 - d^2) + (21981396) * (a*b - d^2) * (a*b - d^2) + (5047340) * (a*b - d^2) * (a*c - d^2) + (-198678) * (a*b - d^2) * (a*d - d^2) + (-6362126) * (a*b - d^2) * (b^2 - d^2) + (451666) * (a*b - d^2) * (b*c - d^2) + (-19665444) * (a*b - d^2) * (b*d - d^2) + (-972846) * (a*b - d^2) * (c^2 - d^2) + (4369810) * (a*b - d^2) * (c*d - d^2)) +
    ((-1993734) * (a*c - d^2) * (a^2 - d^2) + (5047340) * (a*c - d^2) * (a*b - d^2) + (21732082) * (a*c - d^2) * (a*c - d^2) + (3362818) * (a*c - d^2) * (a*d - d^2) + (-3218930) * (a*c - d^2) * (b^2 - d^2) + (-6052764) * (a*c - d^2) * (b*c - d^2) + (-4829864) * (a*c - d^2) * (b*d - d^2) + (-9179350) * (a*c - d^2) * (c^2 - d^2) + (-3772640) * (a*c - d^2) * (c*d - d^2)) +
    ((-7135352) * (a*d - d^2) * (a^2 - d^2) + (-198678) * (a*d - d^2) * (a*b - d^2) + (3362818) * (a*d - d^2) * (a*c - d^2) + (28822394) * (a*d - d^2) * (a*d - d^2) + (-8548060) * (a*d - d^2) * (b^2 - d^2) + (-1688606) * (a*d - d^2) * (b*c - d^2) + (3030800) * (a*d - d^2) * (b*d - d^2) + (-5334286) * (a*d - d^2) * (c^2 - d^2) + (3847116) * (a*d - d^2) * (c*d - d^2)) +
    ((-946088) * (b^2 - d^2) * (a^2 - d^2) + (-6362126) * (b^2 - d^2) * (a*b - d^2) + (-3218930) * (b^2 - d^2) * (a*c - d^2) + (-8548060) * (b^2 - d^2) * (a*d - d^2) + (12791016) * (b^2 - d^2) * (b^2 - d^2) + (-1631631) * (b^2 - d^2) * (b*c - d^2) + (-739892) * (b^2 - d^2) * (b*d - d^2) + (5882928) * (b^2 - d^2) * (c^2 - d^2) + (-4460566) * (b^2 - d^2) * (c*d - d^2)) +
    ((3091832) * (b*c - d^2) * (a^2 - d^2) + (451666) * (b*c - d^2) * (a*b - d^2) + (-6052764) * (b*c - d^2) * (a*c - d^2) + (-1688606) * (b*c - d^2) * (a*d - d^2) + (-1631631) * (b*c - d^2) * (b^2 - d^2) + (14663332) * (b*c - d^2) * (b*c - d^2) + (-12012134) * (b*c - d^2) * (b*d - d^2) + (-1150203) * (b*c - d^2) * (c^2 - d^2) + (2529768) * (b*c - d^2) * (c*d - d^2)) +
    ((-5914728) * (b*d - d^2) * (a^2 - d^2) + (-19665444) * (b*d - d^2) * (a*b - d^2) + (-4829864) * (b*d - d^2) * (a*c - d^2) + (3030800) * (b*d - d^2) * (a*d - d^2) + (-739892) * (b*d - d^2) * (b^2 - d^2) + (-12012134) * (b*d - d^2) * (b*c - d^2) + (39299638) * (b*d - d^2) * (b*d - d^2) + (368356) * (b*d - d^2) * (c^2 - d^2) + (-5418646) * (b*d - d^2) * (c*d - d^2)) +
    ((750746) * (c^2 - d^2) * (a^2 - d^2) + (-972846) * (c^2 - d^2) * (a*b - d^2) + (-9179350) * (c^2 - d^2) * (a*c - d^2) + (-5334286) * (c^2 - d^2) * (a*d - d^2) + (5882928) * (c^2 - d^2) * (b^2 - d^2) + (-1150203) * (c^2 - d^2) * (b*c - d^2) + (368356) * (c^2 - d^2) * (b*d - d^2) + (17619788) * (c^2 - d^2) * (c^2 - d^2) + (-6132946) * (c^2 - d^2) * (c*d - d^2)) +
    ((4337014) * (c*d - d^2) * (a^2 - d^2) + (4369810) * (c*d - d^2) * (a*b - d^2) + (-3772640) * (c*d - d^2) * (a*c - d^2) + (3847116) * (c*d - d^2) * (a*d - d^2) + (-4460566) * (c*d - d^2) * (b^2 - d^2) + (2529768) * (c*d - d^2) * (b*c - d^2) + (-5418646) * (c*d - d^2) * (b*d - d^2) + (-6132946) * (c*d - d^2) * (c^2 - d^2) + (21427602) * (c*d - d^2) * (c*d - d^2)) = _
  unfold part1
  ring

theorem bound1 (a b c d : ℝ) : 0 ≤ part1 a b c d :=
  (form_nn _ cert1.1 cert1.2 a b c d).trans_eq (eval1 a b c d)

end
end Linnik2.Kiln

end

/- KilnGram2 -/
section
/-! The linear change of weights for the unequal residue problem at odd modulus 15. -/
namespace Linnik2.Kiln
open GBLin.Pressure Finset
noncomputable section

def matrix2 : List (List ℤ) := [
  [16190420, -5528502, 10844482, -7161588, 4316164, -7049230, -5425404, 3780736, -6942258],
  [-5528502, 22746034, -1307002, 1035092, -8980918, -4735562, -4841488, -3522422, 1350122],
  [10844482, -1307002, 31230816, -10636450, 6007680, -13242748, -9407640, 2200584, -12643758],
  [-7161588, 1035092, -10636450, 24617532, -5079302, -445382, 4530828, -2236986, 3209678],
  [4316164, -8980918, 6007680, -5079302, 16084392, -1428894, -11331094, 3477228, -3970470],
  [-7049230, -4735562, -13242748, -445382, -1428894, 20213466, -2223966, -3727558, 6261704],
  [-5425404, -4841488, -9407640, 4530828, -11331094, -2223966, 26595448, 27440, 6222528],
  [3780736, -3522422, 2200584, -2236986, 3477228, -3727558, 27440, 15052842, -9346522],
  [-6942258, 1350122, -12643758, 3209678, -3970470, 6261704, 6222528, -9346522, 18813536] ]

theorem cert2 : symOK 9 matrix2 = true ∧ bpsd 9 1 matrix2 = true := by
  decide +kernel

def part2 (a b c d : ℝ) : ℝ :=
  16190420*a^4 - 11057004*a^3*b + 21688964*a^3*c - 14323176*a^3*d + 31378362*a^2*b^2 - 16712464*a^2*b*c - 8780624*a^2*b*d + 38792288*a^2*c^2 - 35157416*a^2*c*d + 18567892*a^2*d^2 - 17961836*a*b^3 + 2544236*a*b^2*c - 19841580*a*b^2*d - 33530340*a*b*c^2 - 17005800*a*b*c*d + 16630948*a*b*d^2 + 4401168*a*c^3 - 29761488*a*c^2*d + 327428*a*c*d^2 - 15666844*a*d^3 + 16084392*b^4 - 2857788*b^3*c - 22662188*b^3*d + 27167922*b^2*c^2 - 12388872*b^2*c*d + 28405876*b^2*d^2 - 7455116*b*c^3 + 12578288*b*c^2*d + 25201396*b*c*d^2 - 8293304*b*d^3 + 15052842*c^4 - 18693044*c^3*d + 7402852*c^2*d^2 - 5909120*c*d^3 + 15642730*d^4

theorem eval2 (a b c d : ℝ) : form matrix2 a b c d = part2 a b c d := by
  simp only [form,sum_range_succ,sum_range_zero,zero_add]
  change ((16190420) * (a^2 - d^2) * (a^2 - d^2) + (-5528502) * (a^2 - d^2) * (a*b - d^2) + (10844482) * (a^2 - d^2) * (a*c - d^2) + (-7161588) * (a^2 - d^2) * (a*d - d^2) + (4316164) * (a^2 - d^2) * (b^2 - d^2) + (-7049230) * (a^2 - d^2) * (b*c - d^2) + (-5425404) * (a^2 - d^2) * (b*d - d^2) + (3780736) * (a^2 - d^2) * (c^2 - d^2) + (-6942258) * (a^2 - d^2) * (c*d - d^2)) +
    ((-5528502) * (a*b - d^2) * (a^2 - d^2) + (22746034) * (a*b - d^2) * (a*b - d^2) + (-1307002) * (a*b - d^2) * (a*c - d^2) + (1035092) * (a*b - d^2) * (a*d - d^2) + (-8980918) * (a*b - d^2) * (b^2 - d^2) + (-4735562) * (a*b - d^2) * (b*c - d^2) + (-4841488) * (a*b - d^2) * (b*d - d^2) + (-3522422) * (a*b - d^2) * (c^2 - d^2) + (1350122) * (a*b - d^2) * (c*d - d^2)) +
    ((10844482) * (a*c - d^2) * (a^2 - d^2) + (-1307002) * (a*c - d^2) * (a*b - d^2) + (31230816) * (a*c - d^2) * (a*c - d^2) + (-10636450) * (a*c - d^2) * (a*d - d^2) + (6007680) * (a*c - d^2) * (b^2 - d^2) + (-13242748) * (a*c - d^2) * (b*c - d^2) + (-9407640) * (a*c - d^2) * (b*d - d^2) + (2200584) * (a*c - d^2) * (c^2 - d^2) + (-12643758) * (a*c - d^2) * (c*d - d^2)) +
    ((-7161588) * (a*d - d^2) * (a^2 - d^2) + (1035092) * (a*d - d^2) * (a*b - d^2) + (-10636450) * (a*d - d^2) * (a*c - d^2) + (24617532) * (a*d - d^2) * (a*d - d^2) + (-5079302) * (a*d - d^2) * (b^2 - d^2) + (-445382) * (a*d - d^2) * (b*c - d^2) + (4530828) * (a*d - d^2) * (b*d - d^2) + (-2236986) * (a*d - d^2) * (c^2 - d^2) + (3209678) * (a*d - d^2) * (c*d - d^2)) +
    ((4316164) * (b^2 - d^2) * (a^2 - d^2) + (-8980918) * (b^2 - d^2) * (a*b - d^2) + (6007680) * (b^2 - d^2) * (a*c - d^2) + (-5079302) * (b^2 - d^2) * (a*d - d^2) + (16084392) * (b^2 - d^2) * (b^2 - d^2) + (-1428894) * (b^2 - d^2) * (b*c - d^2) + (-11331094) * (b^2 - d^2) * (b*d - d^2) + (3477228) * (b^2 - d^2) * (c^2 - d^2) + (-3970470) * (b^2 - d^2) * (c*d - d^2)) +
    ((-7049230) * (b*c - d^2) * (a^2 - d^2) + (-4735562) * (b*c - d^2) * (a*b - d^2) + (-13242748) * (b*c - d^2) * (a*c - d^2) + (-445382) * (b*c - d^2) * (a*d - d^2) + (-1428894) * (b*c - d^2) * (b^2 - d^2) + (20213466) * (b*c - d^2) * (b*c - d^2) + (-2223966) * (b*c - d^2) * (b*d - d^2) + (-3727558) * (b*c - d^2) * (c^2 - d^2) + (6261704) * (b*c - d^2) * (c*d - d^2)) +
    ((-5425404) * (b*d - d^2) * (a^2 - d^2) + (-4841488) * (b*d - d^2) * (a*b - d^2) + (-9407640) * (b*d - d^2) * (a*c - d^2) + (4530828) * (b*d - d^2) * (a*d - d^2) + (-11331094) * (b*d - d^2) * (b^2 - d^2) + (-2223966) * (b*d - d^2) * (b*c - d^2) + (26595448) * (b*d - d^2) * (b*d - d^2) + (27440) * (b*d - d^2) * (c^2 - d^2) + (6222528) * (b*d - d^2) * (c*d - d^2)) +
    ((3780736) * (c^2 - d^2) * (a^2 - d^2) + (-3522422) * (c^2 - d^2) * (a*b - d^2) + (2200584) * (c^2 - d^2) * (a*c - d^2) + (-2236986) * (c^2 - d^2) * (a*d - d^2) + (3477228) * (c^2 - d^2) * (b^2 - d^2) + (-3727558) * (c^2 - d^2) * (b*c - d^2) + (27440) * (c^2 - d^2) * (b*d - d^2) + (15052842) * (c^2 - d^2) * (c^2 - d^2) + (-9346522) * (c^2 - d^2) * (c*d - d^2)) +
    ((-6942258) * (c*d - d^2) * (a^2 - d^2) + (1350122) * (c*d - d^2) * (a*b - d^2) + (-12643758) * (c*d - d^2) * (a*c - d^2) + (3209678) * (c*d - d^2) * (a*d - d^2) + (-3970470) * (c*d - d^2) * (b^2 - d^2) + (6261704) * (c*d - d^2) * (b*c - d^2) + (6222528) * (c*d - d^2) * (b*d - d^2) + (-9346522) * (c*d - d^2) * (c^2 - d^2) + (18813536) * (c*d - d^2) * (c*d - d^2)) = _
  unfold part2
  ring

theorem bound2 (a b c d : ℝ) : 0 ≤ part2 a b c d :=
  (form_nn _ cert2.1 cert2.2 a b c d).trans_eq (eval2 a b c d)

end
end Linnik2.Kiln

end

/- KilnGram3 -/
section
/-! The linear change of weights for the unequal residue problem at odd modulus 15. -/
namespace Linnik2.Kiln
open GBLin.Pressure Finset
noncomputable section

def matrix3 : List (List ℤ) := [
  [14361020, -9456540, -141118, -2944624, 3451748, 5591328, -8092610, -2164438, -4326368],
  [-9456540, 24561002, 255818, -2032022, -14212392, -2771468, 254688, 869410, 6460164],
  [-141118, 255818, 14922460, -2619758, 3414082, -3369958, -5987830, -1967840, -9267080],
  [-2944624, -2032022, -2619758, 22509874, -2647106, -53716, -1231430, -871296, 1960680],
  [3451748, -14212392, 3414082, -2647106, 22646272, -2777122, -10884696, 1592508, -10507772],
  [5591328, -2771468, -3369958, -53716, -2777122, 15171664, -11234190, -2154482, -2292944],
  [-8092610, 254688, -5987830, -1231430, -10884696, -11234190, 32154304, 1804676, 13436048],
  [-2164438, 869410, -1967840, -871296, 1592508, -2154482, 1804676, 8744900, -5556212],
  [-4326368, 6460164, -9267080, 1960680, -10507772, -2292944, 13436048, -5556212, 29274428] ]

theorem cert3 : symOK 9 matrix3 = true ∧ bpsd 9 1 matrix3 = true := by
  decide +kernel

def part3 (a b c d : ℝ) : ℝ :=
  14361020*a^4 - 18913080*a^3*b - 282236*a^3*c - 5889248*a^3*d + 31464498*a^2*b^2 + 11694292*a^2*b*c - 20249264*a^2*b*d + 10593584*a^2*c^2 - 13892252*a^2*c*d + 29953078*a^2*d^2 - 28424784*a*b^3 + 1285228*a*b^2*c - 4784836*a*b^2*d - 5001096*a*b*c^2 + 837236*a*b*c*d - 10320180*a*b*d^2 - 3935680*a*c^3 - 20276752*a*c^2*d + 13443808*a*c*d^2 - 24141204*a*d^3 + 22646272*b^4 - 5554244*b^3*c - 21769392*b^3*d + 18356680*b^2*c^2 - 43483924*b^2*c*d + 52003260*b^2*d^2 - 4308964*b*c^3 - 976536*b*c^2*d + 34653872*b*c*d^2 - 20437920*b*d^3 + 8744900*c^4 - 11112424*c^3*d + 28679976*c^2*d^2 - 38361888*c*d^3 + 23398200*d^4

theorem eval3 (a b c d : ℝ) : form matrix3 a b c d = part3 a b c d := by
  simp only [form,sum_range_succ,sum_range_zero,zero_add]
  change ((14361020) * (a^2 - d^2) * (a^2 - d^2) + (-9456540) * (a^2 - d^2) * (a*b - d^2) + (-141118) * (a^2 - d^2) * (a*c - d^2) + (-2944624) * (a^2 - d^2) * (a*d - d^2) + (3451748) * (a^2 - d^2) * (b^2 - d^2) + (5591328) * (a^2 - d^2) * (b*c - d^2) + (-8092610) * (a^2 - d^2) * (b*d - d^2) + (-2164438) * (a^2 - d^2) * (c^2 - d^2) + (-4326368) * (a^2 - d^2) * (c*d - d^2)) +
    ((-9456540) * (a*b - d^2) * (a^2 - d^2) + (24561002) * (a*b - d^2) * (a*b - d^2) + (255818) * (a*b - d^2) * (a*c - d^2) + (-2032022) * (a*b - d^2) * (a*d - d^2) + (-14212392) * (a*b - d^2) * (b^2 - d^2) + (-2771468) * (a*b - d^2) * (b*c - d^2) + (254688) * (a*b - d^2) * (b*d - d^2) + (869410) * (a*b - d^2) * (c^2 - d^2) + (6460164) * (a*b - d^2) * (c*d - d^2)) +
    ((-141118) * (a*c - d^2) * (a^2 - d^2) + (255818) * (a*c - d^2) * (a*b - d^2) + (14922460) * (a*c - d^2) * (a*c - d^2) + (-2619758) * (a*c - d^2) * (a*d - d^2) + (3414082) * (a*c - d^2) * (b^2 - d^2) + (-3369958) * (a*c - d^2) * (b*c - d^2) + (-5987830) * (a*c - d^2) * (b*d - d^2) + (-1967840) * (a*c - d^2) * (c^2 - d^2) + (-9267080) * (a*c - d^2) * (c*d - d^2)) +
    ((-2944624) * (a*d - d^2) * (a^2 - d^2) + (-2032022) * (a*d - d^2) * (a*b - d^2) + (-2619758) * (a*d - d^2) * (a*c - d^2) + (22509874) * (a*d - d^2) * (a*d - d^2) + (-2647106) * (a*d - d^2) * (b^2 - d^2) + (-53716) * (a*d - d^2) * (b*c - d^2) + (-1231430) * (a*d - d^2) * (b*d - d^2) + (-871296) * (a*d - d^2) * (c^2 - d^2) + (1960680) * (a*d - d^2) * (c*d - d^2)) +
    ((3451748) * (b^2 - d^2) * (a^2 - d^2) + (-14212392) * (b^2 - d^2) * (a*b - d^2) + (3414082) * (b^2 - d^2) * (a*c - d^2) + (-2647106) * (b^2 - d^2) * (a*d - d^2) + (22646272) * (b^2 - d^2) * (b^2 - d^2) + (-2777122) * (b^2 - d^2) * (b*c - d^2) + (-10884696) * (b^2 - d^2) * (b*d - d^2) + (1592508) * (b^2 - d^2) * (c^2 - d^2) + (-10507772) * (b^2 - d^2) * (c*d - d^2)) +
    ((5591328) * (b*c - d^2) * (a^2 - d^2) + (-2771468) * (b*c - d^2) * (a*b - d^2) + (-3369958) * (b*c - d^2) * (a*c - d^2) + (-53716) * (b*c - d^2) * (a*d - d^2) + (-2777122) * (b*c - d^2) * (b^2 - d^2) + (15171664) * (b*c - d^2) * (b*c - d^2) + (-11234190) * (b*c - d^2) * (b*d - d^2) + (-2154482) * (b*c - d^2) * (c^2 - d^2) + (-2292944) * (b*c - d^2) * (c*d - d^2)) +
    ((-8092610) * (b*d - d^2) * (a^2 - d^2) + (254688) * (b*d - d^2) * (a*b - d^2) + (-5987830) * (b*d - d^2) * (a*c - d^2) + (-1231430) * (b*d - d^2) * (a*d - d^2) + (-10884696) * (b*d - d^2) * (b^2 - d^2) + (-11234190) * (b*d - d^2) * (b*c - d^2) + (32154304) * (b*d - d^2) * (b*d - d^2) + (1804676) * (b*d - d^2) * (c^2 - d^2) + (13436048) * (b*d - d^2) * (c*d - d^2)) +
    ((-2164438) * (c^2 - d^2) * (a^2 - d^2) + (869410) * (c^2 - d^2) * (a*b - d^2) + (-1967840) * (c^2 - d^2) * (a*c - d^2) + (-871296) * (c^2 - d^2) * (a*d - d^2) + (1592508) * (c^2 - d^2) * (b^2 - d^2) + (-2154482) * (c^2 - d^2) * (b*c - d^2) + (1804676) * (c^2 - d^2) * (b*d - d^2) + (8744900) * (c^2 - d^2) * (c^2 - d^2) + (-5556212) * (c^2 - d^2) * (c*d - d^2)) +
    ((-4326368) * (c*d - d^2) * (a^2 - d^2) + (6460164) * (c*d - d^2) * (a*b - d^2) + (-9267080) * (c*d - d^2) * (a*c - d^2) + (1960680) * (c*d - d^2) * (a*d - d^2) + (-10507772) * (c*d - d^2) * (b^2 - d^2) + (-2292944) * (c*d - d^2) * (b*c - d^2) + (13436048) * (c*d - d^2) * (b*d - d^2) + (-5556212) * (c*d - d^2) * (c^2 - d^2) + (29274428) * (c*d - d^2) * (c*d - d^2)) = _
  unfold part3
  ring

theorem bound3 (a b c d : ℝ) : 0 ≤ part3 a b c d :=
  (form_nn _ cert3.1 cert3.2 a b c d).trans_eq (eval3 a b c d)

end
end Linnik2.Kiln

end

/- KilnLimit -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

def val (a b c d : ℝ) := (329*a+164*b+193*c+300*d)/986
def mass (a b c d : ℝ) := (a+b+c+d)/4
def dispersion (a b c d : ℝ) := (a^2+b^2+c^2+d^2)/4 - mass a b c d ^ 2

def short (a b c d : ℝ) :=
  a * (2*a^2*b + a*d^2 + 2*b^3 + 2*b^2*c + 4*b*c^2 + 4*b*d^2 + 2*c^2*d)

def long (a b c d : ℝ) :=
  2*(a^2*c*d + a*b^2*d + a*b*c^2 + 2*a*b*c*d + b*c*d^2)

def row (a b c d : ℝ) :=
  short a b c d * val a b c d + short d a b c * val b c d a +
  long a b c d * val c d a b + short c d a b * val d a b c

def limit (m s : ℝ) := m^4 + 0.23*m^2*s + 0.5*s^2

theorem val_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0.665 * mass a b c d ≤ val a b c d := by
  unfold mass val
  linarith only [ha,hb,hc,hd]

theorem balanced (a b c d : ℝ) :
    3180441600 * (val a b c d * limit (mass a b c d) (dispersion a b c d) -
      row a b c d / 63) =
    a * part0 a b c d + b * part1 a b c d + c * part2 a b c d + d * part3 a b c d := by
  unfold row short long limit dispersion mass val part0 part1 part2 part3
  ring

theorem strong (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    row a b c d ≤ 63 * (val a b c d * limit (mass a b c d) (dispersion a b c d)) := by
  linarith only [balanced a b c d,mul_nonneg ha (bound0 a b c d),
    mul_nonneg hb (bound1 a b c d),mul_nonneg hc (bound2 a b c d),
    mul_nonneg hd (bound3 a b c d)]

end
end Linnik2.Kiln

end

/- KilnDelta -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

def step (i : Fin n) : ZMod 30 := 2^(i.val+1)
def delta (p q : Slot n) := step p.1 + step p.2 - step q.1 - step q.2

def walk (x : Fin n → ℝ) (T : ZMod 30 → ℝ) :=
  𝔼 p : Slot n, 𝔼 q : Slot n, T (delta p q) * fourMag x p q

def spin (i : Fin 4) : ZMod 30 := 17^i.val
def rot (i : Fin 4) (y : Fin 4 → ℝ) := fun j => y (i+j)

lemma spin_step : ∀ i j : Fin 4, step (i+j) = spin i * step j := by decide +kernel

lemma walk_rot (i : Fin 4) (y : Fin 4 → ℝ) (T : ZMod 30 → ℝ) :
    walk (rot i y) (fun a => T (spin i * a)) = walk y T := by
  let e : Slot 4 ≃ Slot 4 := Equiv.prodCongr (Equiv.addLeft i) (Equiv.addLeft i)
  refine Fintype.expect_equiv e _ _ (fun p => Fintype.expect_equiv e _ _ fun q => ?_)
  have hd : spin i * delta p q = delta (e p) (e q) := by
    change _ = step (i+p.1) + step (i+p.2) - step (i+q.1) - step (i+q.2)
    simp only [spin_step,delta,mul_sub,mul_add]
  rw [←hd]
  rfl

lemma walk_neg (x : Fin n → ℝ) (T : ZMod 30 → ℝ) :
    walk x (fun a => T (-a)) = walk x T := by
  rw [walk,walk,expect_comm]
  refine expect_congr rfl fun p _ => expect_congr rfl fun q _ => ?_
  simp only [show -delta q p = delta p q by unfold delta; ring,fourMag]
  rw [mul_comm (twoMag x q)]

lemma off_delta (p q : Slot n) :
    fromThree (amount p) (amount q) ↔ (delta p q).val % 3 ≠ 0 := by
  have he : (amount p : ZMod 30) = ↑(amount q) + delta p q := by
    simp only [amount,delta,step,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hc := congrArg ZMod.val he
  simp only [ZMod.val_natCast,ZMod.val_add] at hc
  rw [off_iff]
  omega

end
end Linnik2.Kiln

end

/- KilnSlots -/
section
namespace Linnik2.Kiln
open Linnik2.Blue Finset
noncomputable section

def fiber (a : ZMod 30) : Finset (Slot 4 × Slot 4) :=
  univ.filter fun pq => delta pq.1 pq.2 = a

def bunch (y : Fin 4 → ℝ) (a : ZMod 30) :=
  ∑ pq ∈ fiber a, fourMag y pq.1 pq.2

theorem code28 : fiber 28 =
    {((0,0),(0,1)),
    ((0,0),(1,0)),
    ((0,1),(1,1)),
    ((0,2),(1,2)),
    ((0,2),(2,1)),
    ((0,3),(1,3)),
    ((0,3),(3,1)),
    ((1,0),(1,1)),
    ((1,1),(0,2)),
    ((1,1),(2,0)),
    ((2,0),(1,2)),
    ((2,0),(2,1)),
    ((2,2),(0,3)),
    ((2,2),(3,0)),
    ((3,0),(1,3)),
    ((3,0),(3,1)),
    ((3,3),(0,0))} := by decide +kernel

theorem poly28 (y : Fin 4 → ℝ) : bunch y 28 = short (y 0) (y 1) (y 2) (y 3) := by
  rw [bunch,code28]
  simp only [fourMag,twoMag,short]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring

theorem code16 : fiber 16 =
    {((0,0),(0,3)),
    ((0,0),(3,0)),
    ((0,1),(1,3)),
    ((0,1),(3,1)),
    ((0,2),(2,3)),
    ((0,2),(3,2)),
    ((0,3),(3,3)),
    ((1,0),(1,3)),
    ((1,0),(3,1)),
    ((1,3),(0,0)),
    ((2,0),(2,3)),
    ((2,0),(3,2)),
    ((2,3),(1,1)),
    ((3,0),(3,3)),
    ((3,1),(0,0)),
    ((3,2),(1,1)),
    ((3,3),(2,2))} := by decide +kernel

theorem poly16 (y : Fin 4 → ℝ) : bunch y 16 = short (y 3) (y 0) (y 1) (y 2) := by
  rw [bunch,code16]
  simp only [fourMag,twoMag,short]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring

theorem code10 : fiber 10 =
    {((0,0),(2,3)),
    ((0,0),(3,2)),
    ((0,3),(1,1)),
    ((1,2),(3,3)),
    ((1,3),(0,2)),
    ((1,3),(2,0)),
    ((2,1),(3,3)),
    ((2,2),(0,1)),
    ((2,2),(1,0)),
    ((3,0),(1,1)),
    ((3,1),(0,2)),
    ((3,1),(2,0))} := by decide +kernel

theorem poly10 (y : Fin 4 → ℝ) : bunch y 10 = long (y 0) (y 1) (y 2) (y 3) := by
  rw [bunch,code10]
  simp only [fourMag,twoMag,long]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring

theorem code22 : fiber 22 =
    {((0,0),(1,2)),
    ((0,0),(2,1)),
    ((0,2),(0,3)),
    ((0,2),(3,0)),
    ((1,1),(2,2)),
    ((1,2),(1,3)),
    ((1,2),(3,1)),
    ((2,0),(0,3)),
    ((2,0),(3,0)),
    ((2,1),(1,3)),
    ((2,1),(3,1)),
    ((2,2),(2,3)),
    ((2,2),(3,2)),
    ((2,3),(3,3)),
    ((3,2),(3,3)),
    ((3,3),(0,2)),
    ((3,3),(2,0))} := by decide +kernel

theorem poly22 (y : Fin 4 → ℝ) : bunch y 22 = short (y 2) (y 3) (y 0) (y 1) := by
  rw [bunch,code22]
  simp only [fourMag,twoMag,short]
  simp (disch := decide) only [sum_insert,sum_singleton]
  ring

end
end Linnik2.Kiln

end

/- KilnAddress -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

def adr (z : ZMod 30) : Fin 4 :=
  if z.val = 1 ∨ z.val = 29 then 0 else
  if z.val = 17 ∨ z.val = 13 then 1 else
  if z.val = 19 ∨ z.val = 11 then 2 else 3

def reduced (z : ZMod 30) := z.val.Coprime 30
instance dreduced (z : ZMod 30) : Decidable (reduced z) := by unfold reduced;infer_instance

theorem adr_spin : ∀ i : Fin 4, ∀ z : ZMod 30, reduced z →
    adr (spin i*z) = i+adr z := by decide +kernel
theorem adr_neg : ∀ z, adr (-z) = adr z := by decide +kernel

theorem reduced_sign : ∀ z : ZMod 30, reduced z → z = spin (adr z) ∨ z = -spin (adr z) := by
  decide +kernel

def allow (z a : ZMod 30) := reduced (z+a) ∧ a.val % 3 ≠ 0
instance dallow (z a : ZMod 30) : Decidable (allow z a) := by unfold allow;infer_instance

theorem allow_spin : ∀ i : Fin 4, ∀ a : ZMod 30,
    allow (spin i) (spin i*a) ↔ allow 1 a := by decide +kernel
theorem allow_neg : ∀ z a, allow (-z) (-a) ↔ allow z a := by decide +kernel

theorem allowed : ∀ a, allow 1 a ↔ a = 28 ∨ a = 16 ∨ a = 10 ∨ a = 22 := by
  decide +kernel

def lane (y : Fin 4 → ℝ) := val (y 0) (y 1) (y 2) (y 3)

def mark (y : Fin 4 → ℝ) (z a : ZMod 30) : ℝ :=
  if allow z a then lane (rot (adr (z+a)) y) else 0

end
end Linnik2.Kiln

end

/- KilnSum -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

def atom (a : ZMod 30) (t : ℝ) (z : ZMod 30) := if z = a then t else 0

lemma mark_one (y : Fin 4 → ℝ) (z : ZMod 30) :
    mark y 1 z =
    atom 28 (val (y 0) (y 1) (y 2) (y 3)) z +
    atom 16 (val (y 1) (y 2) (y 3) (y 0)) z +
    atom 10 (val (y 2) (y 3) (y 0) (y 1)) z +
    atom 22 (val (y 3) (y 0) (y 1) (y 2)) z := by
  by_cases hz : allow 1 z
  · rw [mark,ite_eq_left hz]
    rcases (allowed z).mp hz with h|h|h|h <;> subst z <;>
      simp (disch := decide) only [atom,ite_eq_left,ite_eq_right,add_zero,zero_add] <;> rfl
  simp only [allowed,not_or] at hz
  rw [mark,ite_eq_right (mt (allowed z).mp (by tauto))]
  simp [atom,hz]

lemma sum_slot (y : Fin 4 → ℝ) (T : ZMod 30 → ℝ) :
    256 * walk y T = ∑ pq : Slot 4 × Slot 4, T (delta pq.1 pq.2)*fourMag y pq.1 pq.2 := by
  simp only [walk,Fintype.expect_eq_sum_div_card,Fintype.card_prod,Fintype.card_fin,Slot,
    Fintype.sum_prod_type,←sum_div]
  ring

lemma pack (y : Fin 4 → ℝ) (z : ZMod 30) (r : ℝ) :
    (∑ pq : Slot 4 × Slot 4, atom z r (delta pq.1 pq.2)*fourMag y pq.1 pq.2) = bunch y z*r := by
  simp only [bunch,fiber,sum_mul,sum_filter,atom,ite_mul,zero_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

lemma walk_one (y : Fin 4 → ℝ) :
    256*walk y (mark y 1) = row (y 0) (y 1) (y 2) (y 3) := by
  rw [sum_slot]
  simp only [mark_one,add_mul,sum_add_distrib,pack,poly28,poly16,poly10,poly22,row]

end
end Linnik2.Kiln

end

/- KilnSpin -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

lemma mark_spin (y : Fin 4 → ℝ) (i : Fin 4) :
    (fun a => mark y (spin i) (spin i*a)) = mark (rot i y) 1 := by
  funext a
  simp only [mark,allow_spin]
  split
  · rename_i h
    rw [show spin i + spin i * a = spin i*(1+a) by ring,adr_spin i _ h.1]
    apply congrArg lane
    funext j
    simp only [rot,add_assoc]
  · rfl

lemma mark_neg (y : Fin 4 → ℝ) (z : ZMod 30) :
    (fun a => mark y (-z) (-a)) = mark y z := by
  funext a
  simp only [mark,allow_neg,show -z + -a = -(z+a) by ring,adr_neg]

lemma walk_spin (y : Fin 4 → ℝ) (hz : reduced z) :
    walk y (mark y z) = walk (rot (adr z) y) (mark (rot (adr z) y) 1) := by
  generalize he : adr z = i
  have h := reduced_sign z hz
  rw [he] at h
  rw [←mark_spin,walk_rot]
  rcases h with h|h
  · rw [h]
  rw [h,←walk_neg y (mark y (-spin i)),mark_neg]

end
end Linnik2.Kiln

end

/- KilnFour -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

lemma mass_plain (y : Fin 4 → ℝ) : mass (y 0) (y 1) (y 2) (y 3) = plain 4 y := by
  simp only [mass,plain,Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  norm_num
  ring

lemma dispersion_sq (y : Fin 4 → ℝ) :
    dispersion (y 0) (y 1) (y 2) (y 3) = squared 4 y - plain 4 y ^ 2 := by
  rw [dispersion,mass_plain]
  simp only [squared,Fintype.expect_eq_sum_div_card,Fintype.card_fin,
    Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  norm_num
  ring

lemma rot_plain (i : Fin 4) (y : Fin 4 → ℝ) : plain 4 (rot i y) = plain 4 y :=
  Fintype.expect_equiv (Equiv.addLeft i) _ _ fun _ => rfl

lemma rot_sq (i : Fin 4) (y : Fin 4 → ℝ) : squared 4 (rot i y) = squared 4 y :=
  Fintype.expect_equiv (Equiv.addLeft i) _ _ fun _ => rfl

def charge (y : Fin 4 → ℝ) (z : ZMod 30) := lane (rot (adr z) y)

lemma charge_lower (hy : ∀ i, 0 ≤ y i) (z : ZMod 30) :
    0.665*plain 4 y ≤ charge y z := by
  have hh : ∀ i, 0 ≤ rot (adr z) y i := fun _ => hy _
  rw [←rot_plain (adr z) y,←mass_plain]
  exact val_lower (hh _) (hh _) (hh _) (hh _)

theorem local_four (hy : ∀ i, 0 ≤ y i) (hz : reduced z) :
    256 * walk y (mark y z) ≤
      63 * (charge y z * limit (plain 4 y) (squared 4 y - plain 4 y ^ 2)) := by
  have h : ∀ i, 0 ≤ rot (adr z) y i := fun _ => hy _
  have hh := strong (h 0) (h 1) (h 2) (h 3)
  rw [mass_plain,dispersion_sq,rot_sq,rot_plain] at hh
  rw [walk_spin y hz,walk_one]
  exact hh

end
end Linnik2.Kiln

end

/- KilnFold -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

variable {t : ℕ} {v : Fin (t*4) → ℝ}
def fold (v : Fin (t*4) → ℝ) (i : Fin 4) := 𝔼 j : Fin t, v (finProdFinEquiv (j,i))
lemma step_period (l i : ℕ) :
    (2 : ZMod 30)^(i+4*l+1) = 2^(i+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show i+4*(l+1)+1=i+4*l+1+4 by omega,pow_add,ih,pow_succ]
    rw [mul_assoc,show (2:ZMod 30)*2^4=2 by decide]

lemma step_fold (j : Fin t) (i : Fin 4) :
    step (finProdFinEquiv (j,i)) = step i := by
  exact step_period j.val i.val

lemma avg_fold {A : Type} [Fintype A] (e : A ≃ Fin (t*4))
    (f : Fin (t*4) → ℝ) : (𝔼 i, f i) = 𝔼 a : A, f (e a) :=
  (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm

lemma reduce_step (v : Fin (t*4) → ℝ) (T : ZMod 30 → ℝ) :
    (𝔼 i, T (step i) * v i) = 𝔼 i, T (step i) * fold v i := by
  rw [avg_fold finProdFinEquiv,←univ_product_univ,expect_product,expect_comm]
  simp only [step_fold,←mul_expect,fold]

lemma fold_nn (hv : ∀ i, 0 ≤ v i) (i : Fin 4) : 0 ≤ fold v i :=
  expect_nonneg fun _ _ => hv _

lemma fold_mean (v : Fin (t*4) → ℝ) : plain 4 (fold v) = plain (t*4) v := by
  rw [plain,plain,avg_fold (f:=v) finProdFinEquiv,←univ_product_univ,expect_product,expect_comm]
  rfl

lemma fold_sq (v : Fin (t*4) → ℝ) : squared 4 (fold v) ≤ squared (t*4) v := by
  rw [squared,squared,avg_fold (f:=fun i => v i^2) finProdFinEquiv,←univ_product_univ,
    expect_product,expect_comm]
  exact expect_le_expect fun i _ => Model.sq_avg (fun j : Fin t => v (finProdFinEquiv (j,i)))

end
end Linnik2.Kiln

end

/- KilnDouble -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

variable {t : ℕ} {v : Fin (t*4) → ℝ}
def addTwo (x : Fin n → ℝ) (T : ZMod 30 → ℝ) :=
  𝔼 p : Slot n, T (step p.1+step p.2) * twoMag x p

lemma addTwo_eq (x : Fin n → ℝ) (T : ZMod 30 → ℝ) :
    addTwo x T = 𝔼 i, (𝔼 j, T (step i+step j) * x j) * x i := by
  rw [addTwo,←univ_product_univ,expect_product]
  refine expect_congr rfl fun i _ => ?_
  rw [expect_mul]
  exact expect_congr rfl fun j _ => by dsimp [twoMag]; ring

lemma fold_two (v : Fin (t*4) → ℝ) (T : ZMod 30 → ℝ) : addTwo v T = addTwo (fold v) T := by
  rw [addTwo_eq,addTwo_eq]
  have hh (a : ZMod 30) : (𝔼 j, T (a+step j) * v j) = 𝔼 j, T (a+step j) * fold v j :=
    reduce_step v (fun x => T (a+x))
  simp_rw [hh]
  exact reduce_step v (fun a => 𝔼 j, T (a+step j) * fold v j)

lemma walk_addTwo (x : Fin n → ℝ) (T : ZMod 30 → ℝ) :
    walk x T = addTwo x (fun a => addTwo x (fun b => T (a-b))) := by
  unfold walk addTwo
  refine expect_congr rfl fun p _ => ?_
  rw [expect_mul]
  refine expect_congr rfl fun q _ => ?_
  simp only [delta,fourMag,sub_add_eq_sub_sub]
  ring

lemma walk_fold (v : Fin (t*4) → ℝ) (T : ZMod 30 → ℝ) : walk v T = walk (fold v) T := by
  simp only [walk_addTwo,fold_two]

end
end Linnik2.Kiln

end

/- KilnField -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

lemma reduced_iff (z : ZMod 30) : reduced z ↔ IsUnit z := by
  rw [reduced,←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]

variable [NeZero w]
def point (z : ZMod w) (p q : Slot n) := z + amount p - amount q
def cost (w : ℕ) := (w:ℝ) / w.totient
def cell (f : ZMod w → ℝ) (z : ZMod w) (p q : Slot n) :=
  if IsUnit (point z p q) ∧ fromThree (amount p) (amount q)
  then cost w * f (point z p q) else 0

lemma point30 (z : ZMod 30) (p q : Slot n) :
    point z p q = z + delta p q := by
  simp only [point,amount,delta,step,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  ring

lemma at30 (z : ZMod 30) (y : Fin 4 → ℝ) (p q : Slot n) :
    cell (charge y) z p q = (15/4 : ℝ) * mark y z (delta p q) := by
  have hc : cost 30 = 15/4 := by
    rw [cost,show Nat.totient 30 = 8 by decide +kernel]
    norm_num
  simp only [cell,mark,allow,hc,point30,←reduced_iff,off_delta,charge]
  split <;> simp

omit [NeZero w] in
lemma joins_point (p q : Slot n) (b c : (ZMod w)ˣ) :
    joins p q b c ↔ (c:ZMod w) = point b p q := by
  rw [joins,point,eq_sub_iff_add_eq,eq_comm]

lemma cell_eq (f : ZMod w → ℝ) (b : (ZMod w)ˣ) (p q : Slot n) :
    (𝔼 c : (ZMod w)ˣ, edge p q b c * f c) = cell f b p q := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient]
  by_cases hh : IsUnit (point (b:ZMod w) p q) ∧ fromThree (amount p) (amount q)
  · obtain ⟨c,hc⟩ := hh.1
    have h (a : (ZMod w)ˣ) : joins p q b a ↔ a = c := by
      rw [joins_point,←hc,Units.val_inj]
    rw [cell,ite_eq_left hh,Finset.sum_eq_single_of_mem c (mem_univ c)]
    · rw [edge,ite_eq_left ⟨hh.2,(h _).mpr rfl⟩,cost,hc]
      ring
    intro a _ ha
    simp [edge,h,ha]
  rw [cell,ite_eq_right hh]
  suffices (∑ c : (ZMod w)ˣ, edge p q b c * f c) = 0 by rw [this,zero_div]
  apply sum_eq_zero
  intro c _
  rw [edge,ite_eq_right,zero_mul]
  intro g
  exact hh ⟨(joins_point p q b c |>.mp g.2) ▸ c.isUnit,g.1⟩

end
end Linnik2.Kiln

end

/- KilnRow -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

variable [NeZero w] {t : ℕ} {v : Fin (t*4) → ℝ}

def line (x : Fin n → ℝ) (f : ZMod w → ℝ) (z : ZMod w) :=
  𝔼 p : Slot n, 𝔼 q : Slot n, cell f z p q * fourMag x p q

theorem degree_line (x : Fin n → ℝ) (f : ZMod w → ℝ) (b : (ZMod w)ˣ) :
    degree x (fun c : (ZMod w)ˣ => f c) b = line x f b := by
  simp only [degree,linkWeight,expect_mul,line,←cell_eq]
  rw [expect_comm]
  refine expect_congr rfl fun p _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun q _ => expect_congr rfl fun c _ => mul_right_comm ..

lemma row_line (n : ℕ) (b : (ZMod w)ˣ) :
    rowWeight n b = line (1 : Fin n → ℝ) 1 (b:ZMod w) := by
  simp only [rowWeight,line,←cell_eq,fourMag,twoMag,Pi.one_apply,mul_one]

theorem line_local (v : Fin (t*4) → ℝ) (y : Fin 4 → ℝ) (z : ZMod 30) :
    line v (charge y) z = (15/4 : ℝ) * walk (fold v) (mark y z) := by
  rw [←walk_fold]
  simp only [line,at30,walk,mul_expect,mul_assoc]

def constant : ℝ := 945/1024

theorem local_row (hv : ∀ i, 0 ≤ v i) (hz : reduced z) :
    line v (charge (fold v)) z ≤ constant * (charge (fold v) z *
      limit (plain (t*4) v) (squared 4 (fold v)-plain (t*4) v ^ 2)) := by
  rw [line_local,←fold_mean,constant]
  linarith only [local_four (fold_nn hv) hz]

lemma fixed_one (z : ZMod 30) : charge 1 z = 1 := by
  simp only [charge,lane,val,rot,Pi.one_apply]
  norm_num

lemma local_mass [NeZero t] (hz : reduced z) :
    line (1 : Fin (t*4) → ℝ) 1 z = constant := by
  have he : fold (1 : Fin (t*4) → ℝ) = 1 := by
    ext
    simp only [fold,Pi.one_apply,expect_const univ_nonempty]
  have h : charge 1 = 1 := funext fixed_one
  rw [←h,line_local,he,walk_spin 1 hz]
  have hh : rot (adr z) 1 = 1 := rfl
  have hw := walk_one 1
  norm_num [row,short,long,val] at hw
  rw [hh,constant]
  linarith only [hw]

end
end Linnik2.Kiln

end

/- KilnGap -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

open Blue.Lathe
variable {t : ℕ} {v : Fin (t*4) → ℝ}

def dev (x : Fin n → ℝ) := squared n x - plain n x ^ 2

lemma dev_nn (x : Fin n → ℝ) : 0 ≤ dev x :=
  sub_nonneg.mpr (Model.sq_avg x)

lemma dev_le (v : Fin (t*4) → ℝ) : dev (fold v) ≤ dev v := by
  rw [dev,dev,fold_mean]
  exact sub_le_sub (fold_sq v) le_rfl

theorem demand_eq (x : Fin n → ℝ) :
    demand x = plain n x ^ 4 + 0.8 * plain n x ^ 2 * dev x + dev x ^ 2 := by
  unfold demand want dev
  ring

def room (v : Fin (t*4) → ℝ) :=
  demand v - limit (plain (t*4) v) (dev (fold v))

theorem room_ge (v : Fin (t*4) → ℝ) :
    0.57 * plain (t*4) v ^ 2 * dev v + 0.5 * dev v ^ 2 ≤ room v := by
  rw [room,demand_eq,limit]
  linarith only [mul_le_mul_of_nonneg_left (dev_le v) (sq_nonneg (plain (t*4) v)),
    pow_le_pow_left₀ (dev_nn (fold v)) (dev_le v) 2]

theorem room_nn (v : Fin (t*4) → ℝ) : 0 ≤ room v :=
  le_trans (add_nonneg (mul_nonneg (by positivity) (dev_nn _)) (by positivity)) (room_ge v)

lemma charge_pos (hv : ∀ i, 0 ≤ v i) (hp : 0 < plain (t*4) v) (z : ZMod 30) :
    0 < charge (fold v) z := by
  rw [←fold_mean] at hp
  exact lt_of_lt_of_le (by positivity) (charge_lower (fold_nn hv) z)

lemma of_mean_zero (hx : ∀ i, 0 ≤ x i) (hp : ¬ 0 < plain n x) : x = 0 := by
  funext i
  by_contra h
  have hj : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm h)
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  apply hp
  rw [plain,Fintype.expect_eq_sum_div_card,Fintype.card_fin]
  exact div_pos (hj.trans_le (single_le_sum (f:=x) (fun j _ => hx j) (mem_univ i)))
    (by positivity)

end
end Linnik2.Kiln

end

/- KilnLocal -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

open Blue.Lathe
variable {t : ℕ} {v : Fin (t*4) → ℝ}

theorem degree_zero [NeZero w] (n : ℕ) (s : (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) :
    degree (0 : Fin n → ℝ) s b = 0 := by
  simp [degree,linkWeight,fourMag,twoMag]

theorem budget_zero [NeZero w] (n : ℕ) (s : (ZMod w)ˣ → ℝ) (b : (ZMod w)ˣ) :
    budget (0 : Fin n → ℝ) s b = 0 := by
  simp [budget,demand,want,tax,squared,plain]

lemma local_strong [NeZero t] (hv : ∀ i, 0 ≤ v i) (hp : 0 < plain (t*4) v)
    (b : (ZMod 30)ˣ) : degree v (fun c : (ZMod 30)ˣ => charge (fold v) c) b ≤
      budget v 0 b * charge (fold v) b := by
  have hz := (reduced_iff _).mpr b.isUnit
  rw [degree_line,budget,row_line,local_mass hz,Pi.zero_apply,zero_mul,add_zero]
  have hc : 0 ≤ constant := by unfold constant;norm_num
  have hu : limit (plain (t*4) v) (squared 4 (fold v)-plain (t*4) v ^ 2) ≤ demand v := by
    have h := room_nn v
    unfold room dev at h
    rw [fold_mean] at h
    exact sub_nonneg.mp h
  refine (local_row hv hz).trans ?_
  rw [mul_assoc,mul_comm (demand v)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (charge_pos hv hp _).le) hc

theorem thirty (t : ℕ) [NeZero t] : Sufficient (t*4) (w:=30) 0 := by
  apply offer
  intro v hv _ _
  have h : ∀ i, 0 ≤ v i := fun i => (hv i).1
  by_cases hp : 0 < plain (t*4) v
  · exact ⟨fun c => charge (fold v) c,fun b => charge_pos h hp b,local_strong h hp⟩
  rw [of_mean_zero h hp]
  exact ⟨1,fun _ => zero_lt_one,fun b => by rw [degree_zero,budget_zero,zero_mul]⟩

end
end Linnik2.Kiln

end

/- KilnRest -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

open Blue.Lathe Filter Cubes.AP
variable {t : ℕ} {v : Fin (t*4) → ℝ} {p : (ZMod w)ˣ} [NeZero w]
variable {h : 30 ∣ w} {s : (ZMod w)ˣ → ℝ}

def down (h : 30 ∣ w) := ZMod.castHom h (ZMod 30)
omit [NeZero w] in
lemma down_reduced (h : 30 ∣ w) (p : (ZMod w)ˣ) : reduced (down h p) :=
  (reduced_iff _).mpr (p.isUnit.map (down h))

omit [NeZero w] in
lemma down_point (h : 30 ∣ w) (u : ZMod w) (i j : Slot n) :
    down h (point u i j) = point (down h u) i j := by
  simp only [point, map_sub, map_add, map_natCast]

def lift (h : 30 ∣ w) (v : Fin (t*4) → ℝ) (u : ZMod w) := charge (fold v) (down h u)
def rest (h : 30 ∣ w) (v : Fin (t*4) → ℝ) (p : (ZMod w)ˣ) :=
  line v (lift h v) p - line v (charge (fold v)) (down h p) -
    (rowWeight (t*4) p - constant) * demand v * lift h v p

omit [NeZero w] in
lemma center (hv : ∀ i, 0 ≤ v i) (h : 30 ∣ w) (p : (ZMod w)ˣ) :
    line v (charge (fold v)) (down h p) ≤
      constant * lift h v p * (demand v - room v) := by
  have hr : dev (fold v) = squared 4 (fold v) - plain (t*4) v ^ 2 := by rw [dev,fold_mean]
  rw [room,sub_sub_cancel,hr,mul_assoc]
  exact local_row hv (down_reduced h p)

def Bounds (t : ℕ) (h : 30 ∣ w) (s : (ZMod w)ˣ → ℝ) :=
  ∀ v : Fin (t*4) → ℝ, (∀ i, v i ∈ Set.Icc (0:ℝ) 1) →
    admissible v → PathRule v → 0 < plain (t*4) v → ∀ p : (ZMod w)ˣ,
    rest h v p ≤ (constant * room v + s p * tax (t*4) v) * lift h v p

theorem Bounds.gives (hs : Bounds t h s) : Sufficient (t*4) s := by
  apply offer
  intro v hv ha hp
  have hn : ∀ i, 0 ≤ v i := fun i => (hv i).1
  by_cases hm : 0 < plain (t*4) v
  · refine ⟨fun c => lift h v c,fun c => charge_pos hn hm _,fun b => ?_⟩
    rw [degree_line,budget]
    have e := hs v hv ha hp hm b
    unfold rest at e
    linarith only [center hn h b,e]
  rw [of_mean_zero hn hm]
  exact ⟨1,fun _ => zero_lt_one,fun b => by rw [degree_zero,budget_zero,zero_mul]⟩

end
end Linnik2.Kiln

end

/- KilnGoal -/
section
namespace Linnik2.Kiln
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {a b c d : ℝ} {n w : ℕ}

open Linnik2.Blue
variable {x : Fin n → ℝ} {y : Fin 4 → ℝ} {z : ZMod 30} {i : Fin 4}

open Blue.Lathe Filter Cubes.AP
variable {t : ℕ} {v : Fin (t*4) → ℝ} {p : (ZMod w)ˣ} [NeZero w]
variable {h : 30 ∣ w} {s : (ZMod w)ˣ → ℝ}

def Ready (ε : ℝ) (n w : ℕ) [NeZero w] :=
  ∃ s : (ZMod w)ˣ → ℝ, (∀ p, 0 ≤ s p) ∧
    (𝔼 p, s p) ≤ 0.008335 * board w (1 : Fin n → ℝ) 1 + ε ∧
    ∀ t : ℕ, n = t*4 → ∀ h : 30 ∣ w, Bounds t h s

def Estimate := ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, Ready ε q.factorial (rack q)

theorem Ready.assemble {ε : ℝ} (hr : Ready ε n w) (hd : 4 ∣ n) (hw : 30 ∣ w) :
    ∃ s : (ZMod w)ˣ → ℝ, (∀ p, 0 ≤ s p) ∧
      (𝔼 p, s p) ≤ 0.008335 * board w (1 : Fin n → ℝ) 1 + ε ∧ Sufficient n s := by
  obtain ⟨s,hs,he,hb⟩ := hr
  obtain ⟨t,rfl⟩ := hd
  refine ⟨s,hs,he,?_⟩
  rw [Nat.mul_comm]
  exact (hb t (Nat.mul_comm ..) hw).gives

lemma wheel30 (hd : 4 ∣ n) : 30 ∣ wheel n := by
  have hh : 15 ∣ 2^n-1 := (Nat.pow_sub_one_dvd_pow_sub_one_iff (a:=2) (by decide)).mpr hd
  exact Nat.mul_dvd_mul_left 2 hh

theorem Estimate.goal (he : Estimate) : Room := by
  intro ε hε
  filter_upwards [he ε hε,eventually_ge_atTop 4] with q hq hd
  exact hq.assemble (Nat.dvd_factorial (by decide) hd)
    (wheel30 (Nat.dvd_factorial (by decide) hd))

end
end Linnik2.Kiln

end

/- HemlockWeights -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

def w (i j : ℕ) : ℝ := mat panel i j
def form (M : ℕ → ℕ → ℝ) (v : ℕ → ℝ) :=
  ∑ i ∈ range 10, ∑ j ∈ range 10, M i j * v i * v j

def W := form w
def Z (r : ℝ) (i j : ℕ) :=
  r^2 * w i j + r*(w i (j+10)+w (i+10) j) + w (i+10) (j+10)
def E (r : ℝ) := form (Z r)

theorem weights : symOK 20 panel = true ∧ bpsd 20 1 panel = true := by decide +kernel

theorem lead : mat panel 0 0 = 10^8 := by decide +kernel

theorem top_nonneg : ∀ i < 10, ∀ j < 10, 0 ≤ mat panel i j := by decide +kernel

def low (r : ℝ) (v : ℕ → ℝ) := W v - 0.216 * E r v
def high (r : ℝ) (v : ℕ → ℝ) := W v + 0.216 * E r v
def follow (r : ℝ) (v : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range 10, Mm r i j * v j

def Good : Prop := ∀ r : ℝ, 0 ≤ r → r ≤ 4/3 → ∀ v : ℕ → ℝ,
  high r (follow r v) ≤ fllam r * low r v

end
end Linnik2.Hemlock

end

/- HemlockForm -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

variable {v : ℕ → ℝ}

theorem base (hv : ∀ j, 0 ≤ v j) : (10:ℝ)^8 * v 0 ^ 2 ≤ W v := by
  have hx (i : ℕ) (hi : i ∈ range 10) (j : ℕ) (hj : j ∈ range 10) :
      0 ≤ w i j * v i * v j :=
    mul_nonneg (mul_nonneg (by rw [w]; exact_mod_cast top_nonneg i (mem_range.mp hi) j (mem_range.mp hj)) (hv i)) (hv j)
  have h : 0 ∈ range 10 := by simp
  rw [W,form]
  refine le_trans ?_ (single_le_sum (f:=fun i => ∑ j ∈ range 10, w i j * v i * v j)
    (fun i hi => sum_nonneg (hx i hi)) h)
  refine le_trans ?_ (single_le_sum (f:=fun j => w 0 j * v 0 * v j) (hx 0 h) h)
  rw [w,lead]
  push_cast
  exact le_of_eq (by ring)

def stack (r : ℝ) (v : ℕ → ℝ) (i : ℕ) :=
  if i < 10 then r * v i else v (i-10)
lemma lift₀ (r : ℝ) (v : ℕ → ℝ) (i : ℕ) (hi : i ∈ range 10) :
    stack r v i = r * v i := ite_eq_left (mem_range.mp hi)
lemma lift₁ (r : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    stack r v (10+i) = v i := by
  rw [stack,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem E_nn (r : ℝ) (v : ℕ → ℝ) : 0 ≤ E r v := by
  have he := bpsd_sound 20 1 panel (by decide) weights.1 weights.2 (stack r v)
  refine he.trans (le_of_eq ?_)
  rw [show 20 = 10+10 by rfl, sum_range_add,E,form,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_range_add,sum_range_add,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  simp only [lift₀ _ _ i hi,lift₀ _ _ j hj,Z,w,add_comm _ (10:ℕ),lift₁]
  ring

end
end Linnik2.Hemlock

end

/- HemlockShift -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

open Real
lemma exp_secant {x : ℝ} (hx : 0 ≤ x) :
    1 - exp (-x) ≤ x/2 * (1 + exp (-x)) := by
  let f (x : ℝ) := (2+x)*exp (-x)+x
  have hm : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg (f':=fun x => 1 - (x+1)*exp (-x))
    · intro y
      have hy := hasDerivAt_id' y
      convert ((hy.const_add 2).mul (hy.neg.exp)).add hy using 1
      simp only [Pi.neg_apply]
      ring
    intro y
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp y) (exp_pos (-y)).le
    rw [←exp_add,add_neg_cancel,exp_zero] at he
    exact sub_nonneg.mpr he
  have hh := hm hx
  simp only [f,neg_zero,exp_zero] at hh
  linarith only [hh]

def factor (x : ℝ) := exp (-(0.106*x))

theorem factor_le {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 16/9) :
    (1-factor x)*(1+factor x) ≤ 0.216 * factor x * x := by
  have hf : 0.8 ≤ factor x := by
    unfold factor
    linarith only [add_one_le_exp (-(0.106*x)),ht]
  have hh : factor x ≤ 1 := exp_le_one_iff.mpr (by linarith only [hx])
  have ht' : 0.053 * (1+factor x)^2 ≤ 0.216*factor x := by
    have h := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hh)
    linarith only [h,hf]
  have h : 1-factor x ≤ 0.053*x*(1+factor x) := by
    unfold factor
    linarith only [exp_secant (show 0 ≤ 0.106*x by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 1+factor x by linarith only [hf]),
    mul_le_mul_of_nonneg_right ht' hx]

end
end Linnik2.Hemlock

end

/- HemlockGain -/
section
/-! A quadratic energy that varies with the tilt. -/
namespace Linnik2.Hemlock
open GBLin.Pressure Finset Ferric
noncomputable section

open Real
variable {s t x : ℝ} {v : ℕ → ℝ}

lemma E_mix (s t x : ℝ) (h : 0 ≤ x) (v : ℕ → ℝ) :
    x * (t-s)^2 * W v ≤ (1+x)*(E t v + x*E s v) := by
  let r := (t+x*s)/(1+x)
  suffices x * (t-s)^2 * W v + (1+x)^2 * E r v =
      (1+x)*(E t v + x*E s v) from
    this ▸ le_add_of_nonneg_right (mul_nonneg (by positivity) (E_nn _ _))
  simp only [E,W,form,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold Z r
  field_simp
  ring

lemma jump (hv : ∀ j, 0 ≤ v j) (hs : 0 ≤ s ∧ s ≤ 4/3) (ht : 0 ≤ t ∧ t ≤ 4/3) :
    low t v ≤ factor ((t-s)^2) * high s v := by
  have h : (t-s)^2 ≤ 16/9 := by
    linarith only [mul_nonneg (show 0 ≤ 4/3 - (t-s) by linarith)
      (show 0 ≤ 4/3 + (t-s) by linarith)]
  have hf := factor_le (sq_nonneg _) h
  have hw : 0 ≤ W v := le_trans (by positivity) (base hv)
  have hn : 0 < factor ((t-s)^2) := Real.exp_pos _
  apply le_of_mul_le_mul_left _ (show 0 < 1+factor ((t-s)^2) by positivity)
  unfold low high
  linarith only [mul_le_mul_of_nonneg_right hf hw,E_mix s t _ hn.le v]

lemma lead_charge (hv : ∀ j, 0 ≤ v j) (s : ℝ) :
    (10:ℝ)^8 * v 0 ^ 2 ≤ high s v :=
  (base hv).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (E_nn _ _)))

end
end Linnik2.Hemlock

end
