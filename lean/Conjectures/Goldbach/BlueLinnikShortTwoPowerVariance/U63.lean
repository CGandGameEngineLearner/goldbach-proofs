import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U62
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger063 for the common LinnikFiveUnconditional environment.

/- CressBook0 -/
section
/- Cress -/
section
namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

lemma law_level (D N : ℕ) [NeZero N] : Level D (wave ρ D N) :=
  ⟨(Pine.law_level ρ D N).even,(Pine.law_level ρ D N).fixed⟩

lemma law_fare [NeZero D] : Fare (wave ρ D N) 1 := Pine.law_fare ρ

lemma wave_act (D : ℕ) (f : ZMod N → ℝ) :
    act (wave ρ D N) f = fun x =>
      ∑ j, ρ.p D j * shift (drum N D j) (shift (-(drum N D j)) f) x :=
  Pine.wave_act ρ D f

lemma law_sup [NeZero D] (y : ZMod N) : |wave ρ D N y| ≤ 1 := by
  rw [abs_of_nonneg (wave_unit ρ y).1]
  exact (wave_unit ρ y).2

lemma law_path [NeZero D] [NeZero (span D N)] (hp : Path D r i p) :
    Path D r i (fun j => wave ρ D N*p j) :=
  hp.mul (law_level ρ D N).even (law_fare ρ) (law_sup ρ)

lemma law_const [NeZero D] (r : ℝ) : (∑ j, ρ.p D j * r) = r := by
  rw [←sum_mul,ρ.total,one_mul]

lemma law_square [NeZero D] (a : Fin D → ℝ) :
    (∑ j, ρ.p D j * a j)^2 ≤ ∑ j, ρ.p D j * (a j)^2 := by
  let m := ∑ j, ρ.p D j * a j
  have he : 0 ≤ ∑ j, ρ.p D j * (a j-m)^2 :=
    sum_nonneg fun j _ => mul_nonneg (ρ.nn D j) (sq_nonneg _)
  simp only [Linnik2.square_sub,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,law_const ρ] at he
  have hm : (∑ j, ρ.p D j * (2*a j*m)) = 2*m*m := by
    conv_rhs => lhs; rhs; unfold m
    conv_rhs => lhs; rw [mul_sum]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [hm] at he
  change m^2 ≤ _
  linarith only [he]

end
end Linnik2.Finch.Yarrow

namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable [NeZero D]
lemma law_jensen (hY : ∀ x, 0 ≤ Y x) (G : ZMod N → ℝ) :
    pair Y (act (wave ρ D N) G * act (wave ρ D N) G) ≤
      ∑ j, ρ.p D j * pair (shift (-(drum N D j)) Y)
        (shift (-(drum N D j)) G * shift (-(drum N D j)) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  rw [wave_act]
  refine le_trans (b:=pair Y (fun x => ∑ j, ρ.p D j * shift (a j) (g j*g j) x)) ?_ ?_
  · apply expect_le_expect
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hY x)
    rw [Pi.mul_apply,←sq]
    apply (law_square ρ (fun j => shift (a j) (g j) x)).trans
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (ρ.nn D j)
    simpa only [shift_at,Pi.mul_apply,sq] using sq_avg (fun i => g j (x+a j i))
  rw [pair_mix ρ Y (fun j => shift (a j) (g j*g j))]
  apply le_of_eq
  refine sum_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm]

omit [NeZero D] in
lemma law_back [NeZero (span D N)] (hv : Invariant (wheel D) W) (G : ZMod N → ℝ) :
    (∑ j, ρ.p D j * pair (shift (-(drum N D j)) W)
      (shift (-(drum N D j)) G * shift (-(drum N D j)) G)) =
      pair W (G*act (wave ρ D N) G) := by
  let a := drum N D
  let g := fun j => shift (-(a j)) G
  have he : pair W (G*act (wave ρ D N) G) = pair (W*G) (act (wave ρ D N) G) := by
    simp only [pair,Pi.mul_apply,mul_assoc]
  rw [he,wave_act,pair_mix ρ (W*G) (fun j => shift (a j) (g j))]
  refine sum_congr rfl fun j _ => ?_
  rw [pair_adj,pair_symm (g j)]
  simp only [g,a,drum,inv_product hv,pair,Pi.mul_apply,mul_assoc]

end
end Linnik2.Finch.Yarrow

namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
lemma Budget.law_cross (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q') (hu : u ≤ s)
    (hz : Read d₀ k b₀ D i z s u a b) :
    |pair z (act (p i) f * act (wave ρ D N) (act (q' i) f - act (p i) f))| ≤ 2*ε := by
  have h := ht.control hf hp (law_path ρ hq) hz
  have h' := ht.control hf hp (law_path ρ (path_le hp hu)) hz
  rw [act_mul ((law_level ρ D N).even) (hq.shape _ le_rfl).symm] at h
  rw [act_mul ((law_level ρ D N).even) (hp.shape _ le_rfl).symm] at h'
  have hd : act (wave ρ D N) (act (q' i) f - act (p i) f) =
      act (wave ρ D N) (act (q' i) f) - act (wave ρ D N) (act (p i) f) :=
    map_sub (linear ((law_level ρ D N).even)) _ _
  rw [hd,mul_sub,pair_symm,pair_sub,pair_symm _ z,pair_symm _ z,two_mul]
  exact (abs_sub _ _).trans (add_le_add h h')

lemma Budget.law_twin (ht : Budget i R a b δ ε)
    (hg : Near d₀ k b₀ (total i R) (total i δ) G)
    (hr : Review d₀ k b₀ D i P Y Ω W s u a b) :
    pair Y (act (wave ρ D N) G * act (wave ρ D N) G) ≤
      pair W (G*act (wave ρ D N) G) + 2*ε := by
  have hY (x) : 0 ≤ Y x := by linarith only [hr.nn x,hr.upper x]
  refine (law_jensen ρ hY G).trans ?_
  rw [←law_back ρ hr.period]
  conv_rhs => rhs; rw [←law_const ρ (D:=D) (2*ε)]
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (ρ.nn D j)
  have h := hg.shift (-drum N D j)
  have h₁ := le_of_abs_le (ht.base h h ((shift_mass _ _).trans hr.read.cost) (hr.read.outer j))
  have h₂ := le_of_abs_le (ht.base h h ((shift_mass _ _).trans hr.live)
    (hr.wheel.shifted (drum N D j)))
  rw [map_sub,pair_sub] at h₁ h₂
  linarith only [h₁,h₂]

end
end Linnik2.Finch.Yarrow

namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]

theorem Budget.law_report (ht : Budget i R a b δ ε) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R δ f)
    (hp : Path D s i p) (hq : Path D u i q') (hu : u ≤ s)
    (hr : Review d₀ k b₀ D i P Y Ω W s u a b) :
    Report P Ω W (act (p i) f) (act (q' i) f - act (p i) f)
      (act (wave ρ D N) (act (q' i) f - act (p i) f)) f ε := by
  have hP := hp.shape i le_rfl
  have hQ := hq.shape i le_rfl
  have h := hf.act hP.symm hP.price (charge_pos i) ht.rad
  have j := hf.act hQ.symm hQ.price (charge_pos i) ht.rad
  have g := j.plus h.negative
  have c := g.act ((law_level ρ D N).even) (law_fare ρ) zero_lt_one
    (add_pos (mul_pos (charge_pos _) ht.rad) (mul_pos (charge_pos _) ht.rad))
  rw [one_mul,one_mul] at c
  have hx (x : ℝ) (h : 0 ≤ x) : Fennel.charge i*x ≤ total i x ∧
      Fennel.charge i*x+Fennel.charge i*x ≤ total i x ∧
      Fennel.charge i*x+(Fennel.charge i*x+Fennel.charge i*x) ≤ total i x := by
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
    (le_of_abs_le (ht.law_cross ρ hf hp hq hu hr.read)) (ht.law_twin ρ (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he,
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end
end Linnik2.Finch.Yarrow

namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
def lBlend (D : ℕ) (F G : ZMod N → ℝ) := F + wave ρ D N * (G-F)

lemma Level.lBlend (hf : Level D F) (hg : Level D G) : Level D (Yarrow.lBlend ρ D F G) :=
  hf.plus ((law_level ρ D N).times (hg.sub hf))

lemma lBlend_val [NeZero D] (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ x, G x ∈ Set.Icc (0:ℝ) 1) (x : ZMod N) :
    lBlend ρ D F G x ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 ≤ wave ρ D N x ∧ wave ρ D N x ≤ 1 := wave_unit ρ x
  simp only [lBlend,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr h.2) (hf x).1,mul_nonneg h.1 (hg x).1]
  linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr (hf x).2),
    mul_nonneg h.1 (sub_nonneg.mpr (hg x).2)]

lemma lBlend_pay [NeZero D] [NeZero (span D N)] (hf : Fare F b) (hg : Fare G b) :
    Fare (lBlend ρ D F G) (b+1*(b+b)) :=
  (Fare.rule N).add hf ((Fare.rule N).mul (law_fare ρ) ((Fare.rule N).sub hg hf))

lemma lBlend_eq (hf : Level D F) (hg : Level D G) (f : ZMod N → ℝ) :
    act (lBlend ρ D F G) f = act F f + act (wave ρ D N) (act G f - act F f) := by
  rw [lBlend,act_plus hf ((law_level ρ D N).times (hg.sub hf)),
    act_mul ((law_level ρ D N).even) (hg.sub hf).even,act_sub hg.even hf.even]

def lJoint (D : ℕ) (F G : ZMod N → ℝ) (x : ZMod N) :=
  (1-wave ρ D N x)*(2*F x-F x^2) + wave ρ D N x*(2*G x-G x^2)

lemma lJoint_eq (hf : Level D F) (hg : Level D G) (hp : Invariant (wheel D) W)
    (hw : ∀ x, 0 ≤ W x) (f : ZMod N → ℝ) :
    trace W f (lJoint ρ D F G) =
      2*pair W (f * act (lBlend ρ D F G) f) -
        defect W (act F f) (act G f - act F f)
          (act (wave ρ D N) (act G f - act F f)) := by
  let hV := law_level ρ D N
  have hU := hV.times (hg.sub hf)
  rw [←trace_eq (hf.lBlend ρ hg) hp hw,defect,←act_sub hg.even hf.even,
    ←act_mul hV.even (hg.sub hf).even,spectral hf hf hp hw,
    spectral hf hU hp hw,spectral (hg.sub hf) hU hp hw]
  simp only [trace,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [lJoint,lBlend,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring

end
end Linnik2.Finch.Yarrow

namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
theorem law_charge_trace [NeZero D] (p : Level D F) (q' : Level D G)
    (hp : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) (hq : ∀ x, G x ∈ Set.Icc (0:ℝ) 1)
    (hW : Invariant (wheel D) W) (hw : ∀ x, 0 ≤ W x)
    (h : Report P Ω W (act F f) (act G f - act F f)
      (act (wave ρ D N) (act G f - act F f)) f ε)
    (hn : ∀ x, 0 ≤ Ω x) (hP : pair P 1 ≤ R+ε) (hΩ : pair Ω 1 ≤ R)
    (hr : |pair ((P-Ω)-Ω*z) (act (lBlend ρ D F G) f)| ≤ ε)
    (hc : wsize Ω (z-f) ≤ δ) (hs : wsize W f ≤ 6)
    (he : ε ≤ 1) (hd : √(δ*7) ≤ ε) :
    trace W f (lJoint ρ D F G) ≤ 2.2043*R + 21*ε := by
  have ht := ((p.lBlend ρ q').contract hW hw (lBlend_val ρ hp hq) f).trans hs
  rw [lJoint_eq ρ p q' hW hw]
  rw [lBlend_eq ρ p q'] at hr ht ⊢
  exact h.bound hn hP hΩ hr hc ht he hd

lemma Level.lJoint (h : Level D F) (j : Level D G) :
    Level D (Yarrow.lJoint ρ D F G) := by
  have k := law_level ρ D N
  exact ⟨fun x => by simp only [Yarrow.lJoint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Yarrow.lJoint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}

variable [NeZero M₀]

theorem law_settle [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
    (hu : u ≤ s) (he : ε ≤ 1) (hd : √(δ*7) ≤ ε)
    (hb : Budget i R a b η ε) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R η f) (hp : Path D s i p) (hq : Path D u i q')
    (hF : Level D (p i)) (hG : Level D (q' i))
    (hp' : ∀ x, p i x ∈ Set.Icc (0:ℝ) 1) (hq' : ∀ x, q' i x ∈ Set.Icc (0:ℝ) 1)
    (hh : Area D M₀ P Ω W f z δ ε)
    (hr : ∀ χ : ZMod N → ℝ, χ ∈ Cube (ZMod N) 1 → Invariant (wheel D) χ → (∀ y, 0 ≤ χ y) →
      Review d₀ k b₀ D i (χ*P) (χ*Y) (χ*Ω) (χ*W) s u a b)
    (hl : Listens M₀ P Ω z (act (lBlend ρ D (p i) (q' i)) f) ε) :
    Enough M₀ W f (lJoint ρ D (p i) (q' i)) 2.2043 (21*ε) := by
  refine partial_trace (hF.lJoint ρ hG) hh.hw hh.hn hh.inv hh.wpos ?_
  intro S
  have hv : Invariant (wheel D) (arrayPaint S : ZMod N → ℝ) :=
    inv_widen hh.hw fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hh.hw.trans hh.hn) _ _)
  have hc : (arrayPaint S : ZMod N → ℝ) ∈ Cube (ZMod N) 1 := by
    refine Model.cube.mpr fun x => ?_
    rcases arrayPaint_values S x with hx|hx <;> simp [hx]
  have ht := hb.law_report ρ hb₀ hf hp hq hu (hr _ hc hv (array_nn S))
  exact law_charge_trace ρ hF hG hp' hq' (inv_times hv hh.inv)
    (fun x => mul_nonneg (array_nn _ _) (hh.wpos x)) ht
    (fun x => mul_nonneg (array_nn _ _) (hh.opos x)) (hh.cap S) (hh.value S)
    (hl S) (hh.close S) (hh.energy S) he hd

end
end Linnik2.Finch.Yarrow

namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
def lawSelect (p₀ : Lens s r μ) (q₀ : Lens u t μ) (i D : ℕ) : FieldAt :=
  fun x => lBlend ρ D (p₀.form i D x.modulus) (q₀.form i D x.modulus)

def lawScoreAt (p₀ : Lens s r μ) (q₀ : Lens u t μ) (i D : ℕ) : FieldAt :=
  fun x => lJoint ρ D (p₀.form i D x.modulus) (q₀.form i D x.modulus)

theorem stable_lBlend [NeZero D] (h : Family 𝒱 k V₀) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hp : Ready p₀ i) (hq : Ready q₀ i) :
    StableBound 𝒱 k (fun x => act (lawSelect ρ p₀ q₀ i D x) (V₀ x)) := by
  apply Family.stable
  refine h.act (b:=Fennel.charge i + 1*(Fennel.charge i + Fennel.charge i)) ?_ ?_
  · filter_upwards [(o.span (NeZero.pos D)).filter_mono hv] with x hx
    let : NeZero (span D x.modulus) := ⟨hx.ne'⟩
    exact ⟨((Level.lens p₀ i).lBlend ρ (Level.lens q₀ i)).even,
      lBlend_pay ρ ((hp D x.modulus).shape i le_rfl).price ((hq D x.modulus).shape i le_rfl).price⟩
  linarith only [charge_min i]

theorem law_armed [NeZero M₀] (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : Depth k) (h : Family 𝒱 (k+1) V₀)
    (hp : Ready p₀ i) (hq : Ready q₀ i) (hw : M₀ ∣ wheel r₀.factorial)
    (hη : 0 < η) :
    ∀ᶠ x in 𝒱, Listens M₀ (primeField x) (liveWeight x) (totalResidue x)
      (act (lawSelect ρ p₀ q₀ i r₀.factorial x) (V₀ x)) η :=
  read_portion hv (o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)) hw
    (stable_lBlend ρ h hv hp hq) hη

end
end Linnik2.Finch.Yarrow

namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
theorem law_limit [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (p₀ : Lens s r μ) (q₀ : Lens u t μ)
    (hs : s ≤ 1) (hu : u ≤ s) (hh : ζ₀ < s+u)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ j in ℱ, ∀ᶠ i : ℕ in atTop, ∀ᶠ r₀ : ℕ in atTop,
    ∀ M₀ [NeZero M₀], M₀ ∣ wheel r₀.factorial →
    ∀ᶠ x in 𝒱, Enough M₀ (fixedWeight r₀ x) (A₁ j x)
      (lawScoreAt ρ p₀ q₀ i r₀.factorial x) 2.2043 (21*η) := by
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
    law_armed ρ hv hk hf (p₀:=p₀) (q₀:=q₀) hp hq hw hη,hr τ hb.rad,
    (o₀.span h₁).filter_mono hv,(o₀.span (Nat.factorial_pos r₀)).filter_mono hv]
    with x hx hA hB hC hx₁ hx₂
  let : NeZero (span r₁.factorial x.modulus) := ⟨hx₁.ne'⟩
  let : NeZero (span r₀.factorial x.modulus) := ⟨hx₂.ne'⟩
  exact law_settle ρ (p:=fun j => p₀.form j r₀.factorial x.modulus)
    (q':=fun j => q₀.form j r₀.factorial x.modulus) (M₀:=M₀) (P:=primeField x) (Ω:=liveWeight x) (Y:=wide P₀ x) (W:=fixedWeight r₀ x)
    (z:=totalResidue x) (f:=A₁ j x) (s:=s) (u:=u) (D:=r₀.factorial)
    (d₀:=r₁.factorial) (k:=k+1) (b₀:=b₀) (N:=x.modulus) hu hη' hd hb hb₀ hC (hp r₀.factorial x.modulus) (hq r₀.factorial x.modulus)
    (Level.lens p₀ i) (Level.lens q₀ i) (p₀.bounds (D:=r₀.factorial) (N:=x.modulus) i) (q₀.bounds (D:=r₀.factorial) (N:=x.modulus) i) hA hx hB

end
end Linnik2.Finch.Yarrow

namespace Linnik2.Finch.Yarrow
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open Dahlia.Chosen
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {ζ₀ : ℝ} [Chosen ζ₀]

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Cardoon (Sym act act_sub scaled small)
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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
def lawSector (D : ℕ) (r t : ℝ) (x : ZMod N) :=
  (1-wave ρ D N x)*gate r (mean D x) + wave ρ D N x*gate t (mean D x)

lemma lawSector_nn [NeZero D] (r t : ℝ) (x : ZMod N) : 0 ≤ lawSector ρ D r t x := by
  have h : 0 ≤ wave ρ D N x ∧ wave ρ D N x ≤ 1 := wave_unit ρ x
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (gate_nn ..)) (mul_nonneg h.1 (gate_nn ..))

lemma lawSector_le [NeZero D] (p₀ : Lens s r μ) (q₀ : Lens u t μ)
    (hi : ScreenOp.lowFee i ≤ μ/2) (x : ZMod N) :
    (1-μ)*lawSector ρ D r t x ≤ lJoint ρ D (p₀.form i D N) (q₀.form i D N) x := by
  have h : 0 ≤ wave ρ D N x ∧ wave ρ D N x ≤ 1 := wave_unit ρ x
  unfold lawSector lJoint
  rw [mul_add,mul_left_comm (1-μ),mul_left_comm (1-μ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (gate_le p₀ hi x) (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left (gate_le q₀ hi x) h.1)

theorem exact_lawSector [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : ζ₀ < r+t) (he : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ M [NeZero M], M ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough M (fixedWeight q x) (A₁ j x)
        (lawSector ρ q.factorial r t) 2.2043 ν := by
  let η := min (ν/47) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/2 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  obtain ⟨s,u,h₁,hu,h₂,h₃,h₄⟩ := choose_window ht hr hh
  obtain ⟨p₀⟩ := lens_exists (h₁.trans hu) h₂ hs hη
  obtain ⟨q₀⟩ := lens_exists h₁ h₃ (hr.trans hs) hη
  filter_upwards [law_limit ρ h hv hk p₀ q₀ (h₂.le.trans hs) hu h₄ hη
    (hη'.trans (by norm_num))] with j hj
  obtain ⟨i,hi,hn⟩ := (hj.and (lowFee_tends.eventually (ge_mem_nhds (half_pos hη)))).exists
  filter_upwards [hi] with q hq
  intro M _ hw
  filter_upwards [hq M hw] with x hx
  exact hx.floor hη hη' hη'' (lawSector_le ρ (D:=q.factorial) (N:=x.modulus) p₀ q₀ hn)

end
end Linnik2.Finch.Yarrow
end

end

/- BlueGarden -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pine (Law wave wave_unit)
variable (ρ : Law)
open Finch.Pecan (gate)

open Finch.Dahlia (Pattern)
variable {P Q : Program} {c t : ℝ}

theorem Qualified.weighted (hP : Qualified P c) : WeightedCost ρ P c := by
  obtain ⟨hc,z,hz,he⟩ := hP
  let : Finch.Dahlia.Chosen c := ⟨z,hz,hc⟩
  intro r t ht hr hs hh ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  have eq (q X : ℕ) [NeZero X] :
      weightAt (tilted ρ P r t) q.factorial X =
        Finch.Yarrow.lawSector ρ q.factorial r t := by
    funext y
    rw [weightAt,tilted,selected_wave,he,profile_size,Finch.Yarrow.lawSector]
    rfl
  simp_rw [eq]
  exact Finch.Yarrow.exact_lawSector ρ h hv hk ht hr hs hh hν

theorem mixed_charge (hP : Qualified P c) (σ : Law)
    (hD : 1.5 < D) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    WeightedCost ρ (couple t P (shaped σ)) (t*c+(1-t)*D) :=
  (hP.couple_cost (shaped_qualified σ hD) ht).weighted ρ

end
end Linnik2.Blue

end

/- AcaciaUnits -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

lemma coprime_rows (f : ℕ → ℂ) :
    (∑ b : (ZMod Q)ˣ, f b.val.val) = ∑ x ∈ openNumerators Q, f x := by
  refine sum_bij (fun b _ => b.val.val) ?_ ?_ ?_ ?_
  · intro b _
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    rw [←ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact b.isUnit
  · intro a _ b _ h
    exact Units.ext (ZMod.val_injective Q h)
  · intro x hx
    obtain ⟨hx',hu⟩ := mem_filter.mp hx
    have hh : IsUnit (x:ZMod Q) := (ZMod.isUnit_iff_coprime x Q).mpr hu
    exact ⟨hh.unit,mem_univ _, (ZMod.val_natCast Q x).trans (Nat.mod_eq_of_lt (mem_range.mp hx'))⟩
  · intros
    rfl

def rebate (u : ℕ) : ℂ := (ArithmeticFunction.moebius u:ℂ) / u.totient

lemma rebate_norm (hu : Squarefree u) : ‖rebate u‖ = 1 / (u.totient:ℝ) := by
  have h : ‖(ArithmeticFunction.moebius u:ℂ)‖^2 = 1 := by
    rw [←norm_pow,show (ArithmeticFunction.moebius u:ℂ)^2=1 by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hu, norm_one]
  rw [rebate,norm_div,Complex.norm_natCast]
  congr 1
  nlinarith [norm_nonneg (ArithmeticFunction.moebius u:ℂ)]

lemma rebate_sum (hQ : Squarefree Q) (ha : a ∈ openNumerators Q) :
    (𝔼 b : (ZMod Q)ˣ, slotChar Q a b.val) = rebate Q := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient]
  unfold slotChar
  rw [coprime_rows (Q:=Q) (fun x : ℕ => phase ((x:ℝ)*((a:ℝ)/Q)))]
  have h := kernelCoeff_mean hQ (dvd_refl Q) ha
  simp only [kernelCoeff,←mul_sum] at h
  have hμ : (ArithmeticFunction.moebius Q:ℂ)^2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hQ
  have ht : (Q.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos Q)).ne'
  unfold rebate
  set Z := ∑ x ∈ openNumerators Q, phase ((x:ℝ)*((a:ℝ)/Q))
  field_simp at h ⊢
  linear_combination (ArithmeticFunction.moebius Q:ℂ) * h - Z * hμ

end
end Linnik2.Arcade

end

/- AcaciaTwist -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

lemma coprime_atom (hQ : Squarefree Q) (ha : a.Coprime Q) :
    (𝔼 b : (ZMod Q)ˣ, slotChar Q a b.val) = rebate Q := by
  have h : a % Q ∈ openNumerators Q := by
    rw [openNumerators,mem_filter,mem_range]
    exact ⟨Nat.mod_lt _ (NeZero.pos _), by simpa using ha⟩
  refine Eq.trans ?_ (rebate_sum hQ h)
  refine expect_congr rfl fun b _ => ?_
  rw [slotChar_std (dvd_refl Q),slotChar_std (dvd_refl Q),ZMod.natCast_mod]

variable [NeZero d] [NeZero u]
lemma side_atom (h : Squarefree u) (ha : a.Coprime u) :
    (𝔼 b : (ZMod u)ˣ, slotChar (d*u) a (↑(d*b.val.val):ZMod (d*u))) = rebate u := by
  refine Eq.trans ?_ (coprime_atom h ha)
  refine expect_congr rfl fun b _ => ?_
  rw [slotChar_natCast (dvd_refl (d*u)),slotChar]
  congr 1
  push_cast
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

end
end Linnik2.Arcade

end

/- AcaciaCRT -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

lemma sum_fibres {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]
    (f : A →* B) (hf : Function.Surjective f) (g : B → ℂ) :
    (𝔼 x, g (f x)) = 𝔼 y, g y := by
  have h (b : B) : (𝔼 x, g (f x*b)) = 𝔼 x, g (f x) := by
    obtain ⟨a,rfl⟩ := hf b
    exact Fintype.expect_equiv (Equiv.mulRight a) _ _ (fun x => by simp)
  have k (a : A) : (𝔼 b, g (f a*b)) = 𝔼 b, g b :=
    Fintype.expect_equiv (Equiv.mulLeft (f a)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 b, 𝔼 x, g (f x*b) := by simp only [h,expect_const univ_nonempty]
    _ = _ := by rw [expect_comm]; simp only [k,expect_const univ_nonempty]

lemma units_out {t q : ℕ} [NeZero t] [NeZero q] (h : t ∣ q) (b : (ZMod q)ˣ) :
    (ZMod.unitsMap h b).val = (↑b.val.val:ZMod t) := by
  change ZMod.castHom h (ZMod t) b.val = _
  exact (congrArg (ZMod.castHom h (ZMod t)) (ZMod.natCast_zmod_val b.val)).symm.trans
    (map_natCast _ _)

lemma out_out [NeZero d] [NeZero u] (h : d ∣ u) (k : u ∣ Q) (b : (ZMod Q)ˣ) :
    ZMod.unitsMap h (ZMod.unitsMap k b) = ZMod.unitsMap (h.trans k) b := by
  apply Units.ext
  rw [units_out,units_out]
  have e := ZMod.natCast_zmod_val (ZMod.unitsMap k b).val
  rw [units_out k b] at e
  rw [units_out (h.trans k) b]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (((ZMod.natCast_eq_natCast_iff ..).mp e).of_dvd h)

def branch (hd : d ∣ Q) (hu : u ∣ Q) :=
  (ZMod.unitsMap hd).prod (ZMod.unitsMap hu)

lemma branch_onto [NeZero d] [NeZero u] (hd : d ∣ Q) (hu : u ∣ Q)
    (hc : d.Coprime u) : Function.Surjective (branch hd hu) := by
  rintro ⟨a,b⟩
  obtain ⟨r,ha,hb⟩ := Nat.chineseRemainder hc a.val.val b.val.val
  have h₁ : (r:ZMod d) = a.val :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ha).trans (ZMod.natCast_zmod_val _)
  have h₂ : (r:ZMod u) = b.val :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hb).trans (ZMod.natCast_zmod_val _)
  have hv : IsUnit (r:ZMod (d*u)) := by
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_mul_iff_right,←ZMod.isUnit_iff_coprime,
      ←ZMod.isUnit_iff_coprime,h₁,h₂]
    exact ⟨a.isUnit,b.isUnit⟩
  have hk := hc.mul_dvd_of_dvd_of_dvd hd hu
  obtain ⟨v,hv'⟩ := ZMod.unitsMap_surjective hk hv.unit
  have ht : ((ZMod.unitsMap hk v).val) = (r:ZMod (d*u)) := congrArg Units.val hv'
  rw [units_out] at ht
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp ht
  refine ⟨v,Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · exact (units_out hd v).trans (((ZMod.natCast_eq_natCast_iff ..).mpr
      (hh.of_dvd (dvd_mul_right _ _))).trans h₁)
  exact (units_out hu v).trans (((ZMod.natCast_eq_natCast_iff ..).mpr
      (hh.of_dvd (dvd_mul_left _ _))).trans h₂)

end
end Linnik2.Arcade

end

/- AcaciaPrism -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable [NeZero d] [NeZero u] [NeZero v]

def nexus (hd : d ∣ Q) (hu : u ∣ Q) (hv : v ∣ Q) :=
  (ZMod.unitsMap hd).prod (branch hu hv)

lemma nexus_onto (hd : d ∣ Q) (hu : u ∣ Q) (hv : v ∣ Q) (h : d.Coprime u)
    (j : d.Coprime v) (k : u.Coprime v) : Function.Surjective (nexus hd hu hv) := by
  rintro ⟨a,b,c⟩
  obtain ⟨r,hr⟩ := branch_onto (dvd_mul_right u v) (dvd_mul_left v u) k (b,c)
  have hl := k.mul_dvd_of_dvd_of_dvd hu hv
  obtain ⟨e,he⟩ := branch_onto hd hl (h.mul_right j) (a,r)
  have h₀ : ZMod.unitsMap hd e = a := congrArg Prod.fst he
  refine ⟨e,Prod.ext h₀ ?_⟩
  have h₁ : ZMod.unitsMap hl e = r := congrArg Prod.snd he
  rw [←h₁] at hr
  simpa only [nexus,branch,MonoidHom.prod_apply,out_out] using hr

lemma nexus_exp (hd : d ∣ Q) (hu : u ∣ Q) (hv : v ∣ Q) (h : d.Coprime u)
    (j : d.Coprime v) (k : u.Coprime v)
    (F : (ZMod d)ˣ → (ZMod u)ˣ → ℂ) (G : (ZMod d)ˣ → (ZMod v)ˣ → ℂ) :
    (𝔼 b : (ZMod Q)ˣ, F (ZMod.unitsMap hd b) (ZMod.unitsMap hu b) *
      G (ZMod.unitsMap hd b) (ZMod.unitsMap hv b)) =
      𝔼 t, (𝔼 x, F t x) * 𝔼 y, G t y := by
  refine (sum_fibres _ (nexus_onto hd hu hv h j k)
    (fun z => F z.1 z.2.1 * G z.1 z.2.2)).trans ?_
  simp only [←univ_product_univ,expect_product,←mul_expect,←expect_mul]

def glue (h : d.Coprime u) (x : ZMod d) (y : ZMod u) :=
  (ZMod.chineseRemainder h).symm (x,y)

omit [NeZero d] [NeZero u] in
lemma glue_cast (h : d.Coprime u) (a : ℕ) :
    glue h (a:ZMod d) (a:ZMod u) = (a:ZMod (d*u)) := by
  apply (ZMod.chineseRemainder h).injective
  rw [glue,RingEquiv.apply_symm_apply,map_natCast]
  rfl

lemma glue_out (h : d.Coprime u) (hd : d ∣ Q) (hu : u ∣ Q)
    (he : d*u ∣ Q) (b : (ZMod Q)ˣ) :
    glue h (ZMod.unitsMap hd b).val (ZMod.unitsMap hu b).val = (ZMod.unitsMap he b).val := by
  rw [units_out,units_out,glue_cast,units_out]

end
end Linnik2.Arcade

end

/- AcaciaPrune -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

def band (q : ℕ) [NeZero q] (f : ℕ → ℂ) (t : ZMod q) :=
  ∑ a ∈ openNumerators q, f a * slotChar q a t

variable [NeZero d] [NeZero u]
omit [NeZero d] [NeZero u] in
lemma glue_shift (h : d.Coprime u) (x y : ZMod d) (a b : ZMod u) :
    glue h (x+y) (a+b) = glue h x a + glue h y b := by
  exact map_add (ZMod.chineseRemainder h).symm (x,a) (y,b)

def cut (h : d.Coprime u) (x : ZMod d) := glue h x 0

omit [NeZero d] in
lemma cut_add (h : d.Coprime u) (x : ZMod d) (a : (ZMod u)ˣ) :
    glue h x ((d:ZMod u)*a.val) = cut h x + (↑(d*a.val.val):ZMod (d*u)) := by
  rw [cut,← glue_cast h (d*a.val.val),←glue_shift]
  simp only [Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,zero_add,ZMod.natCast_zmod_val]

lemma prune_atom (h : d.Coprime u) (hs : Squarefree u) (ha : a ∈ openNumerators (d*u))
    (x : ZMod d) (t : ZMod (d*u)) :
    (𝔼 b : (ZMod u)ˣ, slotChar (d*u) a (glue h x b.val + t)) =
      rebate u * slotChar (d*u) a (cut h x+t) := by
  have h₀ : IsUnit (d:ZMod u) := (ZMod.isUnit_iff_coprime ..).mpr h
  refine Eq.trans ((Fintype.expect_equiv (Equiv.mulLeft h₀.unit)
    (fun b => slotChar (d*u) a (glue h x ((d:ZMod u)*b.val)+t))
    (fun b => slotChar (d*u) a (glue h x b.val+t)) (fun _ => rfl)).symm) ?_
  rw [←side_atom (d:=d) hs (Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2).2,
    expect_mul]
  refine expect_congr rfl fun b _ => ?_
  rw [cut_add,add_comm (cut h x),add_assoc,slotChar_add (dvd_refl (d*u))]

lemma prune (h : d.Coprime u) (hs : Squarefree u) (f : ℕ → ℂ)
    (x : ZMod d) (t : ZMod (d*u)) :
    (𝔼 b : (ZMod u)ˣ, band (d*u) f (glue h x b.val + t)) =
      rebate u * band (d*u) f (cut h x+t) := by
  rw [band, mul_sum]
  simp only [band,expect_sum_comm,←mul_expect]
  refine sum_congr rfl fun a ha => ?_
  rw [prune_atom h hs ha,mul_left_comm]

end
end Linnik2.Arcade

end

/- AcaciaAlias -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable [NeZero d] [NeZero u] [NeZero v]
lemma mixed_band (hu : d*u ∣ Q) (hv : d*v ∣ Q) (h : d.Coprime u)
    (j : d.Coprime v) (k : u.Coprime v)
    (F : ZMod (d*u) → ℂ) (G : ZMod (d*v) → ℂ) :
    (𝔼 b : (ZMod Q)ˣ, F (ZMod.unitsMap hu b).val * G (ZMod.unitsMap hv b).val) =
      𝔼 b : (ZMod d)ˣ, (𝔼 x : (ZMod u)ˣ, F (glue h b.val x.val)) *
        𝔼 y : (ZMod v)ˣ, G (glue j b.val y.val) := by
  have hd := (dvd_mul_right d u).trans hu
  have ha := (dvd_mul_left u d).trans hu
  have hb := (dvd_mul_left v d).trans hv
  refine Eq.trans ?_ (nexus_exp hd ha hb h j k (fun b x => F (glue h b.val x.val))
    (fun b y => G (glue j b.val y.val)))
  simp only [glue_out h hd ha hu,glue_out j hd hb hv]

lemma reflect_mean (f : I → ℂ) : (𝔼 i, conj (f i)) = conj (𝔼 i, f i) := by
  simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

theorem reduce_pair (hu : d*u ∣ Q) (hv : d*v ∣ Q) (h : d.Coprime u)
    (j : d.Coprime v) (k : u.Coprime v) (hs : Squarefree Q)
    (f g : ℕ → ℂ) (x : ZMod (d*u)) (y : ZMod (d*v)) :
    (𝔼 b : (ZMod Q)ˣ, band (d*u) f ((ZMod.unitsMap hu b).val + x) *
      conj (band (d*v) g ((ZMod.unitsMap hv b).val + y))) =
      rebate u * conj (rebate v) *
        𝔼 b : (ZMod d)ˣ, band (d*u) f (cut h b.val+x) *
          conj (band (d*v) g (cut j b.val+y)) := by
  refine (mixed_band hu hv h j k (fun t => band (d*u) f (t+x))
    (fun t => conj (band (d*v) g (t+y)))).trans ?_
  rw [mul_expect]
  refine expect_congr rfl fun b _ => ?_
  rw [reflect_mean, prune h (hs.squarefree_of_dvd ((dvd_mul_left u d).trans hu)),
    prune j (hs.squarefree_of_dvd ((dvd_mul_left v d).trans hv)),map_mul]
  ring

end
end Linnik2.Arcade

end

/- AcaciaDensity -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable [NeZero d] [NeZero u]
def Covered {X : Type} [Fintype X] (s : I → X) (B : ℝ) :=
  ∀ F : X → ℝ, (∀ x, 0 ≤ F x) → (𝔼 i, F (s i)) ≤ B * 𝔼 x, F x

lemma inject_cover {X : Type} [Fintype X] [Nonempty X] (s : I → X) (hs : Function.Injective s) :
    Covered s ((Fintype.card X:ℝ)/Fintype.card I) := by
  intro F hF
  have hl : ∑ i, F (s i) ≤ ∑ x, F x := by
    rw [←sum_image hs.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hF x)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    div_mul_div_comm, mul_comm _ (Fintype.card X:ℝ), mul_div_mul_left _
      _ (by positivity : (Fintype.card X:ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right hl (by positivity)

lemma unit_cover :
    Covered (fun b : (ZMod d)ˣ => b.val) ((d:ℝ)/d.totient) := by
  simpa only [ZMod.card_units_eq_totient,ZMod.card] using
    inject_cover (fun b : (ZMod d)ˣ => b.val) (fun _ _ h => Units.ext h)

def side (h : d.Coprime u) (t : ZMod (d*u)) := (ZMod.chineseRemainder h t).2

omit [NeZero u] in
lemma glue_avg (h : d.Coprime u) (t : ZMod (d*u)) (F : ZMod (d*u) → ℝ) :
    (𝔼 b : ZMod d, F (cut h b+t)) = 𝔼 b : ZMod d, F (glue h b (side h t)) := by
  refine Fintype.expect_equiv (Equiv.addRight (ZMod.chineseRemainder h t).1) _ _ fun b => ?_
  refine congrArg F ((ZMod.chineseRemainder h).injective ?_)
  simp [cut,glue,side]
  exact Prod.ext rfl (zero_add _)

lemma cover_cut {B : ℝ} {s : I → ZMod (d*u)} (h : d.Coprime u)
    (hs : Covered (fun i => side h (s i)) B) :
    Covered (fun t : I × (ZMod d)ˣ => cut h t.2.val + s t.1) ((d:ℝ)/d.totient*B) := by
  intro F hF
  rw [←univ_product_univ,expect_product]
  refine (expect_le_expect (fun i _ =>
    unit_cover (fun x : ZMod d => F (cut h x + s i)) (fun _ => hF _))).trans ?_
  simp only [glue_avg,←mul_expect,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : (𝔼 b, F b) = 𝔼 y, 𝔼 x, F (glue h x y) := by
    refine (Fintype.expect_equiv (ZMod.chineseRemainder h).toEquiv F
      (fun t => F (glue h t.1 t.2)) (fun x => by simp [glue])).trans ?_
    rw [←univ_product_univ,expect_product,expect_comm]
  rw [he]
  exact hs (fun y => 𝔼 x, F (glue h x y)) (fun _ => expect_nonneg fun _ _ => hF _)

end
end Linnik2.Arcade

end

/- AcaciaCycle -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

lemma orbit_tile {X : Type} (a : ℕ → X) (ha : ∀ i j, a (i+j*n) = a i)
    (r : ℕ) [NeZero r] (f : X → ℝ) :
    (𝔼 i : Fin (r*n), f (a i.val)) = 𝔼 i : Fin n, f (a i.val) := by
  refine (Fintype.expect_equiv finProdFinEquiv
    (fun p : Fin r × Fin n => f (a (finProdFinEquiv p).val))
    (fun i : Fin (r*n) => f (a i.val)) (fun _ => rfl)).symm.trans ?_
  rw [←univ_product_univ,expect_product]
  have e (j : Fin r) (i : Fin n) :
      a (finProdFinEquiv (j,i)).val = a i.val := by
    change a (i.val+n*j.val) = _
    rw [Nat.mul_comm,ha]
  simp only [e,expect_const univ_nonempty]

lemma power_cover {X : Type} [Monoid X] [Fintype X] [NeZero n] (z : X)
    (h : z^n = 1) (p : X ≃ X) :
    Covered (fun i : Fin n => p (z^i.val)) ((Fintype.card X:ℝ) / orderOf z) := by
  intro f hf
  have hh : Function.Injective (fun i : Fin (orderOf z) => p (z^i.val)) := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x:=z) i.isLt j.isLt (p.injective e))
  have he (i j : ℕ) : p (z^(i+j*orderOf z)) = p (z^i) := by
    rw [pow_add,Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow,mul_one]
  have hs := inject_cover _ hh f hf
  rw [Fintype.card_fin] at hs
  obtain ⟨r,hr⟩ := orderOf_dvd_of_pow_eq_one h
  have hn : 0 < n := NeZero.pos n
  have hb : r ≠ 0 := fun e => by rw [hr,e,mul_zero] at hn; omega
  let : NeZero r := ⟨hb⟩
  rw [hr,Nat.mul_comm]
  exact (orbit_tile (fun k => p (z^k)) he r f).le.trans hs

lemma spark_cover [NeZero n] (h : (2:ZMod Q)^n = 1) (p : ZMod Q ≃ ZMod Q) :
    Covered (fun i : Fin n => p (spark i)) ((Q:ℝ)/tailOrder Q) := by
  have hu : IsUnit (2:ZMod Q) := by
    have hh : (2:ZMod Q)^(n-1)*2 = 1 := by
      rw [←pow_succ,Nat.sub_add_cancel (NeZero.pos n),h]
    exact ⟨⟨2,2^(n-1),(mul_comm ..).trans hh,hh⟩,rfl⟩
  have he := power_cover _ h (hu.unit.mulRight.trans p)
  rw [ZMod.card] at he
  simp only [spark,pow_succ,tailOrder]
  exact he

end
end Linnik2.Arcade

end

/- AcaciaPay -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

def capital (q : ℕ) (f : ℕ → ℂ) := ∑ a ∈ openNumerators q, ‖f a‖^2

theorem band_mass (f : ℕ → ℂ) :
    (𝔼 x : ZMod Q, ‖band Q f x‖^2) = capital Q f := by
  let k (q a : ℕ) := if q=Q then f a else 0
  have h (x : ZMod Q) : band Q f x = synth Q k x := by
    simp only [synth,band,k,ite_mul,zero_mul,←ite_sum_zero,sum_ite_eq',
      Nat.mem_divisors_self Q (NeZero.ne _),ite_true]
  simp_rw [h]
  rw [synth_norm,sum_eq_single_of_mem Q (Nat.mem_divisors_self _ (NeZero.ne _))]
  · simp [k,capital]
  intro b _ hb
  simp [k,hb]

lemma cover_cross {J K : Type} [Fintype J] [Fintype K]
    {s : I → J} {t : I → K} {A B : ℝ}
    (ha : Covered s A) (hb : Covered t B) (f : J → ℂ) (g : K → ℂ) :
    ‖𝔼 i, f (s i) * conj (g (t i))‖ ≤
      √(A * 𝔼 j, ‖f j‖^2) * √(B * 𝔼 k, ‖g k‖^2) := by
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  have he := expect_mul_sq_le_sq_mul_sq univ (fun i => ‖f (s i)‖) (fun i => ‖g (t i)‖)
  have hf := ha (fun j => ‖f j‖^2) (fun _ => sq_nonneg _)
  have hg := hb (fun k => ‖g k‖^2) (fun _ => sq_nonneg _)
  rw [←sqrt_mul ((expect_nonneg fun i _ => sq_nonneg _).trans hf)]
  exact le_sqrt_of_sq_le (he.trans (mul_le_mul hf hg (expect_nonneg fun i _ => sq_nonneg _)
    ((expect_nonneg fun i _ => sq_nonneg _).trans hf)))

end
end Linnik2.Arcade

end

/- AcaciaCross -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

def offset {q : ℕ} [NeZero q] (h : q ∣ Q) (t : I → ZMod q)
    (f : ℕ → ℂ) (i : I) (b : (ZMod Q)ˣ) :=
  band q f ((ZMod.unitsMap h b).val + t i)

def share (d u : ℕ) (A : ℝ) (f : ℕ → ℂ) :=
  (1 / (u.totient:ℝ)) * √((d:ℝ) / d.totient * A * capital (d*u) f)

variable [NeZero d] [NeZero u] [NeZero v]
theorem pair_cost (hu : d*u ∣ Q) (hv : d*v ∣ Q) (h : d.Coprime u)
    (j : d.Coprime v) (k : u.Coprime v) (hs : Squarefree Q)
    (f g : ℕ → ℂ) {x : I → ZMod (d*u)} {y : I → ZMod (d*v)} {A B : ℝ}
    (hx : Covered (fun i => side h (x i)) A)
    (hy : Covered (fun i => side j (y i)) B) :
    ‖𝔼 i, 𝔼 b, offset hu x f i b * conj (offset hv y g i b)‖ ≤
      share d u A f * share d v B g := by
  have hf := cover_cross (cover_cut h hx) (cover_cut j hy) (band (d*u) f) (band (d*v) g)
  rw [←univ_product_univ,expect_product,band_mass,band_mass] at hf
  simp only [offset,reduce_pair hu hv h j k hs,←mul_expect,norm_mul,Complex.norm_conj,
    rebate_norm (hs.squarefree_of_dvd ((dvd_mul_left u d).trans hu)),
    rebate_norm (hs.squarefree_of_dvd ((dvd_mul_left v d).trans hv))]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq ?_
  unfold share
  ring

end
end Linnik2.Arcade

end

/- AcaciaShift -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable [NeZero d] [NeZero u] [NeZero v] [NeZero n]

def blaze (neg : Bool) (i : Fin n) : ZMod Q :=
  if neg then -spark i else spark i

omit [NeZero d] [NeZero u] [NeZero n] in
lemma spark_side (h : d.Coprime u) (i : Fin n) :
    side h (spark i) = spark i := by
  simp [side,spark,map_ofNat,Prod.snd_ofNat]

omit [NeZero d] [NeZero u] [NeZero n] in
lemma blaze_side (h : d.Coprime u) (neg : Bool) (i : Fin n) :
    side h (blaze neg i) = blaze neg i := by
  cases neg <;> simp [blaze,side,spark,map_ofNat,Prod.snd_ofNat]

omit [NeZero Q] [NeZero d] in
lemma blaze_cover (w : Wide Q n) (hu : d*u ∣ Q) (h : d.Coprime u) (neg : Bool) :
    Covered (fun i : Fin n => side h (blaze neg i)) ((u:ℝ)/tailOrder u) := by
  have he : (2 : ZMod u)^n = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (w.cycle.of_dvd ((dvd_mul_left u d).trans hu))
  simp only [blaze_side]
  cases neg
  · exact spark_cover he (Equiv.refl _)
  · exact spark_cover he (Equiv.neg _)

theorem blaze_cost (w : Wide Q n) (hu : d*u ∣ Q) (hv : d*v ∣ Q)
    (h : d.Coprime u) (j : d.Coprime v) (k : u.Coprime v)
    (f g : ℕ → ℂ) (m l : Bool) :
    ‖𝔼 i : Fin n, 𝔼 b, offset hu (blaze m) f i b * conj (offset hv (blaze l) g i b)‖ ≤
      share d u ((u:ℝ)/tailOrder u) f * share d v ((v:ℝ)/tailOrder v) g :=
  pair_cost hu hv h j k w.sq f g (blaze_cover w hu h m) (blaze_cover w hv j l)

end
end Linnik2.Arcade

end

/- AcaciaLevels -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

def Harmonic (F : I → ZMod Q → ℂ) : Prop :=
  ∀ i, ∃ f : ℕ → ℂ, F i = band Q f

variable [NeZero d] [NeZero u] [NeZero v]
def projected (h : d.Coprime u) (F : I → ZMod (d*u) → ℂ) :=
  𝔼 i, 𝔼 b : (ZMod d)ˣ, ‖F i (cut h b.val)‖^2

theorem levels (hu : d*u ∣ Q) (hv : d*v ∣ Q) (h : d.Coprime u) (j : d.Coprime v)
    (k : u.Coprime v) (hs : Squarefree Q)
    {F : I → ZMod (d*u) → ℂ} {G : I → ZMod (d*v) → ℂ}
    (hf : Harmonic F) (hg : Harmonic G) :
    (𝔼 i, 𝔼 b : (ZMod Q)ˣ, F i (ZMod.unitsMap hu b).val * conj (G i (ZMod.unitsMap hv b).val)) =
      rebate u * conj (rebate v) *
        𝔼 i, 𝔼 b : (ZMod d)ˣ, F i (cut h b.val) * conj (G i (cut j b.val)) := by
  rw [mul_expect]
  refine expect_congr rfl fun i _ => ?_
  obtain ⟨f,ef⟩ := hf i
  obtain ⟨g,eg⟩ := hg i
  rw [ef,eg]
  simpa only [add_zero] using reduce_pair hu hv h j k hs f g 0 0

def debit (h : d.Coprime u) (F : I → ZMod (d*u) → ℂ) :=
  (1 / (u.totient:ℝ)) * √(projected h F)

theorem debit_cost (hu : d*u ∣ Q) (hv : d*v ∣ Q) (h : d.Coprime u) (j : d.Coprime v)
    (k : u.Coprime v) (hs : Squarefree Q)
    {F : I → ZMod (d*u) → ℂ} {G : I → ZMod (d*v) → ℂ}
    (hf : Harmonic F) (hg : Harmonic G) :
    ‖𝔼 i, 𝔼 b : (ZMod Q)ˣ, F i (ZMod.unitsMap hu b).val *
      conj (G i (ZMod.unitsMap hv b).val)‖ ≤ debit h F * debit j G := by
  rw [levels hu hv h j k hs hf hg,norm_mul,norm_mul,Complex.norm_conj,
    rebate_norm (hs.squarefree_of_dvd ((dvd_mul_left u d).trans hu)),
    rebate_norm (hs.squarefree_of_dvd ((dvd_mul_left v d).trans hv))]
  have tt : Covered (fun x : I × (ZMod d)ˣ => x) 1 :=
    fun _ _ => by rw [one_mul]
  have he := cover_cross tt tt (fun x => F x.1 (cut h x.2.val)) (fun x => G x.1 (cut j x.2.val))
  simp only [one_mul,←univ_product_univ,expect_product] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  unfold debit projected
  ring

end
end Linnik2.Arcade

end

/- AcaciaTable -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable {S : Finset ℕ}
structure Prices (S : Finset ℕ) (F : (q : ℕ) → I → ZMod q → ℂ) (P : ℕ → ℕ → ℝ) : Prop where
  harmonic : ∀ {q} [NeZero q], q ∈ S → Harmonic (F q)
  bound : ∀ {d u} [NeZero d] [NeZero u], d*u ∈ S → ∀ h : d.Coprime u,
    debit h (F (d*u)) ≤ P (d*u) d

variable {F : (q : ℕ) → I → ZMod q → ℂ} {P : ℕ → ℕ → ℝ}

lemma debit_nonneg [NeZero d] [NeZero u] (h : d.Coprime u) (f : I → ZMod (d*u) → ℂ) :
    0 ≤ debit h f := by unfold debit; positivity

lemma Prices.unit_pair (w : Prices S F P) (hs : Squarefree Q) (hd : S ⊆ Q.divisors)
    (hq : q ∈ S) (hr : r ∈ S) :
    ‖𝔼 i, 𝔼 b : (ZMod Q)ˣ, F q i b.val.cast * conj (F r i b.val.cast)‖ ≤
      P q (q.gcd r) * P r (q.gcd r) := by
  have eqv : ∃ d u v : ℕ, q = d*u ∧ r = d*v ∧ q.gcd r = d ∧ u.Coprime v := by
    have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (hd hq)) (NeZero.pos _)
    exact ⟨_,_,_,(Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm,
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm,rfl,
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hp)⟩
  obtain ⟨d,u,v,rfl,rfl,e,k⟩ := eqv
  rw [e]
  have hu := Nat.dvd_of_mem_divisors (hd hq)
  have hv := Nat.dvd_of_mem_divisors (hd hr)
  have h := Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd hu)
  have j := Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd hv)
  let : NeZero d := ⟨ne_zero_of_dvd_ne_zero hs.ne_zero ((dvd_mul_right d u).trans hu)⟩
  let : NeZero u := ⟨ne_zero_of_dvd_ne_zero hs.ne_zero ((dvd_mul_left u d).trans hu)⟩
  let : NeZero v := ⟨ne_zero_of_dvd_ne_zero hs.ne_zero ((dvd_mul_left v d).trans hv)⟩
  refine (debit_cost hu hv h j k hs (w.harmonic hq) (w.harmonic hr)).trans ?_
  exact mul_le_mul (w.bound hq h) (w.bound hr j) (debit_nonneg _ _)
    ((debit_nonneg _ _).trans (w.bound hq h))

end
end Linnik2.Arcade

end

/- AcaciaTotal -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable {S : Finset ℕ}
variable {F : (q : ℕ) → I → ZMod q → ℂ} {P : ℕ → ℕ → ℝ}

lemma real_mean (f : I → ℝ) : ((𝔼 i, f i : ℝ):ℂ) = 𝔼 i, (f i:ℂ) :=
  RCLike.ofReal_expect (K:=ℂ) _ _

lemma cross_mass {J : Type} [Fintype J] (x : ℕ → I → J → ℂ) (C : ℕ → ℕ → ℝ)
    (h : ∀ q ∈ S, ∀ r ∈ S, ‖𝔼 i, 𝔼 b, x q i b * conj (x r i b)‖ ≤ C q r) :
    (𝔼 i, 𝔼 b, ‖∑ q ∈ S, x q i b‖^2) ≤ ∑ q ∈ S, ∑ r ∈ S, C q r := by
  have ht : 0 ≤ 𝔼 i, 𝔼 b, ‖∑ q ∈ S, x q i b‖^2 :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  rw [←abs_of_nonneg ht,←Real.norm_eq_abs,←Complex.norm_real]
  simp only [real_mean,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum,expect_sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_)
  exact sum_le_sum (h q hq)

theorem Prices.total (w : Prices S F P) (hs : Squarefree Q) (hd : S ⊆ Q.divisors) :
    (𝔼 i, 𝔼 b : (ZMod Q)ˣ, ‖∑ q ∈ S, F q i b.val.cast‖^2) ≤
      ∑ q ∈ S, ∑ r ∈ S, P q (q.gcd r) * P r (q.gcd r) := by
  exact cross_mass (fun q i (b : (ZMod Q)ˣ) => F q i b.val.cast)
    (fun q r => P q (q.gcd r)*P r (q.gcd r)) fun _ hq _ hr => w.unit_pair hs hd hq hr

omit [NeZero Q] in
lemma Prices.nonneg (w : Prices S F P) (hs : Squarefree Q) (hd : S ⊆ Q.divisors)
    (hq : q ∈ S) (e : d ∣ q) : 0 ≤ P q d := by
  obtain ⟨u,rfl⟩ := e
  have hu := Nat.dvd_of_mem_divisors (hd hq)
  let : NeZero d := ⟨ne_zero_of_dvd_ne_zero hs.ne_zero ((dvd_mul_right d u).trans hu)⟩
  let : NeZero u := ⟨ne_zero_of_dvd_ne_zero hs.ne_zero ((dvd_mul_left u d).trans hu)⟩
  exact (debit_nonneg _ _).trans (w.bound hq (Nat.coprime_of_squarefree_mul
    (hs.squarefree_of_dvd hu)))

end
end Linnik2.Arcade

end

/- AcaciaClique -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable {S : Finset ℕ}
variable {F : (q : ℕ) → I → ZMod q → ℂ} {P : ℕ → ℕ → ℝ}

def entry (P : ℕ → ℕ → ℝ) (d q : ℕ) := if d ∣ q then P q d else 0

def plan (P : ℕ → ℕ → ℝ) (d q r : ℕ) :=
  if q=r ∧ d≠q then 0 else entry P d q * entry P d r

def clique (S : Finset ℕ) (P : ℕ → ℕ → ℝ) (d : ℕ) :=
  (∑ q ∈ S, entry P d q)^2 - ∑ q ∈ S, if d=q then 0 else (entry P d q)^2

lemma clique_eq (P : ℕ → ℕ → ℝ) (d : ℕ) :
    clique S P d = ∑ q ∈ S, ∑ r ∈ S, plan P d q r := by
  unfold clique
  rw [sq,sum_mul,←sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [mul_sum]
  have he : (if d=q then 0 else (entry P d q)^2) =
      ∑ r ∈ S, if q=r ∧ d≠q then entry P d q * entry P d r else 0 := by
    rw [sum_eq_single_of_mem q hq]
    · by_cases h : d=q <;> simp [h,sq]
    intro r _ hr
    simp [Ne.symm hr]
  rw [he,←sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  unfold plan
  split <;> simp

omit [NeZero Q] in
lemma Prices.major (w : Prices S F P) (hs : Squarefree Q) (hd : S ⊆ Q.divisors)
    (hq : q ∈ S) (hr : r ∈ S) :
    P q (q.gcd r) * P r (q.gcd r) ≤ ∑ d ∈ Q.divisors, plan P d q r := by
  have hl := Nat.gcd_dvd_left q r
  have hh := Nat.gcd_dvd_right q r
  have hm := Nat.mem_divisors.mpr ⟨hl.trans (Nat.dvd_of_mem_divisors (hd hq)),hs.ne_zero⟩
  have hne : ¬(q=r ∧ q.gcd r ≠ q) := by
    rintro ⟨rfl,h⟩
    simp at h
  have hn (d x : ℕ) (hx : x ∈ S) : 0 ≤ entry P d x := by
    unfold entry
    split_ifs with he
    · exact w.nonneg hs hd hx he
    exact le_rfl
  have hp (d : ℕ) (_ : d ∈ Q.divisors) : 0 ≤ plan P d q r :=
    ite_nonneg le_rfl (mul_nonneg (hn _ _ hq) (hn _ _ hr))
  simpa only [plan,ite_eq_right hne,entry,ite_eq_left hl,ite_eq_left hh] using single_le_sum hp hm

theorem Prices.clusters (w : Prices S F P) (hs : Squarefree Q) (hd : S ⊆ Q.divisors) :
    (𝔼 i, 𝔼 b : (ZMod Q)ˣ, ‖∑ q ∈ S, F q i b.val.cast‖^2) ≤
      ∑ d ∈ Q.divisors, clique S P d := by
  refine (w.total hs hd).trans ?_
  simp_rw [clique_eq]
  rw [sum_comm (s:=Q.divisors)]
  refine sum_le_sum fun q hq => ?_
  rw [sum_comm (s:=Q.divisors)]
  exact sum_le_sum fun _ hr => w.major hs hd hq hr

end
end Linnik2.Arcade

end

/- AcaciaTap -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

def sieveKernel (Q : ℕ) [NeZero Q] := band Q (fun _ => 1)

lemma kernel_mass : (𝔼 x : ZMod Q, ‖sieveKernel Q x‖^2) = (Q.totient:ℝ) := by
  have ht := coprime_rows (Q:=Q) (fun _ => 1)
  simp only [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,mul_one] at ht
  have he : (openNumerators Q).card = Q.totient := by exact_mod_cast ht.symm
  simp [sieveKernel,band_mass,capital,he]

lemma kernel_atom (ha : a.Coprime Q) :
    (𝔼 x : ZMod Q, slotChar Q a x * conj (sieveKernel Q x)) = 1 := by
  have h : a % Q ∈ openNumerators Q := by
    rw [openNumerators,mem_filter,mem_range]
    exact ⟨Nat.mod_lt _ (NeZero.pos _), by simpa using ha⟩
  have e (x : ZMod Q) : slotChar Q a x = slotChar Q (a % Q) x := by
    rw [slotChar_std (dvd_refl Q),slotChar_std (dvd_refl Q),ZMod.natCast_mod]
  simp only [sieveKernel,band,one_mul,map_sum,mul_sum,expect_sum_comm]
  rw [sum_eq_single_of_mem _ h]
  · simp [e,orth (dvd_refl Q) (dvd_refl Q) h h]
  intro b hb hb'
  simp [e,orth (dvd_refl Q) (dvd_refl Q) h hb,Ne.symm hb']

variable [NeZero d] [NeZero u]

lemma tap_char (z : ZMod u) (a : ℕ) :
    slotChar (d*u) a (↑(d*z.val):ZMod (d*u)) = slotChar u a z := by
  rw [slotChar_natCast (dvd_refl (d*u)),slotChar]
  congr 1
  push_cast
  have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

lemma tap_kernel (f : ℕ → ℂ) (x : ZMod (d*u)) :
    (𝔼 z : ZMod u, band (d*u) f (x+↑(d*z.val)) * conj (sieveKernel u z)) =
      band (d*u) f x := by
  simp only [band,slotChar_add (dvd_refl (d*u)),tap_char,sum_mul,expect_sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have e := (Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2).2
  simp only [mul_assoc,←mul_expect,kernel_atom e,mul_one]

end
end Linnik2.Arcade

end

/- AcaciaFilter -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable [NeZero d] [NeZero u]

lemma tap_bound (f : ℕ → ℂ) (x : ZMod (d*u)) :
    ‖band (d*u) f x‖^2 ≤ (u.totient:ℝ) * 𝔼 z : ZMod u, ‖band (d*u) f (x+↑(d*z.val))‖^2 := by
  rw [←tap_kernel f x]
  have e := RCLike.norm_expect_le (K:=ℂ) (s:=univ)
    (f:=fun z : ZMod u => band (d*u) f (x+↑(d*z.val)) * conj (sieveKernel u z))
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  rw [mul_comm (u.totient:ℝ),←kernel_mass]
  exact expect_mul_sq_le_sq_mul_sq _ _ _

lemma tap_average (h : d.Coprime u) (F : ZMod (d*u) → ℝ) :
    (𝔼 b : ZMod d, 𝔼 z : ZMod u, F (cut h b + ↑(d*z.val))) = 𝔼 x, F x := by
  have he (b : ZMod d) (z : ZMod u) :
      cut h b + ↑(d*z.val) = glue h b ((d:ZMod u)*z) := by
    rw [cut,← glue_cast h (d*z.val),←glue_shift]
    simp only [Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,zero_add,ZMod.natCast_zmod_val]
  have hu : IsUnit (d:ZMod u) := (ZMod.isUnit_iff_coprime ..).mpr h
  have ht (b : ZMod d) : (𝔼 z : ZMod u, F (cut h b + ↑(d*z.val))) =
      𝔼 z, F (glue h b z) :=
    Fintype.expect_equiv hu.unit.mulLeft _ _ (fun z => congrArg F (he b z))
  simp_rw [ht]
  have e := Fintype.expect_equiv (ZMod.chineseRemainder h).symm.toEquiv
    (fun p => F (glue h p.1 p.2)) F (fun _ => rfl)
  rwa [←univ_product_univ,expect_product] at e

end
end Linnik2.Arcade

end

/- AcaciaBound -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable [NeZero d] [NeZero u]
def area (F : I → ZMod Q → ℂ) := 𝔼 i, 𝔼 x, ‖F i x‖^2

lemma tap_cost (h : d.Coprime u) (f : ℕ → ℂ) :
    (𝔼 b : (ZMod d)ˣ, ‖band (d*u) f (cut h b.val)‖^2) ≤
      (d:ℝ) / d.totient * u.totient * 𝔼 x, ‖band (d*u) f x‖^2 := by
  have he := unit_cover (d:=d) (fun b => ‖band (d*u) f (cut h b)‖^2)
    (fun _ => sq_nonneg _)
  refine he.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have ht := expect_le_expect (s:=univ) fun (b : ZMod d) (_ : b ∈ univ) => tap_bound f (cut h b)
  rwa [←mul_expect,tap_average h (fun x => ‖band (d*u) f x‖^2)] at ht

theorem projected_bound (h : d.Coprime u) {F : I → ZMod (d*u) → ℂ}
    (hf : Harmonic F) :
    projected h F ≤ (d:ℝ)/d.totient * u.totient * area F := by
  unfold projected area
  rw [mul_expect]
  refine expect_le_expect fun i _ => ?_
  obtain ⟨f,he⟩ := hf i
  rw [he]
  exact tap_cost h f

theorem debit_bound (h : d.Coprime u) {F : I → ZMod (d*u) → ℂ}
    (hf : Harmonic F) :
    debit h F ≤ 1/(u.totient:ℝ) * √((d:ℝ)/d.totient * u.totient * area F) :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (projected_bound h hf)) (by positivity)

end
end Linnik2.Arcade

end

/- AcaciaCenter -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

def centerAt (f : I → ℂ) (i : I) := f i - 𝔼 j, f j

theorem center_variance [Nonempty I] (f : I → ℂ) :
    (𝔼 i, ‖centerAt f i‖^2) = (𝔼 i, ‖f i‖^2) - ‖𝔼 i, f i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,real_mean,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,
    centerAt,map_sub,sub_mul,mul_sub,expect_sub_distrib,←expect_mul,←mul_expect,
    expect_const univ_nonempty,reflect_mean]
  ring

theorem center_contract [Nonempty I] (f : I → ℂ) :
    (𝔼 i, ‖centerAt f i‖^2) ≤ 𝔼 i, ‖f i‖^2 :=
  (center_variance f).le.trans (sub_le_self _ (sq_nonneg _))

def centerRows {X : Type} (F : I → X → ℂ) (i : I) (x : X) :=
  centerAt (fun t => F t x) i

lemma mean_band (f : I → ℕ → ℂ) (x : ZMod Q) :
    (𝔼 i, band Q (f i) x) = band Q (fun a => 𝔼 i, f i a) x := by
  simp only [band,expect_sum_comm,←expect_mul]

omit [Fintype I] in
lemma subtract_band (f g : ℕ → ℂ) (x : ZMod Q) :
    band Q f x - band Q g x = band Q (f-g) x := by
  simp only [band,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem Harmonic.center {F : I → ZMod Q → ℂ} (h : Harmonic F) :
    Harmonic (centerRows F) := by
  choose f hf using h
  intro i
  refine ⟨f i - fun a => 𝔼 j, f j a,?_⟩
  ext x
  simp only [centerRows,centerAt,hf,mean_band,subtract_band]

variable [NeZero d] [NeZero u]

omit [NeZero u] in
theorem projected_center [Nonempty I] (h : d.Coprime u) (F : I → ZMod (d*u) → ℂ) :
    projected h (centerRows F) ≤ projected h F := by
  unfold projected
  rw [expect_comm,expect_comm (f:=fun i (b : (ZMod d)ˣ) => ‖F i (cut h b.val)‖^2)]
  exact expect_le_expect fun _ _ => center_contract _

end
end Linnik2.Arcade

end

/- AcaciaWash -/
section
namespace Linnik2.Arcade
open Finset Real
open scoped BigOperators Classical
noncomputable section

open GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped ComplexConjugate
variable {Q n r t a b j k d u v q s : ℕ} [NeZero Q]
variable {I : Type} [Fintype I]

variable [NeZero d] [NeZero u] {J K : Type} [Fintype J] [Fintype K]

def bowl {X : Type} (f : I → J → X → ℂ) (p : I × J) (x : X) := f p.1 p.2 x
def wash {X : Type} (f : I → J → X → ℂ) := bowl (fun i => centerRows (f i))

omit [NeZero u] in
theorem projected_bowl (h : d.Coprime u) (F : I → J → ZMod (d*u) → ℂ) :
    projected h (bowl F) = 𝔼 i, projected h (F i) := by
  simp only [projected,bowl,←univ_product_univ,expect_product]

omit [NeZero u] in
theorem projected_wash [Nonempty J] (h : d.Coprime u) (F : I → J → ZMod (d*u) → ℂ) :
    projected h (wash F) ≤ projected h (bowl F) := by
  rw [wash,projected_bowl,projected_bowl]
  exact expect_le_expect fun _ _ => projected_center h _

omit [NeZero u] in
theorem projected_sum (h : d.Coprime u) (F G : I → ZMod (d*u) → ℂ) :
    projected h (F+G) ≤ 2 * (projected h F + projected h G) := by
  have h₁ (a b : ℂ) : ‖a+b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith only [sq_nonneg (‖a‖-‖b‖)]
  unfold projected
  rw [←expect_add_distrib,mul_expect]
  refine expect_le_expect fun i _ => ?_
  rw [←expect_add_distrib,mul_expect]
  exact expect_le_expect fun _ _ => h₁ _ _

theorem projected_shift (h : d.Coprime u) (F : ZMod (d*u) → ℂ)
    (y : I → ZMod (d*u)) {A : ℝ} (ha : Covered (fun i => side h (y i)) A) :
    projected h (fun i x => F (x+y i)) ≤ (d:ℝ)/d.totient * A * 𝔼 z, ‖F z‖^2 := by
  have hb := cover_cut h ha (fun z => ‖F z‖^2) (fun _ => sq_nonneg _)
  rw [←univ_product_univ,expect_product] at hb
  exact hb

end
end Linnik2.Arcade

end

/- LilacFare -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

def thin (j : ℕ) := Fennel.charge (j-3)

theorem thin_late (hb : 1 ≤ b) :
    ∀ᶠ i in atTop, ∀ (N : ℕ) [NeZero N] (F : ZMod N → ℝ),
      Fare F b → Fare (coat (i+1) F) (thin i) := by
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (5*b)).exists
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop ((1+4*b*(1+b))^16)).exists
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    (ratio (n+m*3^8) (by decide : 0 < 3) (by decide : 3 < 16))
  filter_upwards [eventually_ge_atTop (j+3)] with i hi
  have he := hj (i-3) (by omega)
  intro N _ F hF
  refine (Fare.rule N).mono (coat_fare hF hb hm _)
    ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
  rw [←pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [show i+1+4 = 8+(i-3) by omega,pow_add,←mul_assoc m]
  rw [add_mul] at he
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _).trans he

lemma thin_one (j : ℕ) : 1 ≤ thin j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

lemma rate_two (i : ℕ) : 2 * rate (i+1) ≤ rate i := by
  have e : rate (i+1) = rate i * ((2:ℝ)⁻¹^16) := pow_succ _ _
  rw [e]
  linarith only [rate_pos i]

end
end Linnik2.Finch.Lilac

end

/- LilacLeaf -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

structure Leaf (D i : ℕ) (p : ℕ → ZMod N → ℝ) : Prop where
  level : ∀ j, Level D (p j)
  paid : ∀ j, i ≤ j → Fare (p j) (thin j)
  calm : ∀ j x, p j x ∈ Set.Icc (0:ℝ) 1
  step : ∀ j x, |p (j+1) x - p j x| ≤ rate (j+1)

variable {ζ₀ : ℝ} [a₀ : Chosen ζ₀]

structure Shoot (D : ℕ) (r : ℝ) (i : ℕ) (p : ℕ → ZMod N → ℝ) : Prop
    extends Leaf D i p where
  low : ∀ j x, Chicory.mean D x ≤ r → p j x ≤ lowFee j

def branch (A : Lens r s ε) (D N : ℕ) [NeZero N] (i : ℕ) :=
  A.form (i+1) D N

lemma shoot_late (A : Lens r s ε) :
    ∀ᶠ i : ℕ in atTop, ∀ D [NeZero D] N [NeZero N], Shoot D r i (branch A D N) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (thin_late (show 1 ≤ A.bill from le_max_left ..))
  filter_upwards [eventually_ge_atTop j] with i hi
  intro D _ N _
  refine ⟨⟨fun _ => Level.lens A _,fun m hm => hj m (hi.trans hm) N _ (A.paid D N),
    fun _ _ => A.bounds _ _,fun m x => tint_step (A.calm x) (m+1)⟩,?_⟩
  intro m x hx
  exact (A.below (m+1) x hx).trans (lowFee_anti (Nat.le_succ _))

end
end Linnik2.Finch.Lilac

end

/- LilacLower -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

structure Twig (D i : ℕ) (p : ℕ → ZMod N → ℝ) : Prop where
  level : ∀ j, Level D (p j)
  paid : ∀ j, i ≤ j → Fare (p j) (Fennel.charge (j-2))
  calm : ∀ j x, p j x ∈ Set.Icc (0:ℝ) 1
  step : ∀ j x, |p (j+1) x - p j x| ≤ rate (j+1)

lemma Leaf.twig (h : Leaf D i p) : Twig D i p :=
  ⟨h.level, fun j hj => (Fare.rule N).mono (h.paid _ hj)
    (charge_up (by omega : j-3 ≤ j-2)), h.calm, h.step⟩

lemma Leaf.compl (h : Leaf D i p) (hi : 3 ≤ i) : Twig D i (1-p) := by
  refine ⟨fun j => (Level.unit D N).sub (h.level j),?_,?_,?_⟩
  · intro j hj
    have hu : Fare (1 : ZMod N → ℝ) 1 := (Fare.rule N).nn zero_le_one
    have hev := (twice (j-3)).1
    rw [show j-3+1=j-2 by omega] at hev
    exact (Fare.rule N).mono ((Fare.rule N).sub hu (h.paid _ hj))
      ((add_le_add_left (thin_one j) _).trans hev)
  · intro j x
    have e := h.calm j x
    exact ⟨sub_nonneg.mpr e.2,sub_le_self _ e.1⟩
  intro j x
  simp only [Pi.sub_apply,Pi.one_apply,sub_sub_sub_cancel_left,abs_sub_comm _ (p (j+1) x)]
  exact h.step _ _

lemma prod_step (a b c d : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (h₁ : |a-c| ≤ rate (j+1)) (h₂ : |b-d| ≤ rate (j+1)) :
    |a*b - c*d| ≤ rate j := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg hd.1]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ha.2).trans h₂)
    ((mul_le_of_le_one_right (abs_nonneg _) hd.2).trans h₁)).trans
    ((two_mul _).symm.le.trans (rate_two _))

end
end Linnik2.Finch.Lilac

end

/- LilacMeet -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {ζ₀ : ℝ} [a₀ : Chosen ζ₀]

omit [Chosen ζ₀] in
lemma price_mul (hF : Fare F (Fennel.charge (j-2))) (hG : Fare G (Fennel.charge (j-2)))
    (hj : 3 ≤ j) : Fare (F*G) (Fennel.charge (j-1)) := by
  have h := (twice (j-2)).2
  rw [show j-2+1=j-1 by omega] at h
  exact (Fare.rule N).mono ((Fare.rule N).mul hF hG) h

lemma Shoot.path (hp : Shoot D s i p) : Fennel.Path D s i p := by
  refine ⟨fun j hj => ⟨(hp.level _).even,(Fare.rule N).mono (hp.paid _ hj)
    (charge_up (Nat.sub_le j 3)),?_,?_⟩,fun j _ x => (hp.step j x).trans ?_⟩
  · intro x
    rw [abs_of_nonneg (hp.calm j x).1]
    exact (hp.calm j x).2
  · intro x hx
    rw [abs_of_nonneg (hp.calm j x).1]
    exact hp.low _ _ hx
  linarith only [rate_two j,rate_pos (j+1)]

omit [Chosen ζ₀] in
lemma prod_mem {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    a*b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

lemma Shoot.meet (hp : Shoot D s i p) (hq : Twig D i q') (hi : 3 ≤ i) :
    Fennel.Path D s i (p*q') := by
  have h₁ := hp.toLeaf.twig
  constructor
  · intro j hj
    have hb := price_mul (h₁.paid j hj) (hq.paid j hj) (hi.trans hj)
    refine ⟨((hp.level j).times (hq.level j)).even,(Fare.rule N).mono hb
      (charge_up (Nat.sub_le j 1)),?_,?_⟩
    · intro x
      have h := prod_mem (hp.calm j x) (hq.calm j x)
      simp only [Pi.mul_apply,abs_of_nonneg h.1]
      exact h.2
    intro x hx
    simp only [Pi.mul_apply,abs_of_nonneg (prod_mem (hp.calm j x) (hq.calm j x)).1]
    exact (mul_le_of_le_one_right (hp.calm j x).1 (hq.calm j x).2).trans (hp.low j x hx)
  intro j _ x
  exact prod_step _ _ _ _ (hp.calm (j+1) x) (hq.calm j x) (hp.step j x) (hq.step j x)

end
end Linnik2.Finch.Lilac

end

/- LilacLane -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

structure Lane where
  credit : ℝ
  use : Chosen credit
  s : ℝ
  u : ℝ
  order : u ≤ s
  top : s ≤ 1
  gap : credit < s+u

namespace Lane

variable (L : Lane)

def glow (D : ℕ) (x : ZMod N) := @Chicory.mean N _ L.credit L.use D x

abbrev hit (D i : ℕ) (p : ℕ → ZMod N → ℝ) :=
  @Fennel.Path L.credit L.use N _ D L.s i p

abbrev visit (D i : ℕ) (p : ℕ → ZMod N → ℝ) :=
  @Fennel.Path L.credit L.use N _ D L.u i p

abbrev review (d₀ k b₀ D i : ℕ) (P Y Ω W : ZMod N → ℝ) (a b : ℝ) :=
  @Review L.credit L.use N _ d₀ k b₀ D i P Y Ω W L.s L.u a b

abbrev read (d₀ k b₀ D i : ℕ) (z : ZMod N → ℝ) (a b : ℝ) :=
  @Yarrow.Read L.credit L.use N _ d₀ k b₀ D i z L.s L.u a b

abbrev strong (D i : ℕ) (p : ℕ → ZMod N → ℝ) :=
  @Shoot N _ L.credit L.use D L.s i p
abbrev weak (D i : ℕ) (p : ℕ → ZMod N → ℝ) :=
  @Shoot N _ L.credit L.use D L.u i p

lemma move (hp : L.hit D i p) : L.visit D i p := by
  let : Chosen L.credit := L.use
  exact Yarrow.path_le hp L.order

lemma shift (ρ : Pine.Law) [NeZero D] [NeZero (span D N)] (hp : L.visit D i p) :
    L.visit D i (fun j => Pine.wave ρ D N * p j) := by
  let : Chosen L.credit := L.use
  exact Yarrow.law_path ρ hp

end Lane

end
end Linnik2.Finch.Lilac

end

/- LilacGear -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

structure Gear (L K : Lane) (D i : ℕ) (p q₁ q₂ : ℕ → ZMod N → ℝ) : Prop where
  first : L.hit D i p
  second : K.hit D i p
  one : L.visit D i q₁
  two : K.visit D i q₂
  price : Fare (q₁ i + q₂ i) (Fennel.charge i)
  high : Level D (p i)
  low : Level D (q₁ i + q₂ i)
  bound : ∀ x, p i x ∈ Set.Icc (0:ℝ) 1
  safe : ∀ x, (q₁ i + q₂ i) x ∈ Set.Icc (0:ℝ) 1

lemma link (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    a+b*(1-a) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨add_nonneg ha.1 (mul_nonneg hb.1 (sub_nonneg.mpr ha.2)), by
    linarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]⟩

lemma Lane.stem (h : L.strong D i p) : Leaf D i p := by
  let : Chosen L.credit := L.use
  exact h.toLeaf

lemma Lane.bud (h : L.weak D i p) : Leaf D i p := by
  let : Chosen L.credit := L.use
  exact h.toLeaf

lemma Lane.grow (h : L.strong D i p) (g : Twig D i q') (hi : 3 ≤ i) :
    L.hit D i (p*q') := by
  let : Chosen L.credit := L.use
  exact h.meet g hi

lemma Lane.fall (h : L.weak D i p) (g : Twig D i q') (hi : 3 ≤ i) :
    L.visit D i (p*q') := by
  let : Chosen L.credit := L.use
  exact h.meet g hi

lemma Lane.bare (h : L.weak D i p) : L.visit D i p := by
  let : Chosen L.credit := L.use
  exact h.path

theorem Gear.make (hi : 3 ≤ i) (h₁ : L.strong D i p₁) (h₂ : K.strong D i p₂)
    (g₁ : L.weak D i q₁) (g₂ : K.weak D i q₂) :
    Gear L K D i (p₁*p₂) q₁ (q₂*(1-q₁)) := by
  have ha := Lane.stem h₁
  have hb := Lane.stem h₂
  have hc := Lane.bud g₁
  have hd := Lane.bud g₂
  have ht := hc.compl hi
  have hv : K.hit D i (p₁*p₂) := by
    rw [mul_comm]
    exact Lane.grow h₂ ha.twig hi
  refine ⟨Lane.grow h₁ hb.twig hi,hv,Lane.bare g₁,Lane.fall g₂ ht hi,?_,
    (ha.level _).times (hb.level _),
    (hc.level _).plus ((hd.level _).times (ht.level _)),fun _ => prod_mem
      (ha.calm _ _) (hb.calm _ _),fun _ => link _ _ (hc.calm _ _) (hd.calm _ _)⟩
  have hp := price_mul (hd.twig.paid i le_rfl) (ht.paid i le_rfl) hi
  have he := (twice (i-1)).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at he
  exact (Fare.rule N).mono ((Fare.rule N).add ((Fare.rule N).mono
    (hc.paid i le_rfl) (charge_up (by omega : i-3 ≤ i-1))) hp) he

end
end Linnik2.Finch.Lilac

end

/- LilacToll -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

lemma Lane.even (hp : L.visit D i p) : Sym (p i) := by
  let : Chosen L.credit := L.use
  exact (hp.shape i le_rfl).symm

lemma Lane.fare (hp : L.hit D i p) : Fare (p i) (Fennel.charge i) := by
  let : Chosen L.credit := L.use
  exact (hp.shape i le_rfl).price

lemma charge_add (h : Sym F) (l : Sym G) (f : ZMod N → ℝ) :
    act (F+G) f = act F f + act G f := by
  have he : Sym (F+G) := fun x => by simp only [Pi.add_apply,h x,l x]
  apply Cardoon.ext_coeff
  intro x
  rw [Cardoon.coeff_act he,coeff_add,Cardoon.coeff_act h,
    Cardoon.coeff_act l,Pi.add_apply,Complex.ofReal_add,add_mul]

variable [NeZero (span d₀ N)]
lemma Lane.control (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : L.hit D i p) (hq : L.visit D i q') (hz : L.read d₀ k b₀ D i z a b) :
    |pair z (act (p i) f * act (q' i) f)| ≤ ε := by
  let : Chosen L.credit := L.use
  exact ht.control hf hp hq hz

variable [NeZero D] [NeZero (span D N)]
lemma Lane.cross (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : L.hit D i p) (hq : L.visit D i q') (hz : L.read d₀ k b₀ D i z a b) :
    |pair z (act (p i) f * act (wave ρ D N) (act (q' i) f))| ≤ ε := by
  have he := Lane.control ht hf hp (L.shift ρ hq) hz
  rwa [act_mul ((law_level ρ D N).even) (Lane.even hq)] at he

end
end Linnik2.Finch.Lilac

end

/- LilacCross -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

lemma budget_up (h : Budget i R a b δ (ε/2)) (he : 0 ≤ ε) :
    Budget i R a b δ ε :=
  ⟨h.big,h.first,h.second,h.rad,h.high.trans (half_le_self he),
    h.low.trans (half_le_self he),h.one.trans (half_le_self he)⟩

lemma pair_split (f g h z : ZMod N → ℝ) : pair z (f+g-h) = pair z f + pair z g - pair z h := by
  simp only [pair,Pi.sub_apply,Pi.add_apply,mul_sub,mul_add,expect_add_distrib,expect_sub_distrib]

variable [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)]

lemma Gear.cross (ht : Budget i R a b δ (ε/2)) (hf : Near d₀ k b₀ R δ f)
    (hp : Gear L K D i p q₁ q₂) (ha : L.read d₀ k b₀ D i z a b)
    (hb : K.read d₀ k b₀ D i z a b) (he : 0 ≤ ε) :
    |pair z (act (p i) f * act (wave ρ D N) (act (q₁ i+q₂ i) f - act (p i) f))| ≤ 2*ε := by
  have h₁ := Lane.cross ρ ht hf hp.first hp.one ha
  have h₂ := Lane.cross ρ ht hf hp.second hp.two hb
  have h₃ := Lane.cross ρ ht hf hp.first (L.move hp.first) ha
  have ha' (a b : ZMod N → ℝ) :
      act (wave ρ D N) (a+b) = act (wave ρ D N) a + act (wave ρ D N) b :=
    map_add (linear ((law_level ρ D N).even)) _ _
  have hs' (a b : ZMod N → ℝ) :
      act (wave ρ D N) (a-b) = act (wave ρ D N) a - act (wave ρ D N) b :=
    map_sub (linear ((law_level ρ D N).even)) _ _
  rw [charge_add (Lane.even hp.one) (Lane.even hp.two),hs',ha',mul_sub,mul_add,pair_split]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
    (by linarith only [he]))

end
end Linnik2.Finch.Lilac

end

/- LilacReport -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

variable [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)]

theorem Gear.report (hx₀ : Budget i R a b δ (ε/2)) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R δ f) (hp : Gear L K D i p q₁ q₂)
    (hr : L.review d₀ k b₀ D i P Y Ω W a b)
    (hr₁ : K.review d₀ k b₀ D i P Y Ω W a b) (he : 0 ≤ ε) :
    Report P Ω W (act (p i) f) (act (q₁ i+q₂ i) f - act (p i) f)
      (act (wave ρ D N) (act (q₁ i+q₂ i) f - act (p i) f)) f ε := by
  have hread : K.read d₀ k b₀ D i (Y-Ω) a b := by
    let : Chosen K.credit := K.use
    exact hr₁.read
  let : Chosen L.credit := L.use
  have ht := budget_up hx₀ he
  have h := hf.act hp.high.even (Lane.fare hp.first) (charge_pos i) ht.rad
  have j := hf.act hp.low.even hp.price (charge_pos i) ht.rad
  have g := j.plus h.negative
  have c := g.act ((law_level ρ D N).even) (law_fare ρ) zero_lt_one
    (add_pos (mul_pos (charge_pos _) ht.rad) (mul_pos (charge_pos _) ht.rad))
  rw [one_mul,one_mul] at c
  have hx (x : ℝ) (h : 0 ≤ x) : Fennel.charge i*x ≤ total i x ∧
      Fennel.charge i*x+Fennel.charge i*x ≤ total i x ∧
      Fennel.charge i*x+(Fennel.charge i*x+Fennel.charge i*x) ≤ total i x := by
    have hh := mul_nonneg (charge_pos i).le h
    unfold Yarrow.total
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
  have he' := ht.base one one hr.live hr.wheel
  rw [one_mul] at he'
  exact ⟨Yarrow.combine_price hr.nn hr.upper
    (le_of_abs_le (ht.single one hr.read)) (le_of_abs_le (ht.single endp hr.read))
    (le_of_abs_le (Lane.control ht hf hp.first (L.move hp.first) hr.read))
    (le_of_abs_le (Gear.cross ρ hx₀ hf hp hr.read hread he)) (ht.law_twin ρ (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he',
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end
end Linnik2.Finch.Lilac

end

/- LilacSettle -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

variable {M₀ : ℕ} [NeZero M₀]

def Prepared (L : Lane) (d₀ k b₀ D i : ℕ) (P Y Ω W : ZMod N → ℝ) (a b : ℝ) :=
  ∀ χ : ZMod N → ℝ, χ ∈ Cube (ZMod N) 1 → Invariant (wheel D) χ → (∀ y, 0 ≤ χ y) →
    L.review d₀ k b₀ D i (χ*P) (χ*Y) (χ*Ω) (χ*W) a b

theorem Gear.settle [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
    (he₀ : 0 < ε) (he : ε ≤ 1) (hd : √(δ*7) ≤ ε)
    (hb : Budget i R a b η (ε/2)) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R η f) (hp : Gear L K D i p q₁ q₂)
    (hh : Area D M₀ P Ω W f z δ ε)
    (hr : Prepared L d₀ k b₀ D i P Y Ω W a b)
    (hr₁ : Prepared K d₀ k b₀ D i P Y Ω W a b)
    (hl : Listens M₀ P Ω z (act (lBlend ρ D (p i) (q₁ i+q₂ i)) f) ε) :
    Enough M₀ W f (lJoint ρ D (p i) (q₁ i+q₂ i)) 2.2043 (21*ε) := by
  refine partial_trace (hp.high.lJoint ρ hp.low) hh.hw hh.hn hh.inv hh.wpos ?_
  intro S
  have hv : Invariant (wheel D) (arrayPaint S : ZMod N → ℝ) :=
    inv_widen hh.hw fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hh.hw.trans hh.hn) _ _)
  have hc : (arrayPaint S : ZMod N → ℝ) ∈ Cube (ZMod N) 1 := by
    refine Model.cube.mpr fun x => ?_
    rcases arrayPaint_values S x with hx|hx <;> simp [hx]
  have ht := Gear.report ρ hb hb₀ hf hp (hr _ hc hv (array_nn S))
    (hr₁ _ hc hv (array_nn S)) he₀.le
  exact law_charge_trace ρ hp.high hp.low hp.bound hp.safe (inv_times hv hh.inv)
    (fun x => mul_nonneg (array_nn _ _) (hh.wpos x)) ht
    (fun x => mul_nonneg (array_nn _ _) (hh.opos x)) (hh.cap S) (hh.value S)
    (hl S) (hh.close S) (hh.energy S) he hd

end
end Linnik2.Finch.Lilac

end

/- LilacPanel -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

variable {M₀ r₀ g₀ t₀ : ℕ}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable {o : Run g₀ (t₀+1) neutral ε} {o₀ : Run g₀ (k+1) neutral ε}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}

structure Sheet (L : Lane) (r t μ : ℝ) where
  top : Lens L.s r μ
  base : Lens L.u t μ

namespace Sheet

variable (P : Sheet L r t μ)

def up (D N : ℕ) [NeZero N] : ℕ → ZMod N → ℝ :=
  let _ : Chosen L.credit := L.use
  branch P.top D N

def bot (D N : ℕ) [NeZero N] : ℕ → ZMod N → ℝ :=
  let _ : Chosen L.credit := L.use
  branch P.base D N

lemma late :
    ∀ᶠ i : ℕ in atTop, ∀ D [NeZero D] N [NeZero N],
      L.strong D i (P.up D N) ∧ L.weak D i (P.bot D N) := by
  let : Chosen L.credit := L.use
  filter_upwards [shoot_late P.top,shoot_late P.base] with i hi hj
  exact fun D _ N _ => ⟨hi D N,hj D N⟩

lemma above [NeZero D] (hi : lowFee i ≤ μ/2) (x : ZMod N) (hx : r ≤ L.glow D x) :
    1-P.up D N i x ≤ μ := by
  let : Chosen L.credit := L.use
  exact P.top.above ((lowFee_anti (Nat.le_succ _)).trans hi) x hx

lemma below [NeZero D] (hi : lowFee i ≤ μ/2) (x : ZMod N) (hx : t ≤ L.glow D x) :
    1-P.bot D N i x ≤ μ := by
  let : Chosen L.credit := L.use
  exact P.base.above ((lowFee_anti (Nat.le_succ _)).trans hi) x hx

lemma unit [NeZero D] (i : ℕ) (x : ZMod N) :
    P.up D N i x ∈ Set.Icc (0:ℝ) 1 ∧ P.bot D N i x ∈ Set.Icc (0:ℝ) 1 := by
  let : Chosen L.credit := L.use
  exact ⟨P.top.bounds _ _,P.base.bounds _ _⟩

end Sheet

theorem Lane.prep (L : Lane) (P₀ : Acorn.Net) (o : Run g₀ (t₀+1) neutral ε)
    (hd : 0 < d₀) (hk : Depth k) (b₀ : ℕ) (ha : 0 < a) :
    ∀ᶠ i : ℕ in atTop, ∀ b : ℝ, 0 < b → ∀ᶠ r₀ : ℕ in atTop, ∀ᶠ x : Sample in o.models,
      Prepared L d₀ (k+1) b₀ r₀.factorial i (primeField x) (wide P₀ x)
        (liveWeight x) (fixedWeight r₀ x) a b := by
  let : Chosen L.credit := L.use
  exact prepared P₀ o hd hk b₀ L.top (L.order.trans L.top) L.gap ha

end
end Linnik2.Finch.Lilac

end

/- LilacReady -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

variable {M₀ r₀ g₀ t₀ : ℕ}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable {o : Run g₀ (t₀+1) neutral ε} {o₀ : Run g₀ (k+1) neutral ε}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}

variable {r' t' : ℝ} (P₀ : Sheet L r t μ) (Q₀ : Sheet K r' t' μ)

def peak (D N : ℕ) [NeZero N] := P₀.up D N * Q₀.up D N
def spill (D N : ℕ) [NeZero N] := Q₀.bot D N * (1-P₀.bot D N)
def layer (D N : ℕ) [NeZero N] (i : ℕ) := P₀.bot D N i + spill P₀ Q₀ D N i

def ReadyBoth (i : ℕ) :=
  ∀ D [NeZero D] N [NeZero N],
    Gear L K D i (peak P₀ Q₀ D N) (P₀.bot D N) (spill P₀ Q₀ D N)

theorem ready_late : ∀ᶠ i in atTop, ReadyBoth P₀ Q₀ i := by
  filter_upwards [P₀.late,Q₀.late,eventually_ge_atTop 3] with i hp hq hi
  intro D _ N _
  exact Gear.make hi (hp D N).1 (hq D N).1 (hp D N).2 (hq D N).2

def probe (i D : ℕ) : FieldAt :=
  fun x => lBlend ρ D (peak P₀ Q₀ D x.modulus i) (layer P₀ Q₀ D x.modulus i)

def meter (i D : ℕ) : FieldAt :=
  fun x => lJoint ρ D (peak P₀ Q₀ D x.modulus i) (layer P₀ Q₀ D x.modulus i)

theorem stable [NeZero D] (h : Family 𝒱 k V₀) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hp : ReadyBoth P₀ Q₀ i) :
    StableBound 𝒱 k (fun x => act (probe ρ P₀ Q₀ i D x) (V₀ x)) := by
  apply Family.stable
  refine h.act (b:=Fennel.charge i + 1*(Fennel.charge i + Fennel.charge i)) ?_ ?_
  · filter_upwards [(o.span (NeZero.pos D)).filter_mono hv] with x hx
    let : NeZero (span D x.modulus) := ⟨hx.ne'⟩
    have ht := hp D x.modulus
    exact ⟨(ht.high.lBlend ρ ht.low).even,
      lBlend_pay ρ (Lane.fare ht.first) ht.price⟩
  linarith only [charge_min i]

theorem armed [NeZero M₀] (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : Depth k) (h : Family 𝒱 (k+1) V₀)
    (hp : ReadyBoth P₀ Q₀ i) (hw : M₀ ∣ wheel r₀.factorial)
    (hη : 0 < η) :
    ∀ᶠ x in 𝒱, Listens M₀ (primeField x) (liveWeight x) (totalResidue x)
      (act (probe ρ P₀ Q₀ i r₀.factorial x) (V₀ x)) η :=
  read_portion hv (o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)) hw
    (stable ρ P₀ Q₀ h hv hp) hη

end
end Linnik2.Finch.Lilac

end

/- LilacLimit -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

variable {M₀ r₀ g₀ t₀ : ℕ}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable {o : Run g₀ (t₀+1) neutral ε} {o₀ : Run g₀ (k+1) neutral ε}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}

variable {r' t' : ℝ} (P₀ : Sheet L r t μ) (Q₀ : Sheet K r' t' μ)

theorem two_limit [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ j in ℱ, ∀ᶠ i : ℕ in atTop, ∀ᶠ r₀ : ℕ in atTop,
    ∀ M₀ [NeZero M₀], M₀ ∣ wheel r₀.factorial →
    ∀ᶠ x in 𝒱, Enough M₀ (fixedWeight r₀ x) (A₁ j x)
      (meter ρ P₀ Q₀ i r₀.factorial x) 2.2043 (21*η) := by
  obtain ⟨net⟩ := Acorn.choose_net
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) hη
  filter_upwards [coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends g₀).eventually (trained ..)] with j hj hc hj'
  have hf := of_trained hj' hv
  obtain ⟨r₁,b₀,hb₀,R,hR,hr⟩ := hf.exists
  have h₁ := Nat.factorial_pos r₁
  obtain ⟨a,ha,ht⟩ := budget hR (half_pos hη)
  filter_upwards [ready_late P₀ Q₀,L.prep net o₀ h₁ hk b₀ ha,K.prep net o₀ h₁ hk b₀ ha]
    with i hp hi hj'
  obtain ⟨b,τ,hb⟩ := ht i
  filter_upwards [hi b hb.second,hj' b hb.second,hj] with r₀ hr₀ hr₁ hs₀
  intro M₀ _ hw
  filter_upwards [hr₀.filter_mono hv,hr₁.filter_mono hv,area hv hw hη hc hs₀,
    armed ρ P₀ Q₀ hv hk hf hp hw hη,hr τ hb.rad,
    (o₀.span h₁).filter_mono hv,(o₀.span (Nat.factorial_pos r₀)).filter_mono hv]
    with x hx hy hA hB hC hx₁ hx₂
  let : NeZero (span r₁.factorial x.modulus) := ⟨hx₁.ne'⟩
  let : NeZero (span r₀.factorial x.modulus) := ⟨hx₂.ne'⟩
  exact Gear.settle ρ (M₀:=M₀) (P:=primeField x) (Ω:=liveWeight x) (Y:=wide net x) (W:=fixedWeight r₀ x)
    (z:=totalResidue x) (f:=A₁ j x) (D:=r₀.factorial) (d₀:=r₁.factorial) (k:=k+1) (b₀:=b₀)
    (N:=x.modulus) hη hη' hd hb hb₀ hC (hp r₀.factorial x.modulus) hA hx hy hB

end
end Linnik2.Finch.Lilac

end

/- LilacTest -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

variable {M₀ r₀ g₀ t₀ : ℕ}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable {o : Run g₀ (t₀+1) neutral ε} {o₀ : Run g₀ (k+1) neutral ε}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}

variable {r' t' : ℝ} (P₀ : Sheet L r t μ) (Q₀ : Sheet K r' t' μ)

def either (v x y r t r' t' : ℝ) :=
  (1-v)*(if r ≤ x ∧ r' ≤ y then (1:ℝ) else 0) +
    v*(if t ≤ x ∨ t' ≤ y then (1:ℝ) else 0)

def testBoth (ρ : Pine.Law) (L K : Lane) (r t r' t' : ℝ) (D : ℕ) (x : ZMod N) :=
  either (wave ρ D N x) (L.glow D x) (K.glow D x) r t r' t'

lemma back_gate {A : Prop} [Decidable A] {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : A → 1-a ≤ μ) :
    (1-μ)*(if A then (1:ℝ) else 0) ≤ 2*a-a^2 := by
  have h' : a ≤ 2*a-a^2 := by linarith only [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
  split_ifs with e
  · linarith only [h e,h']
  simpa only [mul_zero] using ha.1.trans h'

lemma peak_gate [NeZero D] (hμ : μ ≤ 1/4) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-μ)*(if r ≤ L.glow D x ∧ r' ≤ K.glow D x then (1:ℝ) else 0) ≤
      2*peak P₀ Q₀ D N i x - (peak P₀ Q₀ D N i x)^2 := by
  have ha := (P₀.unit (D:=D) i x).1
  have hb := (Q₀.unit (D:=D) i x).1
  have hc := prod_mem ha hb
  change _ ≤ 2*(P₀.up D N i x * Q₀.up D N i x) - (P₀.up D N i x * Q₀.up D N i x)^2
  split_ifs with e
  · have hm : 1 - P₀.up D N i x * Q₀.up D N i x ≤ 2*μ := by
      linarith only [P₀.above hi x e.1,Q₀.above hi x e.2,
        mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
    have hn : 0 ≤ μ := by linarith only [hm,hc.2]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hc.2) hm 2,
      mul_le_mul_of_nonneg_right hμ hn]
  linarith only [hc.1,mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]

lemma layer_gate [NeZero D] (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-μ)*(if t ≤ L.glow D x ∨ t' ≤ K.glow D x then (1:ℝ) else 0) ≤
      2*layer P₀ Q₀ D N i x - (layer P₀ Q₀ D N i x)^2 := by
  have ha := (P₀.unit (D:=D) i x).2
  have hb := (Q₀.unit (D:=D) i x).2
  refine back_gate (link _ _ ha hb) ?_
  have ht : 1-layer P₀ Q₀ D N i x =
      1-(P₀.bot D N i x + Q₀.bot D N i x * (1-P₀.bot D N i x)) := rfl
  rw [ht]
  rintro (h₁|h₂)
  · linarith only [P₀.below hi x h₁,mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]
  · linarith only [Q₀.below hi x h₂,mul_nonneg ha.1 (sub_nonneg.mpr hb.2)]

end
end Linnik2.Finch.Lilac

end

/- LilacDelivery -/
section
namespace Linnik2.Finch.Lilac
open Function Finset Real Filter ZMod Cairn Mesa Sprig Spectral Chicory Fennel
open Metre (Note OK)
open Jewel (pulse tip vote)
open Dahlia (Chosen Pattern)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t q a b c d δ ε η u v w l h μ ν : ℝ}
variable {N : ℕ} [NeZero N]
open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open ScreenOp hiding act
open Cardoon (Sym act act_sub scaled small)
variable {D i j k d₀ b₀ : ℕ} {F G f g z χ : ZMod N → ℝ}
variable {p q' : ℕ → ZMod N → ℝ}

open Yarrow (Level Review Family Near Budget Report)

variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)

variable {M₀ r₀ g₀ t₀ : ℕ}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable {o : Run g₀ (t₀+1) neutral ε} {o₀ : Run g₀ (k+1) neutral ε}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}

variable {r' t' : ℝ} (P₀ : Sheet L r t μ) (Q₀ : Sheet K r' t' μ)

lemma gate_paid [NeZero D] (hμ : μ ≤ 1/4) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-μ)*testBoth ρ L K r t r' t' D x ≤
      lJoint ρ D (peak P₀ Q₀ D N i) (layer P₀ Q₀ D N i) x := by
  have h : 0 ≤ wave ρ D N x ∧ wave ρ D N x ≤ 1 := wave_unit ρ x
  unfold testBoth either lJoint
  rw [mul_add,mul_left_comm (1-μ),mul_left_comm (1-μ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (peak_gate P₀ Q₀ hμ hi x) (sub_nonneg.mpr h.2))
    (mul_le_mul_of_nonneg_left (layer_gate P₀ Q₀ hi x) h.1)

def Fits (L : Lane) (r t : ℝ) := ∀ v : ℝ, 0 < v → Nonempty (Sheet L r t v)

theorem deliver [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hL : Fits L r t) (hK : Fits K r' t') (he : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ M [NeZero M], M ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough M (fixedWeight q x) (A₁ j x)
        (testBoth ρ L K r t r' t' q.factorial) 2.2043 ν := by
  let η := min (ν/47) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/4 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  obtain ⟨P⟩ := hL _ hη
  obtain ⟨Q⟩ := hK _ hη
  filter_upwards [two_limit ρ P Q h hv hk hη (hη'.trans (by norm_num))] with j hj
  obtain ⟨i,hi,hn⟩ := (hj.and (lowFee_tends.eventually (ge_mem_nhds (half_pos hη)))).exists
  filter_upwards [hi] with q hq
  intro M _ hw
  filter_upwards [hq M hw] with x hx
  exact hx.floor hη (hη'.trans (by norm_num)) hη''
    (gate_paid ρ P Q (D:=q.factorial) (N:=x.modulus) hη' hn)

end
end Linnik2.Finch.Lilac

end

/- BlueLilac -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pine (Law wave wave_unit)
variable (ρ : Law)
open Finch.Pecan (gate)

open Finch.Lilac
variable {r r' t t' c c' : ℝ} {P Q : Program}

structure SlotTest (P : Program) (r t : ℝ) : Prop where
  pass : ∃ L : Lane, Fits L r t ∧ ∀ (d X : ℕ) [NeZero d] [NeZero X] (y : ZMod X),
    P d (envelope d y) = L.glow d y

lemma Qualified.slotTest (hP : Qualified P c)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : c < r+t) : SlotTest P r t := by
  obtain ⟨hc,z,hz,he⟩ := hP
  obtain ⟨s,u,h₁,hu,h₂,h₃,h₄⟩ := Finch.Yarrow.choose_window ht hr hh
  let L : Lane := ⟨c,⟨z,hz,hc⟩,s,u,hu,h₂.le.trans hs,h₄⟩
  refine ⟨L,?_,?_⟩
  · intro μ hμ
    obtain ⟨A⟩ := Finch.Fennel.lens_exists (h₁.trans hu) h₂ hs hμ
    obtain ⟨B⟩ := Finch.Fennel.lens_exists h₁ h₃ (hr.trans hs) hμ
    exact ⟨A,B⟩
  intro d X _ _ y
  rw [he,profile_size]
  rfl

def paired (P Q : Program) (r t r' t' : ℝ) : Program := fun d v =>
  either (selected ρ d v) (P d v) (Q d v) r t r' t'

theorem paired_cost (hP : SlotTest P r t) (hQ : SlotTest Q r' t') :
    Pays (paired ρ P Q r t r' t') 2.2043 := by
  obtain ⟨L,hL,eL⟩ := hP.pass
  obtain ⟨K,hK,eK⟩ := hQ.pass
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  have eq (q X : ℕ) [NeZero X] :
      weightAt (paired ρ P Q r t r' t') q.factorial X =
        testBoth ρ L K r t r' t' q.factorial := by
    funext y
    rw [weightAt,paired,selected_wave,eL,eK,testBoth]
  simp_rw [eq]
  exact deliver ρ h hv hk hL hK hν

end
end Linnik2.Blue

end

/- AsterGram -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

abbrev Kernel (I : Type) := I → I → ℂ

def bill (c : I → ℂ) (D : Kernel I) :=
  (∑ i, ∑ j, c i * conj (c j) * D i j).re

def Gram (D : Kernel I) :=
  ∃ (J : Type) (_ : Fintype J) (v : J → I → ℂ), ∀ i j, D i j = ∑ t, v t i * conj (v t j)

variable {D E : Kernel I}
lemma Gram.nonneg (h : Gram D) (c : I → ℂ) : 0 ≤ bill c D := by
  obtain ⟨J,hJ,v,h⟩ := h
  have e : bill c D = ∑ t, ‖∑ i, c i * v t i‖^2 := by
    unfold bill
    simp only [h,mul_sum]
    have hp : ∑ i, ∑ j, ∑ t, c i*conj (c j)*(v t i * conj (v t j)) =
        ∑ t, ((‖∑ i, c i * v t i‖^2:ℝ):ℂ) := by
      simp_rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,map_mul,sum_mul,mul_sum]
      simp_rw [sum_comm (s:=(univ : Finset I)) (t:=(univ : Finset J))]
      exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [hp]
    simp only [Complex.re_sum,Complex.ofReal_re]
  rw [e]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] in
lemma Gram.one : Gram (1 : Kernel I) := by
  refine ⟨Unit,inferInstance,fun _ _ => 1,?_⟩
  simp

omit [Fintype I] in
lemma Gram.mul (h : Gram D) (g : Gram E) : Gram (D * E) := by
  obtain ⟨J,hJ,v,h⟩ := h
  obtain ⟨K,hK,w,g⟩ := g
  refine ⟨J × K,inferInstance,fun t i => v t.1 i * w t.2 i,?_⟩
  intro i j
  simp only [Pi.mul_apply,h,g,sum_mul,mul_sum,←univ_product_univ,sum_product,map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun a _ => by ring

end
end Linnik2.Aster

end

/- AsterRules -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

variable {D E : Kernel I}
omit [Fintype I] in
lemma Gram.add (h : Gram D) (g : Gram E) : Gram (D + E) := by
  obtain ⟨J,hJ,v,h⟩ := h
  obtain ⟨K,hK,w,g⟩ := g
  refine ⟨J ⊕ K,inferInstance,Sum.elim v w,?_⟩
  intro i j
  simp [Fintype.sum_sum_type,h,g]

omit [Fintype I] in
lemma Gram.scale (h : Gram D) (hb : 0 ≤ b) :
    Gram (fun i j => (b:ℂ)*D i j) := by
  obtain ⟨J,hJ,v,h⟩ := h
  refine ⟨J,inferInstance,fun t i => (√b:ℂ) * v t i,?_⟩
  intro i j
  simp only [h,mul_sum,map_mul,Complex.conj_ofReal]
  refine sum_congr rfl fun t _ => ?_
  have e : (√b:ℂ)*(√b:ℂ) = b := by exact_mod_cast Real.mul_self_sqrt hb
  rw [mul_mul_mul_comm (√b:ℂ),e]

omit [Fintype I] in
lemma Gram.prod (F : ℕ → Kernel I) (s : Finset ℕ) (h : ∀ p ∈ s, Gram (F p)) :
    Gram (∏ p ∈ s, F p) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Gram.one
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact (h p (mem_insert_self ..)).mul (ih fun t ht => h t (mem_insert_of_mem ht))

def rank (v : I → ℂ) : Kernel I := fun i j => v i * conj (v j)
omit [Fintype I] in
lemma Gram.rank (v : I → ℂ) : Gram (Aster.rank v) :=
  ⟨Unit,inferInstance,fun _ => v,by simp [Aster.rank]⟩

def density (F : J → I → ℂ) : Kernel I := fun i j => 𝔼 t, F t i * conj (F t j)
omit [Fintype I] in
lemma Gram.density (F : J → I → ℂ) : Gram (Aster.density F) := by
  have h : Gram (fun i j => ∑ t, F t i*conj (F t j)) := ⟨J,inferInstance,F,fun _ _ => rfl⟩
  convert h.scale (b:=(Fintype.card J:ℝ)⁻¹) (by positivity) using 1
  ext i j : 2
  simp [Aster.density,expect_eq_sum_div_card,div_eq_inv_mul]

lemma bill_add (c : I → ℂ) (D E : Kernel I) :
    bill c (D+E) = bill c D + bill c E := by
  simp [bill,mul_add,sum_add_distrib]

lemma bill_sum {K : Type} (s : Finset K) (c : I → ℂ) (F : K → Kernel I) :
    bill c (∑ t ∈ s, F t) = ∑ t ∈ s, bill c (F t) := by
  induction s using Finset.induction_on with
  | empty => simp [bill]
  | @insert t s ht ih =>
    rw [sum_insert ht,sum_insert ht,bill_add,ih]

end
end Linnik2.Aster

end

/- AsterExpand -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

variable {S : Finset ℕ} {D E M R : ℕ → Kernel I}

def part (D E : ℕ → Kernel I) (S s : Finset ℕ) :=
  (∏ p ∈ s, D p) * (∏ p ∈ S \ s, E p)

lemma bill_prod (S : Finset ℕ) (D E : ℕ → Kernel I) (c : I → ℂ) :
    bill c (∏ p ∈ S, (D p + E p)) = ∑ s ∈ S.powerset, bill c (part D E S s) := by
  rw [prod_add,bill_sum]
  rfl

omit [Fintype I] in
lemma Gram.part (h : ∀ p ∈ S, Gram (D p)) (g : ∀ p ∈ S, Gram (E p))
    {s : Finset ℕ} (hs : s ∈ S.powerset) : Gram (Aster.part D E S s) :=
  (Gram.prod _ _ (fun p hp => h p (mem_powerset.mp hs hp))).mul
    (Gram.prod _ _ fun p hp => g p (mem_sdiff.mp hp).1)

theorem ordered (c : I → ℂ) (hR : ∀ p ∈ S, Gram (R p)) (hM : ∀ p ∈ S, Gram (M p))
    (he : ∀ p ∈ S, D p + E p = R p + M p)
    (W : Finset (Finset ℕ)) (hw : W ⊆ S.powerset.erase ∅) :
    bill c (∏ p ∈ S, M p) + (∑ s ∈ W, bill c (part R M S s)) ≤
      ∑ s ∈ S.powerset, bill c (part D E S s) := by
  rw [←bill_prod,prod_congr rfl he,bill_prod,
    ←add_sum_erase _ _ (show (∅ : Finset ℕ) ∈ S.powerset by simp)]
  have hh : part R M S ∅ = (∏ p ∈ S, M p) := by simp [part]
  rw [hh]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hw (fun s hs _ =>
    (Gram.part hR hM (mem_erase.mp hs).2).nonneg c))

theorem slash (c : I → ℂ) (hR : ∀ p ∈ S, Gram (R p)) (hM : ∀ p ∈ S, Gram (M p))
    (he : ∀ p ∈ S, D p + E p = R p + M p) :
    bill c (∏ p ∈ S, M p) ≤ ∑ s ∈ S.powerset, bill c (part D E S s) := by
  simpa using ordered c hR hM he ∅ (empty_subset _)

end
end Linnik2.Aster

end

/- AsterPrime -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

def entry (p : ℕ) (x : ZMod p) : ℂ := if x = 0 then 1 else -(1 / ((p:ℂ)-1))
def unitBand (p : ℕ) (a : I → ZMod p) : Kernel I :=
  fun i j => entry p (a i-a j)
def tip (p : ℕ) (a : I → ZMod p) : Kernel I := rank (fun i => entry p (a i))
def branch (p : ℕ) (a : I → ZMod p) : Kernel I := fun i j =>
  if a i = a j ∧ a i ≠ 0 then (p:ℂ)/((p:ℂ)-1) else 0
def dent (p : ℕ) (a : I → ZMod p) (i : I) :=
  if a i = 0 then (0:ℂ) else -(1 / ((p:ℂ)-1))
def gap (p : ℕ) (a : I → ZMod p) : Kernel I :=
  fun i j => (p:ℂ) * rank (dent p a) i j

omit [Fintype I] in
lemma gap_gram (a : I → ZMod p) : Gram (gap p a) := by
  unfold gap
  simpa only [Complex.ofReal_natCast] using
    (Gram.rank (dent p a)).scale (Nat.cast_nonneg (α:=ℝ) p)

omit [Fintype I] in
lemma balance (hp : p.Prime) (a : I → ZMod p) :
    branch p a + tip p a = gap p a + unitBand p a := by
  have hn : (p:ℂ)-1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  funext i j
  by_cases hi : a i = 0
  · simp [branch,tip,rank,dent,gap,unitBand,entry,hi]
    split_ifs <;> simp_all
  by_cases hj : a j = 0
  · simp [branch,tip,rank,dent,gap,unitBand,entry,hi,hj]
  by_cases he : a i = a j
  · simp [branch,tip,rank,dent,gap,unitBand,entry,hj,he]
    field_simp
    ring
  simp [branch,tip,rank,dent,gap,unitBand,entry,hi,hj,he,sub_ne_zero.mpr he]
  field_simp
  ring

end
end Linnik2.Aster

end

/- AsterPoint -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

open GBLin.Alias Arcade
variable [NeZero p]

lemma point (hp : p.Prime) (a : ZMod p) :
    (𝔼 t : (ZMod p)ˣ, ZMod.stdAddChar (a*t.val)) = entry p a := by
  by_cases ha : a = 0
  · simp [ha,entry,AddChar.map_zero_eq_one]
  let : Fact p.Prime := ⟨hp⟩
  have hc : a.val.Coprime p := (ZMod.isUnit_iff_coprime ..).mp (by
    rw [ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr ha)
  refine Eq.trans ?_ ((coprime_atom hp.squarefree hc).trans ?_)
  · refine expect_congr rfl fun t _ => ?_
    rw [slotChar_std (dvd_refl p),ZMod.natCast_zmod_val]
    rw [ZMod.castHom_apply,ZMod.cast_id]
  rw [entry,ite_eq_right ha,rebate,Nat.totient_prime hp,ArithmeticFunction.moebius_apply_prime hp,
    Int.cast_neg,Int.cast_one,neg_div,Nat.cast_sub hp.one_le,Nat.cast_one]

omit [Fintype I] in
lemma unitBand_density (hp : p.Prime) (a : I → ZMod p) :
    unitBand p a = density (fun t : (ZMod p)ˣ => fun i => ZMod.stdAddChar (a i*t.val)) := by
  funext i j
  rw [unitBand,density,←point hp]
  exact expect_congr rfl fun t _ => by
    rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

omit [Fintype I] [NeZero p] in
lemma unitBand_gram (hp : p.Prime) (a : I → ZMod p) : Gram (unitBand p a) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [unitBand_density hp]
  exact Gram.density _

end
end Linnik2.Aster

end

/- AsterLaw -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

variable {S : Finset ℕ}
variable {a : ∀ p, I → ZMod p}

def toll (a : ∀ p, I → ZMod p) (S s : Finset ℕ) :=
  part (fun p => branch p (a p)) (fun p => tip p (a p)) S s
def loss (a : ∀ p, I → ZMod p) (S s : Finset ℕ) :=
  part (fun p => gap p (a p)) (fun p => unitBand p (a p)) S s

lemma projected (hp : ∀ p ∈ S, Nat.Prime p)
    (a : ∀ p, I → ZMod p) (c : I → ℂ)
    (W : Finset (Finset ℕ)) (hw : W ⊆ S.powerset.erase ∅) :
    bill c (∏ p ∈ S, unitBand p (a p)) + (∑ s ∈ W, bill c (loss a S s)) ≤
      ∑ s ∈ S.powerset, bill c (toll a S s) :=
  ordered c (fun p _ => gap_gram (a p)) (fun p h => unitBand_gram (hp p h) (a p))
    (fun p h => balance (hp p h) (a p)) W hw

lemma vec_mean [DecidableEq J] {L : J → Type} [∀ j, Fintype (L j)] (f : ∀ j, L j → ℂ) :
    (𝔼 v : ∀ j, L j, ∏ j, f j (v j)) = ∏ j, 𝔼 t, f j t := by
  simp only [expect_eq_sum_div_card,card_univ,Fintype.card_pi,Nat.cast_prod,
    prod_div_distrib,Fintype.prod_sum]

lemma bill_density (F : J → I → ℂ) (c : I → ℂ) :
    bill c (density F) = 𝔼 t, ‖∑ i, c i * F t i‖^2 := by
  have e : (∑ i, ∑ j, c i*conj (c j)*density F i j) =
      𝔼 t, ((‖∑ i, c i * F t i‖^2:ℝ):ℂ) := by
    simp only [density,mul_expect,←expect_sum_comm,←Complex.normSq_eq_norm_sq,
      ←Complex.mul_conj,map_sum,map_mul,sum_mul,mul_sum]
    refine expect_congr rfl fun t _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [bill,e,←Arcade.real_mean,Complex.ofReal_re]

end
end Linnik2.Aster

end

/- AsterPlot -/
section
namespace Linnik2.Aster
open Finset Real
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ}
variable {c : I → ℂ} {b : ℝ}

structure Plot where
  primes : Finset ℕ
  prop : ∀ p ∈ primes, Nat.Prime p

namespace Plot
variable (w : Plot)
instance nz (p : w.primes) : NeZero (p:ℕ) := ⟨(w.prop _ p.property).ne_zero⟩

abbrev Space := ∀ p : w.primes, (ZMod p.val)ˣ

def pulse (a : ∀ p, I → ZMod p) (t : w.Space) (i : I) :=
  ∏ p : w.primes, ZMod.stdAddChar (a p i * (t p).val)

omit [Fintype I] in
theorem rotate (a : ∀ p, I → ZMod p) :
    density (w.pulse a) = ∏ p ∈ w.primes, unitBand p (a p) := by
  funext i j
  simp only [density,pulse,map_prod,←prod_mul_distrib]
  rw [vec_mean (L:=fun p : w.primes => (ZMod p.val)ˣ) (fun p x =>
    ZMod.stdAddChar (a p i * x.val) * conj (ZMod.stdAddChar (a p j * x.val)))]
  have ha (S : Finset ℕ) :
      (∏ p ∈ S, unitBand p (a p)) i j = ∏ p ∈ S, unitBand p (a p) i j := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S hq ih =>
      rw [prod_insert hq,prod_insert hq,Pi.mul_apply,Pi.mul_apply,ih]
  rw [ha,←prod_attach w.primes (fun p => unitBand p (a p) i j)]
  refine prod_congr rfl fun p _ => ?_
  rw [unitBand_density (w.prop _ p.property)]
  rfl

theorem orthogonal (a : ∀ p, I → ZMod p) (c : I → ℂ)
    (W : Finset (Finset ℕ)) (hw : W ⊆ w.primes.powerset.erase ∅) :
    (𝔼 t, ‖∑ i, c i*w.pulse a t i‖^2) + (∑ s ∈ W, bill c (loss a w.primes s)) ≤
      ∑ s ∈ w.primes.powerset, bill c (toll a w.primes s) := by
  rw [←bill_density,w.rotate]
  exact projected w.prop a c W hw

end Plot

end
end Linnik2.Aster

end
