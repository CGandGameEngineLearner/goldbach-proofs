import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U59
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger060 for the common LinnikFiveUnconditional environment.

/- OliveJoint -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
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
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)
variable {M₀ : ℕ} {ℓ : (ZMod M₀)ˣ} {𝒮 : Finset (ZMod M₀)ˣ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {μ η ν τ : ℝ}
variable {o₀ : Run g₀ (k+1) neutral ε}
variable {x₀ : Sample}
variable {p₀ : Lens s r μ} {q₀ : Lens u t μ}
theorem law_limit [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (p₀ : Lens s r μ) (q₀ : Lens u t μ)
    (hs : s ≤ 1) (hu : u ≤ s) (hh : 1.350732 < s+u)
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
end Linnik2.Finch.Pecan

end

/- OliveExact -/
section
namespace Linnik2.Finch.Pecan
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Lilt Holly Elm
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Laurel (Sym act act_sub scaled small)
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
open Pine (Law wave law_level law_fare wave_act wave_unit pair_mix)
variable (ρ : Law)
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
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : 1.350732 < r+t) (he : 0 < ν) :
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
end Linnik2.Finch.Pecan

end

/- BlueOlive -/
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

def tilted (P : Program) (r t : ℝ) : Program := fun d v =>
  (1-selected ρ d v)*gate r (P d v) + selected ρ d v*gate t (P d v)

def tiltedRamp (P : Program) (H R : ℝ) : Program :=
  fun d a => mixRamp H R (P d a) (selected ρ d a)

lemma selected_mem [NeZero d] [NeZero X] (y : ZMod X) :
    selected ρ d (envelope d y) ∈ Set.Icc (0:ℝ) 1 := by
  rw [selected_wave]
  exact wave_unit ρ y

variable {H : ℝ}
def WeightedCost (P : Program) (D : ℝ) :=
  ∀ {r t : ℝ}, 0.468 < t → t ≤ r → r ≤ 1 → D < r+t → Pays (tilted ρ P r t) 2.2043

lemma tilted_pays {P : Program} (hh : WeightedCost ρ P D) (hr : 0 < R)
    (hlo : 0.468 < H-R) (hhi : H+R ≤ 1) (hgap : D < 2*H) :
    Pays (tiltedRamp ρ P H R) 2.2043 := by
  have hu := sub_pos.mpr hgap
  obtain ⟨n,hn⟩ := exists_nat_gt (R/(2*H-D))
  have h₁ : 0 < (n:ℝ) := lt_trans (div_pos hr hu) hn
  have hn' : 0 < n := by exact_mod_cast h₁
  let : NeZero n := ⟨hn'.ne'⟩
  have h₂ : R / n < 2*H-D := (div_lt_iff₀ h₁).mpr
    ((div_lt_iff₀ hu).mp hn |>.trans_eq (mul_comm ..))
  have h₃ (i : Fin n) : Pays (tilted ρ P (rise H R i) (fall H R i)) 2.2043 := by
    obtain ⟨h₄,h₅,h₆⟩ := wedges hr H i
    apply hh (hlo.trans_le h₄) h₅ (h₆.trans hhi)
    rw [wedge_sum]
    linarith only [h₂]
  apply pays_mean h₃
  intro d X _ _ y
  have h₄ : selected ρ d (envelope d y) ∈ Set.Icc (0:ℝ) 1 := selected_mem (d:=d) ρ y
  exact ramp_mean H (P d (envelope d y)) _ hr h₄ n

def pricedTilt {P : Program} (hh : WeightedCost ρ P D) (hr : 0 < R)
    (hlo : 0.468 < H-R) (hhi : H+R ≤ 1) (hgap : D < 2*H) : Label :=
  ⟨tiltedRamp ρ P H R,2.2043,by norm_num,tilted_pays ρ hh hr hlo hhi hgap,by
   intro d X _ _ y
   exact ramp_nn _ _ _ _ (selected_mem (d:=d) ρ y)⟩

lemma law_gate [NeZero X] (d : ℕ) (r t : ℝ) :
    weightAt (tilted ρ plain r t) d X = Finch.Pecan.lawSector ρ d r t := by
  funext y
  simp only [weightAt,tilted,selected_wave,plain,envelope,Finch.Pecan.lawSector,Finch.Holly.mean,
    Finch.Lilt.pulse,Complex.norm_conj]

theorem tilted_plain : WeightedCost ρ plain 1.350732 := by
  intro r t ht hr hs hh ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  simp_rw [law_gate]
  exact Finch.Pecan.exact_lawSector ρ h hv hk ht hr hs hh hν

end
end Linnik2.Blue

end

/- WillowGate -/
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
end Linnik2.Finch.Poppy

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
end Linnik2.Finch.Poppy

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
end Linnik2.Finch.Poppy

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
    (le_of_abs_le (ht.law_cross ρ hf hp hq hu hr.read)) (ht.law_twin ρ (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he,
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end
end Linnik2.Finch.Poppy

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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
def lBlend (D : ℕ) (F G : ZMod N → ℝ) := F + wave ρ D N * (G-F)

lemma Level.lBlend (hf : Level D F) (hg : Level D G) : Level D (Poppy.lBlend ρ D F G) :=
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
end Linnik2.Finch.Poppy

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
    Level D (Poppy.lJoint ρ D F G) := by
  have k := law_level ρ D N
  exact ⟨fun x => by simp only [Poppy.lJoint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Poppy.lJoint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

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
end Linnik2.Finch.Poppy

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
  refine h.act (b:=Saffron.charge i + 1*(Saffron.charge i + Saffron.charge i)) ?_ ?_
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
end Linnik2.Finch.Poppy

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
    (hs : s ≤ 1) (hu : u ≤ s) (hh : 1.500001 < s+u)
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
end Linnik2.Finch.Poppy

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
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : 1.500001 < r+t) (he : 0 < ν) :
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
end Linnik2.Finch.Poppy

end

/- SennaGate -/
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
end Linnik2.Finch.Basil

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
end Linnik2.Finch.Basil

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
end Linnik2.Finch.Basil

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
    (le_of_abs_le (ht.law_cross ρ hf hp hq hu hr.read)) (ht.law_twin ρ (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he,
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end
end Linnik2.Finch.Basil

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
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
def lBlend (D : ℕ) (F G : ZMod N → ℝ) := F + wave ρ D N * (G-F)

lemma Level.lBlend (hf : Level D F) (hg : Level D G) : Level D (Basil.lBlend ρ D F G) :=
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
end Linnik2.Finch.Basil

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
    Level D (Basil.lJoint ρ D F G) := by
  have k := law_level ρ D N
  exact ⟨fun x => by simp only [Basil.lJoint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Basil.lJoint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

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
end Linnik2.Finch.Basil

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
  refine h.act (b:=Rye.charge i + 1*(Rye.charge i + Rye.charge i)) ?_ ?_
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
end Linnik2.Finch.Basil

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
    (hs : s ≤ 1) (hu : u ≤ s) (hh : 1.451 < s+u)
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
end Linnik2.Finch.Basil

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
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : 1.451 < r+t) (he : 0 < ν) :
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
end Linnik2.Finch.Basil

end

/- IndigoGate -/
section
namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
end Linnik2.Finch.Garnet

namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  have hx (x : ℝ) (h : 0 ≤ x) : Geode.charge i*x ≤ total i x ∧
      Geode.charge i*x+Geode.charge i*x ≤ total i x ∧
      Geode.charge i*x+(Geode.charge i*x+Geode.charge i*x) ≤ total i x := by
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
end Linnik2.Finch.Garnet

namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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

lemma Level.lBlend (hf : Level D F) (hg : Level D G) : Level D (Garnet.lBlend ρ D F G) :=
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
end Linnik2.Finch.Garnet

namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    Level D (Garnet.lJoint ρ D F G) := by
  have k := law_level ρ D N
  exact ⟨fun x => by simp only [Garnet.lJoint,h.even x,j.even x,k.even x],
    fun hv x => by simp only [Garnet.lJoint,h.fixed hv,j.fixed hv,k.fixed hv]⟩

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
end Linnik2.Finch.Garnet

namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
  refine h.act (b:=Geode.charge i + 1*(Geode.charge i + Geode.charge i)) ?_ ?_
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
end Linnik2.Finch.Garnet

namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    (hs : s ≤ 1) (hu : u ≤ s) (hh : 1.401 < s+u)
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
end Linnik2.Finch.Garnet

namespace Linnik2.Finch.Garnet
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Spectral Metre Gem Geode
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I J A B L U E F : Type} {r s t q a b c d δ ε u v w l h : ℝ} {m n : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype L] [Fintype U]
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean (span span_grows)
open Inlet Model Cubes.Full.Half Marina
open Cubes.AP Cubes.Full Cubes Wheel
open Seam (Sym act act_sub scaled small)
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
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1) (hh : 1.401 < r+t) (he : 0 < ν) :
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
end Linnik2.Finch.Garnet

end

/- BlueIris -/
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

lemma joint_law [NeZero X] [NeZero d] (r t : ℝ) :
    weightAt (tilted ρ joint r t) d X = Finch.Garnet.lawSector ρ d r t := by
  funext y
  rw [weightAt,tilted,selected_wave,joint_mean,Finch.Garnet.lawSector]
  rfl

theorem tilted_joint : WeightedCost ρ joint 1.401 := by
  intro r t ht hr hs hh ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  have eq (q X : ℕ) [NeZero X] :
      weightAt (tilted ρ joint r t) q.factorial X = Finch.Garnet.lawSector ρ q.factorial r t :=
    joint_law ρ r t
  simp_rw [eq]
  exact Finch.Garnet.exact_lawSector ρ h hv hk ht hr hs hh hν

lemma strong_law [NeZero X] [NeZero d] (r t : ℝ) :
    weightAt (tilted ρ strong r t) d X = Finch.Basil.lawSector ρ d r t := by
  funext y
  rw [weightAt,tilted,selected_wave,strong_mean,Finch.Basil.lawSector]
  rfl

theorem tilted_strong : WeightedCost ρ strong 1.451 := by
  intro r t ht hr hs hh ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  have eq (q X : ℕ) [NeZero X] :
      weightAt (tilted ρ strong r t) q.factorial X = Finch.Basil.lawSector ρ q.factorial r t :=
    strong_law ρ r t
  simp_rw [eq]
  exact Finch.Basil.exact_lawSector ρ h hv hk ht hr hs hh hν

lemma pureV_law [NeZero X] [NeZero d] (r t : ℝ) :
    weightAt (tilted ρ pureV r t) d X = Finch.Poppy.lawSector ρ d r t := by
  funext y
  rw [weightAt,tilted,selected_wave,pureV_mean,Finch.Poppy.lawSector]
  rfl

theorem tilted_pureV : WeightedCost ρ pureV 1.500001 := by
  intro r t ht hr hs hh ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  have eq (q X : ℕ) [NeZero X] :
      weightAt (tilted ρ pureV r t) q.factorial X = Finch.Poppy.lawSector ρ q.factorial r t :=
    pureV_law ρ r t
  simp_rw [eq]
  exact Finch.Poppy.exact_lawSector ρ h hv hk ht hr hs hh hν

theorem tilted_square {r t : ℝ} (ht : 0 ≤ t) (hr : t ≤ r) (hs : r ≤ 1)
    (hd : 1.000002 < r+t) : Pays (tilted ρ squared r t) 2.2043 := by
  have h : tilted ρ squared r t = tilted ρ pureV ((1+r)/2) ((1+t)/2) := by
    funext d v
    simp only [tilted,pureV_switch]
  rw [h]
  apply tilted_pureV ρ <;> linarith only [ht,hr,hs,hd]

end
end Linnik2.Blue

end

/- DahliaPattern -/
section
namespace Linnik2.Finch.Dahlia
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I : Type} [Fintype I] {r a δ ε : ℝ} {m n : ℕ}
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note} {P R : Note} {U V : ℂ}

structure Pattern where
  u : ℝ
  hu : 0 ≤ u
  w : ∀ D : ℕ, Fin D → ℝ
  nn : ∀ D i, 0 ≤ w D i
  total : ∀ D : ℕ, [NeZero D] → u + ∑ i, w D i = 1

  edge : ℝ := 0
  safe : edge = 0 ∨ (0 ≤ edge ∧ 4*edge ≤ u ∧ ∀ (D : ℕ) (i : Fin D), 4*edge ≤ (D:ℝ)*w D i) :=
    by left; rfl

namespace Pattern
variable (z : Pattern)

lemma guard : 0 ≤ z.edge ∧ 4*z.edge ≤ z.u ∧ ∀ (D : ℕ) (i : Fin D), 4*z.edge ≤ (D:ℝ)*z.w D i := by
  rcases z.safe with h|h
  · simp only [h,mul_zero]
    exact ⟨le_rfl,z.hu,fun D i => mul_nonneg (Nat.cast_nonneg _) (z.nn D i)⟩
  exact h

def jump (v : Fin D → ℝ) (i : Fin D) := v i-v (finRotate D i)
def move (x : Fin D → ℝ) := 𝔼 i, (jump x i)^2
def tangent (r x : Fin D → ℝ) := 𝔼 i, (2*jump r i*jump x i-(jump r i)^2)

def value (p : Fin D → Note) (y : Fin D → ℂ) :=
  z.u*(𝔼 i, tip (p i) (y i)) + (∑ i, z.w D i * vote (p i) (y i)) +
    z.edge * tangent (fun i => (p i).2) (fun i => tip (p i) (y i))
def merit (y : Fin D → ℂ) :=
  z.u*(𝔼 i, ‖y i‖) + (∑ i, z.w D i * Violet.mass ‖y i‖) +
    z.edge * move (fun i => ‖y i‖)
def test (p : Fin D → Note) (x : ZMod N) :=
  z.value p (pulse N D x)
def size (D : ℕ) (x : ZMod N) := z.merit (pulse N D x)
def dual (p q' : Fin D → Note) (x y : ZMod N) :=
  Complex.ofReal (z.test p y + z.test q' (x-y))

def Permit (c : ℝ) :=
  ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ a : ℝ,
    ∀ {D N : ℕ} [NeZero D] [NeZero N] [NeZero (span D N)]
    (S T : Set (ZMod N)) (p q' : Fin D → Note), (∀ i, OK (p i)) → (∀ i, OK (q' i)) →
    2/((span D N*D:ℕ):ℝ) ≤ δ → (∀ x ∈ S, Quiet D (m*2^D) δ x) →
    Azalea.Curve S T (z.dual p q') c a

lemma u_le : z.u ≤ 1 := by
  exact (le_add_of_nonneg_right (sum_nonneg (s:=univ) (fun i _ => z.nn 1 i))).trans_eq
    (z.total 1)

def mix (y : Pattern) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : Pattern where
  u := t*z.u + (1-t)*y.u
  hu := add_nonneg (mul_nonneg h.1 z.hu) (mul_nonneg (sub_nonneg.mpr h.2) y.hu)
  w D i := t*z.w D i + (1-t)*y.w D i
  nn D i := add_nonneg (mul_nonneg h.1 (z.nn D i))
    (mul_nonneg (sub_nonneg.mpr h.2) (y.nn D i))
  total D _ := by
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    linear_combination t * z.total D + (1-t)*y.total D
  edge := t*z.edge + (1-t)*y.edge
  safe := by
    have ha := sub_nonneg.mpr h.2
    refine Or.inr ⟨add_nonneg (mul_nonneg h.1 z.guard.1) (mul_nonneg ha y.guard.1),?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left z.guard.2.1 h.1,
        mul_le_mul_of_nonneg_left y.guard.2.1 ha]
    intro D i
    linarith only [mul_le_mul_of_nonneg_left (z.guard.2.2 D i) h.1,
      mul_le_mul_of_nonneg_left (y.guard.2.2 D i) ha]

omit [NeZero D] in
lemma mix_dual (y : Pattern) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) (p q' : Fin D → Note) :
    (z.mix y h).dual (N:=N) p q' =
      (t:ℂ) • z.dual p q' + ((1-t:ℝ):ℂ) • y.dual p q' := by
  funext x v
  simp only [dual,test,value,mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,←Complex.ofReal_mul,
    ←Complex.ofReal_add,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  congr 1
  ring

omit [NeZero D] in
lemma mix_size (y : Pattern) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) (x : ZMod N) :
    (z.mix y h).size D x = t*z.size D x+(1-t)*y.size D x := by
  simp only [size,merit,mix,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  ring

end Pattern

class Chosen (cutoff : outParam ℝ) where
  filterShape : Pattern
  joint : filterShape.Permit cutoff
  first : 1 ≤ cutoff

end
end Linnik2.Finch.Dahlia

end

/- DahliaMix -/
section
namespace Linnik2.Finch.Dahlia
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I : Type} [Fintype I] {r a δ ε : ℝ} {m n : ℕ}
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note} {P R : Note} {U V : ℂ}

namespace Pattern
variable {z y : Pattern} {t c b : ℝ}

lemma permit_mix (h₁ : z.Permit c) (h₂ : y.Permit b) (h : t ∈ Set.Icc (0:ℝ) 1) :
    (z.mix y h).Permit (t*c + (1-t)*b) := by
  obtain ⟨k,δ,hδ,a,ha⟩ := h₁
  obtain ⟨l,ε,hε,d,hd⟩ := h₂
  refine ⟨max k l,min δ ε,lt_min hδ hε,2*((t+t^2)*a+((1-t)+(1-t)^2)*d),?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  rw [mix_dual]
  have hu : ∀ x ∈ S, Quiet D (k*2^D) δ x := by
    intro x hx j hj
    exact (hs x hx j (Icc_subset_Icc le_rfl (Nat.mul_le_mul_right _
      (le_max_left k l)) hj)).trans (min_le_left ..)
  have hv : ∀ x ∈ S, Quiet D (l*2^D) ε x := by
    intro x hx j hj
    exact (hs x hx j (Icc_subset_Icc le_rfl (Nat.mul_le_mul_right _
      (le_max_right k l)) hj)).trans (min_le_right ..)
  exact ((ha S T p q' hp hq (hm.trans (min_le_left ..)) hu).scale h.1).add
    ((hd S T p q' hp hq (hm.trans (min_le_right ..)) hv).scale (sub_nonneg.mpr h.2))

def linear : Pattern where
  u := 1
  hu := zero_le_one
  w _ _ := 0
  nn _ _ := le_rfl
  total _ _ := by simp

omit [NeZero D] in
lemma linear_dual (p q' : Fin D → Note) :
    linear.dual (N:=N) p q' = Lilt.duet (fun i => (p i).1) (fun i => (q' i).1) := by
  funext x y
  simp only [dual,test,value,linear,zero_mul,sum_const_zero,add_zero,one_mul,tip,
    Lilt.duet,Lilt.score,Lilt.pulse,pulse]

lemma permit_linear : linear.Permit 1.350732 := by
  obtain ⟨m,δ,hδ,a,ha⟩ := Lilt.joint1350732
  refine ⟨m,δ,hδ,a,?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  rw [linear_dual, show (1.350732:ℝ) = 1350732/1000000 by norm_num]
  apply Azalea.upgrade
  exact ha S T (fun i => (p i).1) (fun i => (q' i).1)
    (fun i => (hp i).1) (fun i => (hq i).1) hm hs

def quad (ρ : Pine.Law) : Pattern where
  u := 0
  hu := le_rfl
  w := ρ.p
  nn := ρ.nn
  total D _ := by rw [zero_add,ρ.total D]

omit [NeZero D] in
lemma quad_dual (ρ : Pine.Law) (p q' : Fin D → Note) :
    (quad ρ).dual (N:=N) p q' =
      fun x y => Complex.ofReal (select ρ p y + select ρ q' (x-y)) := by
  funext x y
  simp only [dual,test,value,quad,zero_mul,zero_add,add_zero,select]

lemma permit_quad (ρ : Pine.Law) (hc : 1.5 < c) : (quad ρ).Permit c := by
  refine ⟨1,c-1.5,sub_pos.mpr hc,400,?_⟩
  intro D N _ _ _ S T p q' hp hq _ hs
  have he := weighted (T:=T) ρ hp hq (sub_nonneg.mpr hc.le) hs
  rw [show (1.5:ℝ)+(c-1.5)=c by ring] at he
  rw [quad_dual]
  exact Azalea.upgrade he

end Pattern

end
end Linnik2.Finch.Dahlia

end

/- DahliaUniform -/
section
namespace Linnik2.Finch.Dahlia
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section

variable {I : Type} [Fintype I] {r a δ ε : ℝ} {m n : ℕ}
variable {N : ℕ} [NeZero N]
variable {S T : Set (ZMod N)} {Q K : ZMod N → ZMod N → ℂ}

open Skew.Band.Mean Inlet Model Cubes.Full.Half
variable {D : ℕ} [NeZero D] {p q' : Fin D → Note} {P R : Note} {U V : ℂ}

namespace Pattern

def spread {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : Pattern where
  u := t
  hu := h.1
  w D _ := (1-t)/(D:ℝ)
  nn D _ := div_nonneg (sub_nonneg.mpr h.2) (Nat.cast_nonneg _)
  total D _ := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (NeZero.ne _)]
    ring

omit [NeZero D] in
lemma spread_value {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1)
    (p : Fin D → Note) (y : Fin D → ℂ) :
    (spread h).value p y = 𝔼 i, (t*tip (p i) (y i)+(1-t)*vote (p i) (y i)) := by
  simp only [value,spread,sum_add_distrib,←mul_sum,expect_eq_sum_div_card,
    card_univ,Fintype.card_fin]
  ring

def shapeMetre := spread (t:=5/9) (by constructor <;> norm_num)

omit [NeZero D] in
lemma testMetre (p : Fin D → Note) (x : ZMod N) :
    shapeMetre.test p x = Metre.score p x := by
  rw [shapeMetre,test,spread_value,Metre.score]
  refine expect_congr rfl fun i _ => ?_
  simp only [vote,Metre.vote,Metre.tip,Metre.pulse,tip,pulse]
  ring

theorem permitMetre : shapeMetre.Permit 1.401 := by
  obtain ⟨m,δ,hδ,a,ha⟩ := Metre.joint1401
  refine ⟨m,δ,hδ,a,?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  have he : shapeMetre.dual (N:=N) p q' = Metre.duet p q' := by
    funext x y
    rw [dual,testMetre,testMetre,Metre.duet]
  rw [he]
  exact Azalea.upgrade (ha S T p q' hp hq hm hs)

def shapeLoam := spread (t:=1/5) (by constructor <;> norm_num)

omit [NeZero D] in
lemma testLoam (p : Fin D → Note) (x : ZMod N) :
    shapeLoam.test p x = Loam.score p x := by
  rw [shapeLoam,test,spread_value,Loam.score]
  refine expect_congr rfl fun i _ => ?_
  simp only [vote,Loam.vote,Loam.tip,Loam.pulse,tip,pulse]
  ring

theorem permitLoam : shapeLoam.Permit 1.451 := by
  obtain ⟨m,δ,hδ,a,ha⟩ := Loam.joint1451
  refine ⟨m,δ,hδ,a,?_⟩
  intro D N _ _ _ S T p q' hp hq hm hs
  have he : shapeLoam.dual (N:=N) p q' = Loam.duet p q' := by
    funext x y
    rw [dual,testLoam,testLoam,Loam.duet]
  rw [he]
  exact Azalea.upgrade (ha S T p q' hp hq hm hs)

end Pattern

end
end Linnik2.Finch.Dahlia

end

/- BluePattern -/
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

def profile (z : Pattern) : Program := fun d v =>
  z.u * (𝔼 i, v i) + (∑ i, z.w d i * Finch.Violet.mass (v i)) + z.edge*Pattern.move v

lemma profile_size (z : Pattern) [NeZero X] (y : ZMod X) :
    profile z d (envelope d y) = z.size d y := by
  simp only [profile,envelope,Finch.Dahlia.Pattern.size,Finch.Dahlia.Pattern.merit,
    Finch.Jewel.pulse,Complex.norm_conj]
  rfl

def Qualified (P : Program) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∃ z : Pattern, z.Permit c ∧
    ∀ d : ℕ, [NeZero d] → ∀ v, P d v = profile z d v

def couple (t : ℝ) (P Q : Program) : Program :=
  fun d v => t*P d v+(1-t)*Q d v

lemma Qualified.couple_cost (hP : Qualified P c) (hQ : Qualified Q D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Qualified (couple t P Q) (t*c+(1-t)*D) := by
  obtain ⟨hc,z,hz,he⟩ := hP
  obtain ⟨hd,y,hy,hf⟩ := hQ
  refine ⟨?_,z.mix y ht,Finch.Dahlia.Pattern.permit_mix hz hy ht,?_⟩
  · nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hd)]
  intro d _ v
  rw [couple,he,hf]
  simp only [profile,Finch.Dahlia.Pattern.mix,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  ring

theorem plain_qualified : Qualified plain 1.350732 := by
  refine ⟨by norm_num,_,Finch.Dahlia.Pattern.permit_linear,?_⟩
  intro d _ v
  simp [profile,plain,Finch.Dahlia.Pattern.linear]

def shaped (ρ : Law) : Program := fun d v => (1+selected ρ d v)/2

theorem shaped_qualified (hc : 1.5 < c) : Qualified (shaped ρ) c := by
  refine ⟨by linarith,_,Finch.Dahlia.Pattern.permit_quad ρ hc,?_⟩
  intro d _ v
  simp only [profile,Finch.Dahlia.Pattern.quad,zero_mul,zero_add,add_zero,shaped,selected,Finch.Violet.mass,
    ←mul_div_assoc,←sum_div,mul_add,sum_add_distrib,←sum_mul,ρ.total]
  rw [show (∑ i, ρ.p d i * (2 * v i ^ 2)) = 2*∑ i, ρ.p d i * v i^2 by
    simp only [mul_left_comm (ρ.p d _) 2,←mul_sum] ]
  ring

end
end Linnik2.Blue

end

/- BlueSpread -/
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

lemma profile_spread [NeZero d] (ht : t ∈ Set.Icc (0:ℝ) 1) (v : Fin d → ℝ) :
    profile (Finch.Dahlia.Pattern.spread ht) d v =
      t*plain d v+(1-t)*((1+squared d v)/2) := by
  have hm : (𝔼 i, Finch.Violet.mass (v i)) = (1+squared d v)/2 := by
    simp only [Finch.Violet.mass,zero_mul,zero_add,←expect_div,
      expect_add_distrib,←mul_expect,expect_const univ_nonempty,squared]
    ring
  rw [←hm]
  simp only [profile,Finch.Dahlia.Pattern.spread,plain,←mul_sum,expect_eq_sum_div_card,
    card_univ,Fintype.card_fin]
  ring

theorem joint_qualified : Qualified joint 1.401 := by
  refine ⟨by norm_num,_,Finch.Dahlia.Pattern.permitMetre,?_⟩
  intro d _ v
  rw [Finch.Dahlia.Pattern.shapeMetre,profile_spread,joint]
  ring

theorem strong_qualified : Qualified strong 1.451 := by
  refine ⟨by norm_num,_,Finch.Dahlia.Pattern.permitLoam,?_⟩
  intro d _ v
  rw [Finch.Dahlia.Pattern.shapeLoam,profile_spread,strong]
  ring

end
end Linnik2.Blue

end

/- SandalMove -/
section
namespace Linnik2.Finch.Dahlia.Pattern
open Finset ZMod Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {D : ℕ} {p : Fin D → Note} {r x y : Fin D → ℝ}
variable (z : Pattern)

lemma rot (v : Fin D → ℝ) : (𝔼 i, v (finRotate D i)) = 𝔼 i, v i := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,Equiv.sum_comp (finRotate D) v]

lemma move_nn (x : Fin D → ℝ) : 0 ≤ move x := expect_nonneg fun _ _ => sq_nonneg _

lemma cap_pair {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (a-b)^2 ≤ (1-a^2)+(1-b^2) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2),
    mul_nonneg ha.1 (sub_nonneg.mpr ha.2),mul_nonneg hb.1 (sub_nonneg.mpr hb.2)]

lemma move_cap (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    move r ≤ 2*(𝔼 i, (1-r i^2)) := by
  have h := expect_le_expect (s:=univ) fun i _ => cap_pair (hr i) (hr (finRotate D i))
  rw [expect_add_distrib,rot (fun i => 1-r i^2),← two_mul] at h
  exact h

def lap (r : Fin D → ℝ) (i : Fin D) := jump r i - jump r ((finRotate D).symm i)

lemma lap_range (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (i : Fin D) :
    lap r i ∈ Set.Icc (-2:ℝ) 2 := by
  simp only [lap,jump,Equiv.apply_symm_apply]
  constructor <;> linarith only [(hr i).1,(hr i).2,(hr (finRotate D i)).1,(hr (finRotate D i)).2,
    (hr ((finRotate D).symm i)).1,(hr ((finRotate D).symm i)).2]

lemma lap_sum (r x : Fin D → ℝ) :
    (𝔼 i, jump r i * jump x i) = 𝔼 i, lap r i * x i := by
  have h := rot (fun i => jump r ((finRotate D).symm i) * x i)
  simp only [Equiv.symm_apply_apply] at h
  simp only [lap,show ∀ i, jump x i = x i-x (finRotate D i) from fun _ => rfl,
    mul_sub,sub_mul,expect_sub_distrib,h]

lemma tangent_eq (r x : Fin D → ℝ) :
    tangent r x = 2*(𝔼 i, lap r i*x i) - move r := by
  simp only [tangent,move,mul_assoc,expect_sub_distrib,←mul_expect,lap_sum]

lemma tangent_self (r : Fin D → ℝ) : tangent r r = move r := by
  unfold tangent move
  exact expect_congr rfl fun _ _ => by ring

lemma tangent_le (r x : Fin D → ℝ) : tangent r x ≤ move x := by
  exact expect_le_expect fun i _ => by nlinarith only [sq_nonneg (jump r i - jump x i)]

lemma w_shift (v : Fin D → ℝ) : (𝔼 i, (D:ℝ) * (z.w D i * v i)) =
    ∑ i, z.w D i * v i := by
  cases D with
  | zero => simp [expect_eq_sum_div_card,Finset.univ_eq_empty]
  | succ D =>
    rw [expect_eq_sum_div_card,←mul_sum,card_univ,Fintype.card_fin,mul_div_cancel_left₀]
    positivity

end
end Linnik2.Finch.Dahlia.Pattern

end

/- SandalLine -/
section
namespace Linnik2.Finch.Dahlia.Pattern
open Finset ZMod Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {D : ℕ} {p : Fin D → Note} {r x y : Fin D → ℝ}
variable (z : Pattern)

def intercept (r : Fin D → ℝ) :=
  (∑ i, z.w D i*((1-r i^2)/2)) - z.edge*move r
def slope (r : Fin D → ℝ) (i : Fin D) :=
  z.u+2*z.edge*lap r i + (D:ℝ)*(z.w D i*r i)
def ruler (r x : Fin D → ℝ) :=
  z.intercept r + (𝔼 i, z.slope r i*x i)
def reward (x : Fin D → ℝ) :=
  z.u * (𝔼 i, x i) + (∑ i, z.w D i*Violet.mass (x i)) + z.edge*move x

lemma allowance (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    z.edge*move r ≤ ∑ i, z.w D i*((1-r i^2)/2) := by
  rw [←w_shift z (fun i => (1-r i^2)/2)]
  refine (mul_le_mul_of_nonneg_left (move_cap hr) z.guard.1).trans ?_
  rw [←mul_assoc,mul_expect]
  refine expect_le_expect fun i _ => ?_
  have hh : 0 ≤ 1-r i^2 := by nlinarith only [(hr i).1,(hr i).2]
  linarith only [mul_le_mul_of_nonneg_right (z.guard.2.2 D i) hh]

lemma intercept_nn (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ z.intercept r := sub_nonneg.mpr (z.allowance hr)

lemma slope_nn (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (i : Fin D) : 0 ≤ z.slope r i := by
  refine add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (z.nn D i) (hr i).1))
  linarith only [z.guard.2.1,mul_le_mul_of_nonneg_left (lap_range hr i).1 z.guard.1]

lemma ruler_eq (r x : Fin D → ℝ) :
    z.ruler r x = z.u*(𝔼 i, x i) + (∑ i, z.w D i*(r i*x i+(1-r i^2)/2)) +
      z.edge*tangent r x := by
  simp only [ruler,slope,intercept,add_mul,mul_assoc,expect_add_distrib,
    tangent_eq,mul_add,sum_add_distrib]
  rw [z.w_shift (fun i => r i*x i)]
  simp only [←mul_expect]
  ring

lemma ruler_value (p : Fin D → Note) (u : Fin D → ℂ) :
    z.value p u = z.ruler (fun i => (p i).2) (fun i => tip (p i) (u i)) := by
  rw [ruler_eq,value]
  congr 2
  exact sum_congr rfl fun i _ => by unfold vote; ring

lemma ruler_reward (r x : Fin D → ℝ) : z.ruler r x ≤ z.reward x := by
  rw [ruler_eq,reward]
  refine add_le_add (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
    (mul_le_mul_of_nonneg_left (tangent_le r x) z.guard.1)
  apply mul_le_mul_of_nonneg_left _ (z.nn D i)
  unfold Violet.mass
  nlinarith only [sq_nonneg (r i-x i)]

lemma reward_le [NeZero D] (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) : z.reward x ≤ 1 := by
  rw [reward,add_assoc]
  refine le_trans ?_ (z.total D).le
  refine add_le_add (mul_le_of_le_one_right z.hu (expect_le univ_nonempty fun i _ => (hx i).2))
    ((add_le_add le_rfl (z.allowance hx)).trans ?_)
  rw [←sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold Violet.mass; exact le_of_eq (by ring)

end
end Linnik2.Finch.Dahlia.Pattern

end

/- SandalScore -/
section
namespace Linnik2.Finch.Dahlia.Pattern
open Finset ZMod Jewel
open Metre (Note OK)
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {D : ℕ} {p : Fin D → Note} {r x y : Fin D → ℝ}
variable (z : Pattern)

lemma line_total [NeZero D] (r : Fin D → ℝ) :
    z.intercept r + (𝔼 i, z.slope r i) ≤ 1 := by
  simpa only [ruler,mul_one] using (z.ruler_reward r (fun _ => 1)).trans
    (z.reward_le (fun _ => ⟨zero_le_one,le_rfl⟩))

lemma ruler_abs (hr : ∀ i, r i ∈ Set.Icc (0:ℝ) 1) (hx : ∀ i, |x i| ≤ y i) :
    |z.ruler r x| ≤ z.reward y := by
  refine le_trans ?_ (z.ruler_reward r y)
  unfold ruler
  refine (abs_add_le ..).trans (add_le_add (abs_of_nonneg (z.intercept_nn hr)).le
    ((abs_expect_le _ _).trans (expect_le_expect fun i _ => ?_)))
  rw [abs_mul,abs_of_nonneg (z.slope_nn hr i)]
  exact mul_le_mul_of_nonneg_left (hx i) (z.slope_nn hr i)

lemma value_abs (hp : ∀ i, OK (p i)) (u : Fin D → ℂ) :
    |z.value p u| ≤ z.merit u := by
  rw [z.ruler_value]
  refine z.ruler_abs (fun i => (hp i).2) (fun i => ?_)
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj,(hp i).1,one_mul])

end
end Linnik2.Finch.Dahlia.Pattern

end

/- ChicoryGain -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Dahlia
open Dahlia.Chosen
open Jewel (pulse tip vote)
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

omit [NeZero D] in
lemma pulse_neg (x : ZMod N) (i : Fin D) : pulse N D (-x) i = conj (pulse N D x i) := by
  simp only [pulse,symb,neg_mul,neg_neg,char_neg,map_div₀,map_sum,map_natCast,starRingEnd_self_apply]
variable {ζ₀ : ℝ} [Chosen ζ₀]

def score (p : Fin D → Note) (x : ZMod N) := filterShape.test p x
def mean (D : ℕ) (x : ZMod N) := filterShape.size D x
def duet (p q' : Fin D → Note) (x y : ZMod N) :=
  Complex.ofReal (score p y + score q' (x-y))

lemma mean_le (x : ZMod N) : mean D x ≤ 1 := by
  exact filterShape.reward_le fun i => ⟨norm_nonneg _,pulse_bound x i⟩

omit [NeZero D] in
lemma Aligned.score_le (hp : Aligned p) (x : ZMod N) : |score p x| ≤ mean D x := by
  exact filterShape.value_abs hp (pulse N D x)

omit [NeZero D] in
lemma score_neg (p : Fin D → Note) (x : ZMod N) : score p (-x) = score (fun i => other (p i)) x := by
  simp only [score,Pattern.test,Pattern.value,pulse_neg,vote,tip,other,starRingEnd_self_apply,←map_mul,Complex.conj_re]

omit [NeZero D] in
lemma mean_neg (x : ZMod N) : mean D (-x) = mean D x := by
  simp only [mean,Pattern.size,Pattern.merit,pulse_neg,Complex.norm_conj]

lemma Aligned.abs (hp : Aligned p) (x : ZMod N) : |score p x| ≤ 1 :=
  (hp.score_le x).trans (mean_le _)

end
end Linnik2.Finch.Chicory

end

/- ChicoryNet -/
section
namespace Linnik2.Finch.Chicory
open Function Finset Real Filter ZMod Cairn Mesa Sprig Oar Ore Spectral Dahlia
open Dahlia.Chosen
open Jewel (pulse tip vote)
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

open Violet (takeNote ok_takeNote best_vote)

lemma best_tip (z : ℂ) : tip (takeNote z) z = ‖z‖ := by
  by_cases h : z = 0
  · simp [tip,h]
  have ht : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  simp only [tip,takeNote,h,↓reduceIte,map_div₀,Complex.conj_ofReal]
  rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _ ht,Complex.ofReal_re]

variable {ζ₀ : ℝ} [Chosen ζ₀]

structure Grid (D : ℕ) (W : Finset (Fin D → Note)) (r s : ℝ) : Prop where
  ne : W.Nonempty
  ok : ∀ p ∈ W, Aligned p
  hit : ∀ {N : ℕ} [NeZero N] (x : ZMod N), s ≤ mean D x → ∃ p ∈ W, r < score p x

lemma find_grid (D : ℕ) [NeZero D] (h : r < s) :
    ∃ W, Grid D W r s := by
  let K := Metric.closedBall (0 : Fin D → ℂ) 1 ∩
    {z | s ≤ filterShape.merit z}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_le continuous_const
    unfold Pattern.merit
    simp only [Violet.mass,Pattern.move,Pattern.jump,Fintype.expect_eq_sum_div_card]
    fun_prop
  let E := {p : Fin D → Note // Aligned p}
  let U (p : E) := {z : Fin D → ℂ | r < filterShape.value p.val z}
  have hU (p : E) : IsOpen (U p) := by
    apply isOpen_lt continuous_const
    unfold Pattern.value
    simp only [vote,tip,Pattern.tangent,Pattern.jump,Fintype.expect_eq_sum_div_card]
    fun_prop
  have hball (z : Fin D → ℂ) : z ∈ Metric.closedBall (0 : Fin D → ℂ) 1 ↔ ∀ i, ‖z i‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  have hsub : K ⊆ ⋃ p, U p := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨fun i => takeNote (z i),
      fun i => ok_takeNote ((hball z).mp hz.1 i)⟩, ?_⟩
    change r < filterShape.value (fun i => takeNote (z i)) z
    simp only [Pattern.value,best_tip,best_vote]
    rw [show (fun i => (takeNote (z i)).2) = (fun i => ‖z i‖) from rfl,Pattern.tangent_self]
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
end Linnik2.Finch.Chicory

end
