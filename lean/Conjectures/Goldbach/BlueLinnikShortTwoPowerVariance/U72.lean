import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U71
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger072 for the common LinnikFiveUnconditional environment.

/- CanopyRear -/
section
namespace Linnik2.Finch.Gannet.Canopy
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

open Lilac
variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable {M : I → Lane} {A B : I → ℝ} {r' t' : ℝ}
variable  (P₁ : FilterPair L r t μ) (U : Team M A B μ)
variable [NeZero D]

lemma low_earned (h : Gates I) (hμ : 0 ≤ μ)
    (he : ((Fintype.card I:ℝ)+1)*μ ≤ ε) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-ε)*(if t ≤ L.glow D x ∨ opens h.low B (fun j => (M j).glow D x)
    then (1:ℝ) else 0) ≤
    2*(layout P₁ U h).layer D N i x - ((layout P₁ U h).layer D N i x)^2 := by
  let H := P₁.low
  let K := cut U.down (upwards h.low)
  let E := H+(1-H)*K
  change _ ≤ 2*E D N i x - (E D N i x)^2
  have hh := P₁.smooth.unit D N i x
  have hk := (cut_soft U.weak (upwards h.low)).unit D N i x
  apply back_gate ((union_soft P₁.smooth (cut_soft U.weak (upwards h.low))).unit D N i x)
  have hn : 0 ≤ (Fintype.card I:ℝ) * μ := by positivity
  change _ → 1-(H D N i x+(1-H D N i x)*K D N i x) ≤ ε
  rintro (h₁|h₂)
  · have ha : 1-H D N i x ≤ μ := P₁.glow D N i x hi h₁
    have hb : 0 ≤ (1-H D N i x)*K D N i x := mul_nonneg (sub_nonneg.mpr hh.2) hk.1
    linarith only [he,ha,hb,hn]
  have hv : 1-K D N i x ≤ (Fintype.card I:ℝ)*μ := by
    unfold K
    rw [cut_at]
    exact into (fun j => (U.weak j).unit D N i x) hμ
      (fun j => U.rear j D N i x hi) h₂
  have hb : 0 ≤ H D N i x*(1-K D N i x) := mul_nonneg hh.1 (sub_nonneg.mpr hk.2)
  linarith only [hb,hv,he,hμ]

lemma paid (h : Gates I) (hμ : 0 ≤ μ)
    (he : ((Fintype.card I:ℝ)+1)*μ ≤ ε) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-ε) * award ρ L M A B r t h D x ≤ lJoint ρ D
      ((layout P₁ U h).top D N i) ((layout P₁ U h).layer D N i) x := by
  have hw : wave ρ D N x ∈ Set.Icc (0:ℝ) 1 := wave_unit ρ x
  unfold award lJoint
  rw [mul_add,mul_left_comm (1-ε),mul_left_comm (1-ε)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (top_earned P₁ U h hμ he hi x) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (low_earned P₁ U h hμ he hi x) hw.1)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyDelivery -/
section
namespace Linnik2.Finch.Gannet.Canopy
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

open Lilac
variable {L K : Lane} {p₁ p₂ q₁ q₂ : ℕ → ZMod N → ℝ}

open Landing Wheel.Mixed GridCS
open Sieve.Shell (exponent)
open Yarrow
variable {P Y Ω W H G₁ J₁ : ZMod N → ℝ} {R : ℝ}
open Pine (wave wave_unit pair_mix)
variable (ρ : Pine.Law)
variable {C : I → J → Lane}

variable {M₀ r₀ g₀ t₀ : ℕ}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable {o : Run g₀ (t₀+1) neutral ε} {o₀ : Run g₀ (k+1) neutral ε}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}

variable {M : I → Lane} {A B : I → ℝ} {r' t' : ℝ}

theorem deliver [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hL : Fits L r t) (hK : ∀ j, Fits (M j) (max (A j) (B j)) (min (A j) (B j)))
    (hc : Gates I) (he : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w₀ [NeZero w₀], w₀ ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w₀ (fixedWeight q x) (A₁ j x)
        (award ρ L M A B r t hc q.factorial) 2.2043 ν := by
  let η := min (ν/47) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/4 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  let μ := η/((Fintype.card I:ℝ)+1)
  have hm : 0 < μ := by unfold μ; positivity
  have hh : ((Fintype.card I:ℝ)+1)*μ ≤ η :=
    (mul_div_cancel₀ _ (by positivity)).le
  obtain ⟨P⟩ := hL _ hm
  obtain ⟨Q⟩ := team hK hm
  filter_upwards [many_limit ρ (layout (rays P) Q hc) h hv hk hη (hη'.trans (by norm_num))] with j hj
  obtain ⟨i,hi,hn⟩ := (hj.and (lowFee_tends.eventually (ge_mem_nhds (half_pos hm)))).exists
  filter_upwards [hi] with q hq
  intro M _ hw
  filter_upwards [hq M hw] with x hx
  exact hx.floor hη (hη'.trans (by norm_num)) hη''
    (paid ρ (rays P) Q (D:=q.factorial) (N:=x.modulus) hc hm.le hh hn)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyProgram -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I]
open Lilac
open Pecan (gate)
variable (ρ : Law)

variable {A B : I → ℝ} {P : Program} {Q : I → Program}

def program (P : Program) (Q : I → Program) (A B : I → ℝ) (r t : ℝ) (h : Gates I) :
    Program := fun d v =>
  (1-selected ρ d v)*(if r ≤ P d v ∧ opens h.high A (fun j => Q j d v)
    then (1:ℝ) else 0) +
  selected ρ d v*(if t ≤ P d v ∨ opens h.low B (fun j => Q j d v)
    then (1:ℝ) else 0)

theorem program_paid (hP : SlotTest P r t)
    (hQ : ∀ i, SlotTest (Q i) (max (A i) (B i)) (min (A i) (B i))) (h' : Gates I) :
    Pays (program ρ P Q A B r t h') 2.2043 := by
  obtain ⟨L,hL,eL⟩ := hP.pass
  choose M hM eM using fun i => (hQ i).pass
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  have eq (q X : ℕ) [NeZero X] :
      weightAt (program ρ P Q A B r t h') q.factorial X =
        award ρ L M A B r t h' q.factorial := by
    funext y
    simp_rw [weightAt,program,selected_wave,eL,eM,award]
  simp_rw [eq]
  exact deliver ρ h hv hk hL hM h' hν

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyRules -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

abbrev Signal := (d : ℕ) → (Fin d → ℝ) → Prop
abbrev Clash := {d n : ℕ} → (Fin d → ℝ) → (Fin n → ℝ) → Prop

def valid (u : Fin d → ℝ) := d ≠ 0 ∧ ∀ i, u i ∈ Set.Icc (0:ℝ) 1

def light (F G : Signal) : Program := fun d v =>
  (1-selected ρ d v)*(if F d v then (1:ℝ) else 0) +
  selected ρ d v*(if G d v then (1:ℝ) else 0)

structure Box (I : Type) where
  Q : I → Program
  A : I → ℝ
  B : I → ℝ
  slot : ∀ i, SlotTest (Q i) (max (A i) (B i)) (min (A i) (B i))

def Box.meets (D : Box I) : Clash := fun {d n} u v =>
  ∃ i, D.A i ≤ D.Q i d u ∧ D.B i ≤ D.Q i n v

def stamp (Q : I → Program) (A : I → ℝ) (u : Fin d → ℝ) : Finset I :=
  univ.filter fun i => A i ≤ Q i d u

def collect (Q : I → Program) (A : I → ℝ) (F : Signal) :=
  univ.filter fun S : Finset I => ∃ d, ∃ u : Fin d → ℝ, valid u ∧ F d u ∧ S = stamp Q A u

variable {F G : Signal}

lemma present (Q : I → Program) (A : I → ℝ)
    {v : Fin d → ℝ} (hv : valid v) (hg : G d v) :
    opens (collect Q A G) A (fun j => Q j d v) :=
  ⟨stamp Q A v,mem_filter.mpr ⟨mem_univ _,d,v,hv,hg,rfl⟩,fun _ hj => (mem_filter.mp hj).2⟩

def Crosses (F G : Signal) (S : Clash) : Prop :=
  ∀ {d n} (u : Fin d → ℝ) (v : Fin n → ℝ), valid u → valid v → F d u → G n v → S u v

def gatesOf (D : Box I) (h : Crosses F G D.meets) : Gates I where
  high := collect D.Q D.A F
  low := collect D.Q D.B G
  meet := by
    intro S hS T hT
    obtain ⟨d,u,hu,hf,rfl⟩ := (mem_filter.mp hS).2
    obtain ⟨n,v,hv,hg,rfl⟩ := (mem_filter.mp hT).2
    obtain ⟨j,hju,hjv⟩ := h u v hu hv hf hg
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hju⟩,mem_filter.mpr ⟨mem_univ _,hjv⟩⟩

def Strong (F : Signal) (P : Program) (r : ℝ) : Prop :=
  ∀ {d} (v : Fin d → ℝ), valid v → F d v → r ≤ P d v

theorem light_cost (D : Box I) (hP : SlotTest P r t) (hf : Strong F P r)
    (h : Crosses F G D.meets) : Pays (light ρ F G) 2.2043 := by
  apply pays_mean (P:=fun _ : Unit => program ρ P D.Q D.A D.B r t (gatesOf D h))
    (fun _ => program_paid ρ hP D.slot _)
  intro d X _ _ y
  rw [expect_const univ_nonempty]
  have hs := selected_mem (d:=d) ρ y
  have hv : valid (envelope d y) := ⟨NeZero.ne _,envelope_mem _ y⟩
  unfold weightAt light program
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (Nectar.monotone ?_) (sub_nonneg.mpr hs.2)
    exact fun hx => ⟨hf _ hv hx,present D.Q D.A hv hx⟩
  refine mul_le_mul_of_nonneg_left (Nectar.monotone ?_) hs.1
  exact fun hx => Or.inr (present D.Q D.B hv hx)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyLocal -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

variable {F G : Signal}

theorem vary {T : Type} [Finite T] {L : T → Program} {H : Program}
    (hL : ∀ i, Pays (L i) c) (f : ℕ → T)
    (hb : ∀ d X [NeZero d] [NeZero X] (y : ZMod X),
      weightAt H d X y ≤ weightAt (L (f d)) d X y) :
    Pays H c := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ε he
  filter_upwards [eventually_all.mpr (fun i => hL i h hv hk hk' ε he)] with j hj
  filter_upwards [eventually_all.mpr hj] with q hq
  intro w _ hw
  filter_upwards [hq (f q.factorial) w hw] with x hx
  obtain ⟨e,he',hh⟩ := hx
  refine ⟨e,he',fun l => le_trans ?_ (hh l)⟩
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hb _ _ y) (Pecan.spec_nn ..)

instance finiteGates : Finite (Gates I) :=
  Finite.of_injective (fun h => (h.high,h.low)) (by
    rintro ⟨a,b,h⟩ ⟨c,d,g⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl)

def same (F G : Signal) (C : Clash) : Prop :=
  ∀ {d} (u v : Fin d → ℝ), valid u → valid v → F d u → G d v → C u v

def fix (F : Signal) (n : ℕ) : Signal := fun d v => n = d ∧ F d v

lemma restrict {C : Clash} (hc : same F G C) (n : ℕ) :
    Crosses (fix F n) (fix G n) C := by
  rintro d m u v hu hv ⟨rfl,ha⟩ ⟨rfl,hb⟩
  exact hc u v hu hv ha hb

theorem same_cost (D : Box I) (hP : SlotTest P r t) (hf : Strong F P r)
    (h : same F G D.meets) : Pays (light ρ F G) 2.2043 := by
  let R (i : Gates I) := program ρ P D.Q D.A D.B r t i
  apply vary (L:=R) (fun i => program_paid ρ hP D.slot i)
    (fun d => gatesOf D (restrict h d))
  intro d X _ _ y
  have hs := selected_mem (d:=d) ρ y
  have hv : valid (envelope d y) := ⟨NeZero.ne _,envelope_mem _ y⟩
  unfold weightAt light R program
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (Nectar.monotone ?_) (sub_nonneg.mpr hs.2)
    exact fun hx => ⟨hf _ hv hx,present (G:=fix F d) D.Q D.A hv ⟨rfl,hx⟩⟩
  refine mul_le_mul_of_nonneg_left (Nectar.monotone ?_) hs.1
  exact fun hx => Or.inr (present (G:=fix G d) D.Q D.B hv ⟨rfl,hx⟩)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyMerge -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

def either (C C' : Clash) : Clash := fun u v => C u v ∨ C' u v

def apart : Clash := fun _ _ => False

def Box.merge (D : Box I) (E : Box J) : Box (I ⊕ J) where
  Q := Sum.elim D.Q E.Q
  A := Sum.elim D.A E.A
  B := Sum.elim D.B E.B
  slot := by rintro (i|j);exact D.slot i;exact E.slot j

omit [Fintype I] [Fintype J] in
lemma Box.intro_merge (D : Box I) (E : Box J) (u : Fin d → ℝ) (v : Fin n → ℝ)
    (h : either D.meets E.meets u v) : (D.merge E).meets u v := by
  rcases h with ⟨i,h₁,h₂⟩|⟨j,h₁,h₂⟩
  · exact ⟨Sum.inl i,h₁,h₂⟩
  exact ⟨Sum.inr j,h₁,h₂⟩

def Engine (P : Program) (r : ℝ) (C : Clash) : Prop :=
  ∀ {J : Type} [Fintype J] (E : Box J) {F G : Signal},
    Strong F P r → same F G (either C E.meets) → Pays (light ρ F G) 2.2043

variable {C C' : Clash} {ρ : Law}

theorem start (hP : SlotTest P r t) : Engine ρ P r apart := by
  intro J _ E F G hf hc
  apply same_cost ρ E hP hf
  intro d u v hu hv h₁ h₂
  exact (hc u v hu hv h₁ h₂).resolve_left id

theorem Engine.withBox (he : Engine ρ P r C) (D : Box I) :
    Engine ρ P r (either C D.meets) := by
  intro J _ E F G hf hc
  apply he (D.merge E) hf
  intro d u v hu hv h₁ h₂
  rcases hc u v hu hv h₁ h₂ with (hx|hy)|hz
  · exact Or.inl hx
  · exact Or.inr (D.intro_merge E u v (Or.inl hy))
  exact Or.inr (D.intro_merge E u v (Or.inr hz))

def emptyBox : Box Empty :=
  ⟨Empty.elim,Empty.elim,Empty.elim,fun i => i.elim⟩

theorem Engine.paid (he : Engine ρ P r C) {F G : Signal} (hf : Strong F P r)
    (hc : same F G C) : Pays (light ρ F G) 2.2043 := by
  apply he emptyBox hf
  intro d u v hu hv h₁ h₂
  exact Or.inl (hc u v hu hv h₁ h₂)

theorem Engine.relax (he : Engine ρ P r C)
    (h : ∀ {d n} (u : Fin d → ℝ) (v : Fin n → ℝ), valid u → valid v → C' u v → C u v) :
    Engine ρ P r C' := by
  intro J _ E F G hf hc
  apply he E hf
  intro d u v hu hv h₁ h₂
  exact (hc u v hu hv h₁ h₂).imp_left (h u v hu hv)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyChart -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

def raised (D : Box I) : Program := fun d v =>
  𝔼 i, gate (D.A i) (D.Q i d v)

def lowered (D : Box I) : Program := fun d v =>
  𝔼 i, gate (D.B i) (D.Q i d v)

lemma Box.hit (D : Box I) [Nonempty I] (u : Fin d → ℝ) (v : Fin n → ℝ)
    (h : 1 < raised D d u + lowered D n v) : D.meets u v := by
  by_contra hh
  apply not_le.mpr h
  unfold raised lowered
  rw [←expect_add_distrib]
  apply expect_le univ_nonempty
  intro i _
  have hi : ¬ (D.A i ≤ D.Q i d u ∧ D.B i ≤ D.Q i n v) := fun h => hh ⟨i,h⟩
  unfold gate
  split_ifs <;> norm_num
  exact hi (by constructor <;> assumption)

def separation (U V : Program) (δ : ℝ) : Clash := fun {d n} u v =>
  1+4*δ < U d u + V n v

def insists (F : Signal) (U H : Program) (δ : ℝ) : Signal :=
  fun d u => F d u ∧ U d u - 2*δ ≤ H d u

def panel (F G : Signal) (U V : Program) (δ : ℝ) (D : Box I) :=
  light ρ (insists F U (raised D) δ) (insists G V (lowered D) δ)

variable {C : Clash} {ρ : Law} {F G : Signal} {U V : Program}

theorem Engine.panel_paid [Nonempty I] (he : Engine ρ P r C) (D : Box I) (E : Box J)
    (hf : Strong F P r) (hc : same F G (either (either C (separation U V δ)) E.meets)) :
    Pays (panel ρ F G U V δ D) 2.2043 := by
  apply he (D.merge E)
  · intro d v hv hh
    exact hf _ hv hh.1
  intro d u v hu hv h₁ h₂
  rcases hc u v hu hv h₁.1 h₂.1 with (hx|hy)|hz
  · exact Or.inl hx
  · refine Or.inr (D.intro_merge E u v (Or.inl (D.hit u v ?_)))
    unfold separation at hy
    linarith only [h₁.2,h₂.2,hy]
  exact Or.inr (D.intro_merge E u v (Or.inr hz))

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyVariety -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Nectar (Conflict heads tails headAt tailAt)
variable {C : Clash} {F G : Signal} {U V : Program}

def code (T : Conflict) (z : Fin m → Law × Fin n) : Box (Fin m) :=
  ⟨fun i => shaped (z i).1,fun i => headAt T (z i).2,
    fun i => tailAt T (z i).2,fun i => Nectar.choice T (z i).2 (z i).1⟩

def board (T : Conflict) (F G : Signal) (U V : Program) (δ : ℝ) (z : Fin m → Law × Fin n) :=
  panel ρ F G U V δ (code T z)

variable {ρ : Law} (T : Conflict)

lemma chain_eq (a : ℕ → Fin m → Law × Fin n) (d : ℕ) :
    board ρ T F G U V δ (a d) d =
    board ρ T F G U V δ (fun j => (chain fun l => (a l j).1,(a d j).2)) d := by
  rfl

theorem Engine.variable_board (he : Engine ρ P r C)
    (m n : ℕ) [NeZero m] (E : Box J)
    (hf : Strong F P r) (hc : same F G (either (either C (separation U V δ)) E.meets)) :
    Flexible (board (m:=m) (n:=n) ρ T F G U V δ) 2.2043 := by
  intro a ι ℱ _ L₁ 𝒱 k o h hv hk hk' ε hε
  let b (d : ℕ) : Fin m → Fin n := fun i => (a d i).2
  let σ (i : Fin m) := chain (fun d => (a d i).1)
  let test (z : Fin m → Fin n) := board ρ T F G U V δ (fun i => (σ i,z i))
  have ht (z : Fin m → Fin n) : Pays (test z) 2.2043 :=
    he.panel_paid (code T (fun i => (σ i,z i))) E hf hc
  filter_upwards [eventually_all.mpr (fun z => ht z h hv hk hk' ε hε)] with j hj
  filter_upwards [eventually_all.mpr hj] with q hq
  intro w _ hw
  have gh : weightAt (fun d => board ρ T F G U V δ (a d) d) q.factorial =
      weightAt (test (b q.factorial)) q.factorial := by
    funext X _ y
    rw [weightAt,chain_eq]
    rfl
  simp_rw [gh]
  exact hq (b q.factorial) w hw

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyRoll -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Nectar (Conflict heads tails headAt tailAt)
variable {C : Clash} {F G : Signal} {U V : Program}

structure Draw where
  size : ℕ → ℕ
  nn : ∀ d, NeZero d → NeZero (size d)
  get : ∀ d, Fin (size d) → Fin d

def natural : Draw := ⟨id,fun _ h => h,fun _ i => i⟩

def Draw.mix (M : Draw) (f : ℝ → ℝ) : Program :=
  fun d v => 𝔼 i, f (v (M.get d i))

def Draw.encode (M : Draw) (z : Fin m → Fin (M.size d) × Fin n) (j : Fin m) :=
  (atNat (M.get d (z j).1).val,(z j).2)

variable (T : Conflict) (M : Draw)

def roll (m n : ℕ) (F G : Signal) (δ : ℝ) : Program := fun d v =>
  𝔼 z : Fin m → Fin (M.size d) × Fin n,
    board ρ T F G (M.mix T.f) (M.mix T.g) δ (M.encode (d:=d) z) d v

theorem roll_sample (m n : ℕ) [NeZero n] :
    Sampled (board (m:=m) (n:=n) ρ T F G (M.mix T.f) (M.mix T.g) δ)
      (roll ρ T M m n F G δ) := by
  intro d hd
  have := M.nn _ hd
  let Z := Fin m → Fin (M.size d) × Fin n
  have ht : 0 < (Fintype.card Z:ℝ) := by positivity
  refine ⟨Z,inferInstance,fun _ => (Fintype.card Z:ℝ)⁻¹,
    M.encode (d:=d),fun _ => by positivity,?_,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ ht.ne']
  intro v
  rw [roll,expect_eq_sum_div_card,card_univ,←mul_sum,div_eq_inv_mul]

lemma above_eq (z : Fin m → Fin (M.size d) × Fin n) (v : Fin d → ℝ) :
    raised (code T (M.encode (d:=d) z)) d v = 𝔼 j, Nectar.heads T (v ∘ M.get d) (z j) := by
  simp only [raised,Nectar.heads,code,Draw.encode,shaped,atNat_select,Function.comp_apply]

lemma below_eq (z : Fin m → Fin (M.size d) × Fin n) (v : Fin d → ℝ) :
    lowered (code T (M.encode (d:=d) z)) d v = 𝔼 j, Nectar.tails T (v ∘ M.get d) (z j) := by
  simp only [lowered,Nectar.tails,code,Draw.encode,shaped,atNat_select,Function.comp_apply]

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyOdds -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Nectar (Conflict)
variable {F G : Signal} {U V : Program}

lemma kept [Nonempty I] (v : Fin d → ℝ) (H : I → Program)
    (hh : 1-ε ≤ 𝔼 z, gate (U d v - 2*δ) (H z d v)) :
    (1-ε)*(if F d v then (1:ℝ) else 0) ≤
      𝔼 z, (if insists F U (H z) δ d v then (1:ℝ) else 0) := by
  by_cases hx : F d v
  · rw [ite_eq_left hx,mul_one]
    refine hh.trans (expect_le_expect fun z _ => ?_)
    exact Nectar.monotone fun ht => ⟨hx,ht⟩
  rw [ite_eq_right hx,mul_zero]
  exact expect_nonneg fun _ _ => by split <;> norm_num

variable (T : Conflict) (M : Draw) [NeZero d] [NeZero n] [NeZero m]

lemma roll_below {v : Fin d → ℝ} (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hp : selected ρ d v ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (hn : 1/(n:ℝ) ≤ δ) (hm : 1/(m:ℝ) ≤ ε*δ^2) :
    (1-ε)*light ρ F G d v ≤ roll ρ T M m n F G δ d v := by
  have := M.nn d inferInstance
  let D (z : Fin m → Fin (M.size d) × Fin n) := code T (M.encode (d:=d) z)
  have hh : 1-ε ≤ 𝔼 z, gate (M.mix T.f d v - 2*δ) (raised (D z) d v) := by
    unfold D
    simp_rw [above_eq]
    exact Nectar.head_gate T (v ∘ M.get d) (fun i => hv _) hδ
      (by rw [sub_add_cancel];exact le_rfl) hn hm
  have hg : 1-ε ≤ 𝔼 z, gate (M.mix T.g d v - 2*δ) (lowered (D z) d v) := by
    unfold D
    simp_rw [below_eq]
    exact Nectar.tail_gate T (v ∘ M.get d) (fun i => hv _) hδ
      (by rw [sub_add_cancel];exact le_rfl) hn hm
  unfold roll board panel light
  rw [mul_add,mul_left_comm (1-ε),mul_left_comm (1-ε),
    expect_add_distrib,←mul_expect,←mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left (kept v (fun z => raised (D z)) hh)
    (sub_nonneg.mpr hp.2)) (mul_le_mul_of_nonneg_left (kept v (fun z => lowered (D z)) hg) hp.1)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyConflict -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Nectar (Conflict)
variable {C : Clash} {ρ : Law}

theorem Engine.add (he : Engine ρ P r C) (M : Draw) (T : Conflict) (hδ : 0 < δ) :
    Engine ρ P r (either C (separation (M.mix T.f) (M.mix T.g) δ)) := by
  intro J _ E F G hf hc ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  let η := min (ν/47) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/4 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  obtain ⟨n,hn₀,hn⟩ := size_choice hδ
  obtain ⟨m,hm₀,hm⟩ := size_choice (show 0 < η*δ^2 by positivity)
  have hPay : Pays (roll ρ T M m n F G δ) 2.2043 :=
    (he.variable_board T m n E hf hc).sample (roll_sample ρ T M m n)
  filter_upwards [hPay h hv hk hk' (21*η) (by positivity)] with j hj
  filter_upwards [hj] with q hq
  intro w _ hw
  filter_upwards [hq w hw] with x hx
  exact hx.floor hη (hη'.trans (by norm_num)) hη''
    (fun y => roll_below ρ T M (envelope_mem _ y) (selected_mem ρ y) hδ hn hm)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyApprox -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Pecan (Enough spec_nn)

lemma add_floor [NeZero X] [NeZero w] {f W H G : ZMod X → ℝ}
    (hh : Enough w W f H c η)
    (hv : Enough w W f (fun _ => 1) 4.09754 1)
    (hη : 0 < η) (he : 7*η ≤ ε) (h : ∀ y, G y ≤ H y + η) :
    Enough w W f G c ε := by
  obtain ⟨a,⟨an,ha⟩,hl⟩ := hh
  obtain ⟨b,⟨bn,hb⟩,hm⟩ := hv
  refine ⟨fun l => a l + η*b l + 5*η,⟨fun l => by have := an l;have := bn l;positivity,?_⟩,?_⟩
  · rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,
      ZMod.card_units_eq_totient,nsmul_eq_mul]
    linarith only [ha,mul_le_mul_of_nonneg_left hb hη.le,
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg w.totient (α:=ℝ))]
  intro l
  refine le_trans ?_ ((add_le_add (hl l)
    (mul_le_mul_of_nonneg_left (hm l) hη.le)).trans (by linarith only [hη]))
  unfold Pecan.trace
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [one_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (h y) (spec_nn ..)

theorem approximate {G : Program} (hp : ∀ η : ℝ, 0 < η →
    ∃ H : Program, Pays H c ∧ ∀ d X [NeZero d] [NeZero X] (y : ZMod X),
      weightAt G d X y ≤ weightAt H d X y + η) : Pays G c := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ε hε
  obtain ⟨H,hH,hl⟩ := hp (ε/7) (by positivity)
  filter_upwards [hH h hv hk hk' (ε/7) (by positivity),
    volume_cost h hv hk hk' 1 zero_lt_one] with j hj hj'
  filter_upwards [hj,hj'] with q hq hq'
  intro w _ hw
  filter_upwards [hq w hw,hq' w hw] with x hx hx'
  exact add_floor hx hx' (by positivity) (by linarith only) (hl q.factorial _)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyScore -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

def weighted (H L : Program) : Program := fun d v =>
  (1-selected ρ d v)*H d v + selected ρ d v*L d v

def detects (P : Program) (r : ℝ) : Signal := fun d v => r ≤ P d v

def slice (H L : Program) (i : Fin n) :=
  light ρ (detects H (line i)) (detects L (line i.rev))

lemma slice_at (H L : Program) (i : Fin n) (v : Fin d → ℝ) :
    slice ρ H L i d v = (1-selected ρ d v)*gate (line i) (H d v) +
      selected ρ d v*gate (line i.rev) (L d v) := by
  unfold slice light
  congr 2

def mix (H L : Program) (n : ℕ) : Program := fun d v =>
  𝔼 i : Fin n, slice ρ H L i d v

variable {H L : Program}

lemma weighted_le [NeZero n] {v : Fin d → ℝ}
    (hz : selected ρ d v ∈ Set.Icc (0:ℝ) 1)
    (hh : H d v ≤ 1) (hl : L d v ≤ 1) (hn : 1/(n:ℝ) ≤ η) :
    weighted ρ H L d v ≤ mix ρ H L n d v + η := by
  simp only [mix,slice_at,expect_add_distrib,←mul_expect,weighted]
  linarith only [hn,mul_le_mul_of_nonneg_left (sample_one n hh) (sub_nonneg.mpr hz.2),
    mul_le_mul_of_nonneg_left (sample_rev n hl) hz.1]

def Bounded (H : Program) := ∀ {d} (u : Fin d → ℝ), valid u → H d u ≤ 1

def Starts (H P : Program) (r : ℝ) :=
  ∀ {d} (u : Fin d → ℝ), valid u → 0 < H d u → r ≤ P d u

def Covers (C : Clash) (H L : Program) :=
  ∀ {d} (u v : Fin d → ℝ), valid u → valid v → 1 < H d u + L d v → C u v

variable {C : Clash} {ρ : Law}

theorem Engine.weighted_paid (he : Engine ρ P r C)
    (hh : Bounded H) (hl : Bounded L) (hs : Starts H P r) (hc : Covers C H L) :
    Pays (weighted ρ H L) 2.2043 := by
  apply approximate
  intro η hη
  obtain ⟨n,hn₀,hn⟩ := size_choice hη
  refine ⟨mix ρ H L n,?_,?_⟩
  · refine pays_mean (P:=fun i : Fin n => slice ρ H L i) (fun i => ?_) (fun _ _ _ _ _ => le_rfl)
    refine he.paid ?_ ?_
    · intro d u hu ha
      exact hs _ hu ((line_mem i).1.trans_le ha)
    intro d u v hu hv h₁ h₂
    exact hc u v hu hv ((line_sum i).trans_le (add_le_add h₁ h₂))
  intro d X _ _ y
  have hv : valid (envelope d y) := ⟨NeZero.ne _,envelope_mem _ y⟩
  exact weighted_le ρ (selected_mem ρ y) (hh _ hv) (hl _ hv) hn

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopySplit -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

variable {x y z u a b p : ℝ}

lemma portion_le (ha : 0 ≤ a) (h : 0 < climb (x/a)) :
    0 < a ∧ 0 < x ∧ a*climb (x/a) ≤ x := by
  have hh : 0 < min 1 (x/a) := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have hx := hh.trans_le (min_le_right ..)
  have hap : 0 < a := ha.lt_of_ne (by rintro rfl; simp at hx)
  rw [climb,max_eq_right hh.le]
  exact ⟨hap,by linarith only [(lt_div_iff₀ hap).mp hx],
    by rw [mul_comm];exact (le_div_iff₀ hap).mp (min_le_right ..)⟩

lemma portion_ge (ha : 0 ≤ a) (hx : x ≤ a) : x ≤ a * climb (x/a) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa using hx
  rw [climb,min_eq_right ((div_le_one h).mpr hx),mul_comm]
  exact (div_le_iff₀ h).mp (le_max_right ..)

def primary (p z x : ℝ) := climb ((x-p*z)/(p*(1-z)))

def secondary (p z x : ℝ) := climb (x/(p*z))

theorem share (hp : 0 < p) (hz : z ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ p) :
    x ≤ p*((1-z)*primary p z x + z*secondary p z x) := by
  rw [primary,secondary,mul_add,←mul_assoc,←mul_assoc]
  have ha := mul_nonneg hp.le (sub_nonneg.mpr hz.2)
  have hb := mul_nonneg hp.le hz.1
  rcases le_total x (p*z) with h|h
  · exact (portion_ge hb h).trans (le_add_of_nonneg_left
      (mul_nonneg ha (climb_mem _).1))
  have h₁ := portion_ge ha (show x-p*z ≤ p*(1-z) by linarith only [hx])
  rcases hb.eq_or_lt with hg|hg
  · rw [←hg,zero_mul,add_zero,sub_zero]
    rw [←hg,sub_zero] at h₁
    exact h₁
  have h₂ : climb (x/(p*z)) = 1 := by
    rw [climb,min_eq_left ((one_le_div hg).mpr h),max_eq_right zero_le_one]
  rw [h₂,mul_one]
  linarith only [h₁]

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyPair -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

variable {x y z u p : ℝ}

lemma valid.select {v : Fin d → ℝ} (hv : valid v) :
    selected ρ d v ∈ Set.Icc (0:ℝ) 1 := by
  have : NeZero d := ⟨hv.1⟩
  refine ⟨sum_nonneg fun i _ => mul_nonneg (ρ.nn d i) (sq_nonneg _),?_⟩
  refine (sum_le_sum fun i _ => mul_le_of_le_one_right (ρ.nn d i) ?_).trans_eq (ρ.total d)
  exact pow_le_one₀ (hv.2 i).1 (hv.2 i).2

lemma paid_more (hp : 0 < p) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 < primary p z x) : p*z < x :=
  sub_pos.mp (portion_le (mul_nonneg hp.le (sub_nonneg.mpr hz.2)) hx).2.1

theorem collide (hp : 0 < p) (hz : z ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hc : 1 < primary p z x + secondary p u y) :
    p*z < x ∧ 0 < y ∧ 0 < u ∧ p*u < x*u+(1-z)*y := by
  have hh : primary p z x ≤ 1 := (climb_mem _).2
  have hl : secondary p u y ≤ 1 := (climb_mem _).2
  have hx : 0 < primary p z x := by linarith only [hc,hl]
  have hy : 0 < secondary p u y := by linarith only [hc,hh]
  obtain ⟨ha,_,ha'⟩ := portion_le (mul_nonneg hp.le (sub_nonneg.mpr hz.2)) hx
  obtain ⟨hb,hy',hb'⟩ := portion_le (mul_nonneg hp.le hu.1) hy
  have hu' := pos_of_mul_pos_right hb hp.le
  refine ⟨paid_more hp hz hx,hy',hu',?_⟩
  change p*(1-z)*primary p z x ≤ _ at ha'
  change p*u*secondary p u y ≤ _ at hb'
  linarith only [mul_lt_mul_of_pos_left hc (mul_pos ha hu'),
    mul_le_mul_of_nonneg_right ha' hu.1,mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hz.2)]

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyInvoice -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

def top (p : ℝ) (D : Program) : Program :=
  fun d v => primary p (selected ρ d v) (D d v)
def base (p : ℝ) (D : Program) : Program :=
  fun d v => secondary p (selected ρ d v) (D d v)
def cost (p : ℝ) (D : Program) : Program := weighted ρ (top ρ p D) (base ρ p D)

variable {p : ℝ} {D : Program} {C : Clash} {ρ : Law}

structure Deal (ρ : Law) (p : ℝ) (D P : Program) (r : ℝ) (C : Clash) : Prop where
  hp : 0 < p
  above : ∀ {d} (u : Fin d → ℝ), valid u → p*selected ρ d u < D d u → r ≤ P d u
  pairs : ∀ {d} (u v : Fin d → ℝ), valid u → valid v →
    p*selected ρ d u < D d u → 0 < D d v → 0 < selected ρ d v →
    p*selected ρ d v < D d u * selected ρ d v + (1-selected ρ d u) * D d v → C u v

theorem Engine.cost (he : Engine ρ P r C) (ht : Deal ρ p D P r C) :
    Pays (Canopy.cost ρ p D) 2.2043 := by
  apply he.weighted_paid
  · exact fun _ _ => (climb_mem _).2
  · exact fun _ _ => (climb_mem _).2
  · intro d u hu h
    exact ht.above _ hu (paid_more ht.hp (hu.select ρ) h)
  intro d u v hu hv h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := collide ht.hp (hu.select ρ) (hv.select ρ) h
  exact ht.pairs _ _ hu hv h₁ h₂ h₃ h₄

def Engine.label (he : Engine ρ P r C) (ht : Deal ρ p D P r C) : Label :=
  ⟨Canopy.cost ρ p D,2.2043,by norm_num,he.cost ht,by
    intro d X _ _ y
    have hz := selected_mem (d:=d) ρ y
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (climb_mem _).1)
      (mul_nonneg hz.1 (climb_mem _).1)⟩

theorem Engine.covers (he : Engine ρ P r C) (ht : Deal ρ p D P r C)
    (u : Fin d → ℝ) (hu : valid u) (hx : D d u ≤ p) :
    D d u ≤ p*(he.label ht).test d u :=
  share ht.hp (hu.select ρ) hx

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyScale -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

def level (i : Fin (n+1)) : ℝ := (i.val:ℝ)/n

lemma level_le [NeZero n] (i : Fin (n+1)) : level i ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n:ℝ))).mpr
  exact_mod_cast Nat.le_of_lt_succ i.isLt

lemma rounded [NeZero n] {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin (n+1), level i ≤ x ∧ x < level i + 1/(n:ℝ) := by
  have hl : 0 ≤ x*n := mul_nonneg hx.1 (Nat.cast_nonneg _)
  have hg := Nat.floor_le hl
  have hu : ⌊x*n⌋₊ ≤ n := by
    exact_mod_cast hg.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2)
  refine ⟨⟨_,Nat.lt_succ_of_le hu⟩,(div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n:ℝ))).mpr hg,?_⟩
  rw [level,←add_div]
  exact (lt_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n:ℝ))).mpr (Nat.lt_floor_add_one _)

abbrev Pairs (n : ℕ) (c : ℝ) :=
  {s : Fin (n+1) × Fin (n+1) //
    0.468 < level s.1 ∧ 0.468 < level s.2 ∧ c < level s.1 + level s.2}

instance pairsFinite (n : ℕ) (c : ℝ) : Fintype (Pairs n c) := by
  unfold Pairs
  infer_instance

variable {Q : Program}

def scale (n : ℕ) [NeZero n] (hq : Qualified Q c) : Box (Pairs n c) where
  Q := fun _ => Q
  A := fun j => level j.val.1
  B := fun j => level j.val.2
  slot := by
    intro j
    exact hq.slotTest (lt_min j.property.1 j.property.2.1) (min_le_max ..)
      (max_le (level_le _) (level_le _)) (by rw [max_add_min];exact j.property.2.2)

def separates (Q : Program) (c δ : ℝ) : Clash := fun {d n} u v =>
  0.468 + δ ≤ Q d u ∧ Q d u ≤ 1 ∧ 0.468 + δ ≤ Q n v ∧ Q n v ≤ 1 ∧
  c + 2*δ ≤ Q d u + Q n v

variable {C : Clash} {ρ : Law}

theorem Engine.test (he : Engine ρ P r C) (hq : Qualified Q c) (hd : 0 < δ) :
    Engine ρ P r (either C (separates Q c δ)) := by
  obtain ⟨m,hm₀,hm⟩ := size_choice hd
  apply Engine.relax (he.withBox (scale m hq))
  intro d n u v _ _ h
  rcases h with h|⟨a,b,f,g,k⟩
  · exact Or.inl h
  obtain ⟨i,hi,hi'⟩ := rounded (n:=m) (show Q d u ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,b⟩)
  obtain ⟨j,hj,hj'⟩ := rounded (n:=m) (show Q n v ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,g⟩)
  have h₁ : 0.468 < level i := by linarith only [hi',hm,a]
  have h₂ : 0.468 < level j := by linarith only [hj',hm,f]
  have h₃ : c < level i + level j := by linarith only [hi',hj',hm,k]
  exact Or.inr ⟨⟨(i,j),h₁,h₂,h₃⟩,hi,hj⟩

end
end Linnik2.Finch.Gannet.Canopy

end

/- SandalTest -/
section
namespace Linnik2.Blue
open Finch.Melia.Pyrus
open scoped Classical
noncomputable section

def orbital : Program := fun d v =>
  plain d v + 0.4*squared d v + 0.15*Finch.Dahlia.Pattern.move v

def radialTurn : Program := fun d v => (0.4 + orbital d v)/1.8

theorem qualified_turn {c : ℝ} (hc : 1 ≤ c) (h : motion.Permit c) :
    Qualified radialTurn c := by
  refine ⟨hc,motion,h,?_⟩
  intro d _ v
  have ht : (5/9:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  have he : profile motion d v = profile (Finch.Dahlia.Pattern.spread ht) d v +
      1/12*Finch.Dahlia.Pattern.move v := by
    simp only [profile,Finch.Dahlia.Pattern.spread,motion,zero_mul,add_zero]
  rw [he,profile_spread,radialTurn,orbital]
  ring

theorem orbital_high {d : ℕ} {v : Fin d → ℝ} (hd : d ≠ 0) (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hm : plain d v ≤ 0.71652) (hs : squared d v ≤ 0.52206) :
    orbital d v ≤ 1.069 := by
  have : NeZero d := ⟨hd⟩
  have h := Finch.Dahlia.Pattern.move_cap hv
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at h
  unfold orbital
  unfold squared at *
  linarith only [hm,hs,h]

end
end Linnik2.Blue

end

/- CanopyMenu -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

def uniform : Law where
  p d _ := (d:ℝ)⁻¹
  nn d _ := by positivity
  total d hd := by
    have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']

lemma selected_uniform (v : Fin d → ℝ) : selected uniform d v = squared d v := by
  rw [squared,expect_eq_sum_div_card,card_univ,Fintype.card_fin,div_eq_inv_mul,mul_sum]
  rfl

def slim (u : Fin d → ℝ) := plain d u ≤ 0.71652 ∧ squared d u ≤ 0.52206

def pairwise (σ : Law) : Clash := fun {d n} u v =>
  plain d u + plain n v ≤ 1.350733 ∧
  orbital d u + orbital n v ≤ 1.670305 ∧
  (plain d u + 2*squared d u) + (plain n v + 2*squared n v) ≤ 3.198811 ∧
  squared d u + squared n v ≤ 1.000001 ∧ selected σ d u + selected σ n v ≤ 1.000001

def violation (σ : Law) : Clash := fun u v => slim u ∧ slim v ∧ ¬pairwise σ u v

def edges (σ : Law) : Clash :=
  either (either (either (either
    (separates plain 1.350732 0.0000001)
    (separates radialTurn 1.372391 0.0000001))
    (separates strong 1.439762 0.0000001))
    (separates (shaped uniform) 1.5000001 0.0000001))
    (separates (shaped σ) 1.5000001 0.0000001)

lemma square_hit (σ : Law) {u : Fin d → ℝ} {v : Fin n → ℝ}
    (hu : valid u) (hv : valid v)
    (ha : 1.000001 < selected σ d u + selected σ n v) :
    separates (shaped σ) 1.5000001 0.0000001 u v := by
  obtain ⟨pu,qu⟩ := hu.select σ
  obtain ⟨pv,qv⟩ := hv.select σ
  unfold separates shaped
  exact ⟨by linarith only [pu],by linarith only [qu],by linarith only [pv],
    by linarith only [qv],by linarith only [ha]⟩

lemma violate (σ : Law) {u : Fin d → ℝ} {v : Fin n → ℝ}
    (hu : valid u) (hv : valid v) (h : violation σ u v) : edges σ u v := by
  obtain ⟨⟨a,b⟩,⟨e,f⟩,hh⟩ := h
  unfold pairwise at hh
  push Not at hh
  rcases lt_or_ge 1.350733 (plain d u + plain n v) with h₁|h₁
  · refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
    unfold separates
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  specialize hh h₁
  by_cases h₂ : orbital d u + orbital n v ≤ 1.670305
  swap
  · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    have hu' := orbital_high hu.1 hu.2 a b
    have hv' := orbital_high hv.1 hv.2 e f
    unfold separates radialTurn
    simp only [div_eq_mul_inv,show (1.8:ℝ)⁻¹ = 5/9 by norm_num]
    push Not at h₂
    exact ⟨by linarith only [hv',h₂],by linarith only [hu'],
      by linarith only [hu',h₂],by linarith only [hv'],by linarith only [h₂]⟩
  specialize hh h₂
  by_cases h₃ : (plain d u + 2*squared d u) + (plain n v + 2*squared n v) ≤ 3.198811
  swap
  · refine Or.inl (Or.inl (Or.inr ?_))
    unfold separates strong
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  specialize hh h₃
  by_cases h₄ : squared d u + squared n v ≤ 1.000001
  · exact Or.inr (square_hit σ hu hv (hh h₄))
  refine Or.inl (Or.inr (square_hit uniform hu hv ?_))
  rw [selected_uniform,selected_uniform]
  exact lt_of_not_ge h₄

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyGap -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Nectar (slack bend)
variable {v : I → ℝ} (F : I → ℝ) {a : ℝ}

def rawGap (F v : I → ℝ) :=
  (𝔼 i, v i)*(𝔼 i, F i*v i^2)-(𝔼 i, v i^2)*(𝔼 i, F i*v i)

lemma residual (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (ha : (𝔼 i, F i^2) ≤ a^2) :
    rawGap F v ^ 2 ≤ a^2*((𝔼 i, v i)^2*(𝔼 i, v i^3) - (𝔼 i, v i)*(𝔼 i, v i^2)^2) := by
  let m := 𝔼 i, v i
  let V := 𝔼 i, v i^2
  let q := fun i => m * v i^2 - V * v i
  have he : rawGap F v = 𝔼 i, F i*q i := by
    have h (i) : F i*q i = m*(F i*v i^2)-V*(F i*v i) := by unfold q; ring
    simp only [h,expect_sub_distrib,←mul_expect]
    rfl
  have ht : (𝔼 i, q i^2) ≤ m^2*(𝔼 i, v i^3) - m*V^2 := by
    have hn (i) : q i^2 ≤ m^2*v i^3 - 2*m*V*v i^2 + V^2*v i := by
      unfold q
      linarith only [mul_nonneg (sub_nonneg.mpr (hv i).2) (mul_nonneg (hv i).1
        (sq_nonneg (m*v i-V)))]
    have H := expect_le_expect (s:=univ) fun i _ => hn i
    rw [expect_add_distrib,expect_sub_distrib,←mul_expect,←mul_expect,←mul_expect] at H
    change _ ≤ m^2*_ - 2*m*V*V + V^2*m at H
    linarith only [H]
  rw [he]
  exact (expect_mul_sq_le_sq_mul_sq univ F q).trans
    (mul_le_mul ha ht (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

def radius (a m V d : ℝ) := √(m^2-V^2-d^2/(a^2*m))

lemma radius_bound (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (ha : (𝔼 i, F i^2) ≤ a^2) :
    (𝔼 i, v i*√(1-v i^2)) ≤ radius a (𝔼 i, v i) (𝔼 i, v i^2) (rawGap F v) := by
  have hm := expect_nonneg (s:=univ) fun i _ => (hv i).1
  have h₀ := mul_nonneg (sq_nonneg a) hm
  rcases h₀.eq_or_lt with h|h
  · rw [radius,←h,div_zero,sub_zero]
    exact Nectar.mixed v hv
  have hb := Arcade.jensen (fun i => (hv i).1) (fun i => √(1-v i^2))
  have ht (i) : (√(1-v i^2))^2 = 1-v i^2 := Real.sq_sqrt (sub_nonneg.mpr
    (pow_le_one₀ (hv i).1 (hv i).2))
  have hx (i) : v i*(1-v i^2) = v i - v i^3 := by ring
  simp only [ht,hx,expect_sub_distrib] at hb
  unfold radius
  apply Real.le_sqrt_of_sq_le
  rw [le_sub_comm,div_le_iff₀ h]
  linarith only [residual F hv ha,mul_le_mul_of_nonneg_right hb h.le]

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyCredit -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Nectar (slack bend back bill front Conflict)
variable (F v : I → ℝ) (h a : ℝ)

def adjust (h a m V g : ℝ) :=
  (max (h*m - radius a m V g) 0)^2 / V

lemma due (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (ha : (𝔼 i, F i^2) ≤ a^2) :
    max (h*(𝔼 i, v i) - radius a (𝔼 i, v i) (𝔼 i, v i^2) (rawGap F v)) 0 ≤
      𝔼 i, v i * slack h (v i) := by
  apply max_le
  · have h₀ : (𝔼 i, v i*(h-√(1-v i^2))) ≤ 𝔼 i, v i*slack h (v i) :=
      expect_le_expect fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hv i).1
    simp only [mul_sub,expect_sub_distrib,←expect_mul] at h₀
    rw [mul_comm h]
    exact (sub_le_sub_left (radius_bound F hv ha) _).trans h₀
  exact expect_nonneg fun i _ => mul_nonneg (hv i).1 (le_max_right _ _)

theorem adjusted (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (ha : (𝔼 i, F i^2) ≤ a^2) :
    adjust h a (𝔼 i, v i) (𝔼 i, v i^2) (rawGap F v) / h^2 ≤ 𝔼 i, back h (v i) := by
  simp only [adjust,back,←expect_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hn : 0 ≤ 𝔼 i, v i^2 := expect_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with h₀|hp
  · rw [←h₀,div_zero]
    exact expect_nonneg fun _ _ => sq_nonneg _
  rw [div_le_iff₀ hp,mul_comm _ (𝔼 i, v i^2)]
  exact (pow_le_pow_left₀ (le_max_right _ _) (due F v h a hv ha) 2).trans
    (expect_mul_sq_le_sq_mul_sq univ v (fun i => slack h (v i)))

abbrev Input := (d : ℕ) → Fin d → ℝ

def surge (h : ℝ) (A : Input) (a : ℕ → ℝ) : Clash := fun {d n} u v =>
  (𝔼 i, A n i^2) ≤ (a n)^2 ∧
  bill h (plain d u) (squared d u) + 0.000001 ≤
  adjust h (a n) (plain n v) (squared n v) (rawGap (A n) v)

def flip (C : Clash) : Clash := fun u v => C v u

def opposite (T : Conflict) : Conflict where
  f := T.g
  g := T.f
  hf := T.hg
  hg := T.hf
  zf := T.zg
  zg := T.zf
  unit x hx y hy h := by rw [add_comm]; exact T.unit y hy x hx (by rwa [add_comm])

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopySurge -/
section
namespace Linnik2.Finch.Gannet.Canopy
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ η : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I J : Type} [Fintype I] [Fintype J]
open Lilac
open Pecan (gate)
variable (ρ : Law)
variable {P : Program}

open Nectar (bend back front)
variable {h : ℝ} {u : Fin d → ℝ} {v : Fin n → ℝ}
variable (A : Input) (a : ℕ → ℝ)

lemma excess (hp : 0 < h) (hu : h ≤ 1)
    (hx : valid u) (hy : valid v) (hs : surge h A a u v) :
    1+4*0.0000001 < natural.mix (bend hp hu).f d u + natural.mix (bend hp hu).g n v := by
  have : NeZero d := ⟨hx.1⟩
  have hg := adjusted (A n) v h (a n) hy.2 hs.1
  change 1+4*0.0000001 < (𝔼 i, front h (u i))+(𝔼 j, back h (v j))
  rw [Nectar.front_eq]
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl hg)
  have he := hs.2
  unfold plain squared at he
  have hs' : 0 < h^2 := pow_pos hp 2
  have ht : h^2 ≤ 1 := pow_le_one₀ hp.le hu
  apply lt_of_mul_lt_mul_right _ hs'.le
  field_simp
  linarith only [he,ht]

def dual (h : ℝ) : Clash := either (surge h A a) (flip (surge h A a))
variable {ρ : Law} {C : Clash}

theorem Engine.bend (he : Engine ρ P r C) (hp : 0 < h) (hu : h ≤ 1) :
    Engine ρ P r (either C (dual A a h)) := by
  let T := Nectar.bend hp hu
  have hδ : 0 < (0.0000001:ℝ) := by norm_num
  apply Engine.relax (Engine.add (Engine.add he natural T hδ) natural (opposite T) hδ)
  intro d n u v hx hy hh
  rcases hh with hh|h₁|h₂
  · exact Or.inl (Or.inl hh)
  · exact Or.inl (Or.inr (excess A a hp hu hx hy h₁))
  right
  exact (excess A a hp hu hy hx h₂).trans_eq (add_comm ..)

end
end Linnik2.Finch.Gannet.Canopy

end
