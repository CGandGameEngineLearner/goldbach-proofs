import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U72
import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.R09
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger073 for the common LinnikFiveUnconditional environment.

/- BirchTurnBill -/
section
namespace Linnik2.Finch.Melia.Pyrus.BirchTurn
open Dahlia (Pattern)
noncomputable section

lemma z_fee (D : Book) (k l : ℕ) : due D k l .z zFine =
    dueAt D k l .z zFine 0 + (dueAt D k l .z zFine 1 + (dueAt D k l .z zFine 2 + (dueAt D k l .z zFine 3 + dueLast D k l .z zFine))) := by
  rw [due_sum,show List.range zFine.count = [0,1,2,3] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]

theorem bill : invoice entry 10000000000000000 4000000000000000 zFine mBins fBins = 16703030084675387 := by
  rw [invoice,z_fee,m_cost,f_cost,z0,z1,z2,z3,z4,m0,m1,m2,m3,m4,m5,f0,f1,f2,f3]
theorem permit : motion.Permit 1.372391 := by
  apply settle entry (k:=10000000000000000) (l:=4000000000000000) zFine mBins fBins
    (by norm_num [edgeUnit]) (by norm_num) (by norm_num)
  rw [bill]
  norm_num

end
end Linnik2.Finch.Melia.Pyrus.BirchTurn

end

/- BlueBirchTurn -/
section
namespace Linnik2.Blue
noncomputable section
theorem birch_qualified : Qualified radialTurn 1.372391 :=
  qualified_turn (by norm_num) Finch.Melia.Pyrus.BirchTurn.permit
end
end Linnik2.Blue

end

/- CanopyBundle -/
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

variable (σ : Law) (A : Input) (a : ℕ → ℝ)

def suite : Clash :=
  either (either (either (violation σ) (dual A a 0.815))
    (dual A a 0.93)) (dual A a 1)

lemma testing (hp : SlotTest P r t) : Engine ρ P r (violation σ) := by
  have h : 0 < (0.0000001:ℝ) := by norm_num
  have hc : 1.5 < (1.5000001:ℝ) := by norm_num
  apply Engine.relax (C':=violation σ) (Engine.test (Engine.test (Engine.test (Engine.test
    (Engine.test (start (ρ:=ρ) hp) plain_qualified h) birch_qualified h)
    coral_qualified h) (shaped_qualified uniform hc) h) (shaped_qualified σ hc) h)
  intro d n u v hu hv hh
  rcases violate σ hu hv hh with (((h₁|h₂)|h₃)|h₄)|h₅
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h₁))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h₂)))
  · exact Or.inl (Or.inl (Or.inr h₃))
  · exact Or.inl (Or.inr h₄)
  exact Or.inr h₅

theorem enter (hp : SlotTest P r t) : Engine ρ P r (suite σ A a) := by
  exact Engine.bend A a (h:=1) (Engine.bend A a (h:=0.93)
    (Engine.bend A a (h:=0.815) (testing ρ σ hp) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)) (by norm_num) le_rfl

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyGuard -/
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

structure Guard (Good : Signal) where
  fee : Program
  free : Pays fee 0
  nn : ∀ {d} (u : Fin d → ℝ), 0 ≤ fee d u
  paid : ∀ {d} (u : Fin d → ℝ), ¬ Good d u → 1 ≤ fee d u

variable {F G : Signal}

def screen (hP : Pays (highGate P r) 0) : Guard (fun d v => P d v ≤ r) where
  fee := highGate P r
  free := hP
  nn _ := Pecan.gate_nn ..
  paid u h := by
    simp only [highGate,gate,ite_eq_left (lt_of_not_ge h).le,le_refl]

def Guard.join (U : Guard F) (V : Guard G) : Guard (fun d v => F d v ∧ G d v) where
  fee := addProgram U.fee V.fee
  free := by
    have h : Pays (addProgram U.fee V.fee) (0+0) := Pays.plus U.free V.free
    rw [add_zero] at h
    exact @h
  nn u := add_nonneg (U.nn u) (V.nn u)
  paid u hn := by
    by_cases hf : F _ u
    · exact le_add_of_nonneg_of_le (U.nn u) (V.paid u (fun hg => hn ⟨hf,hg⟩))
    exact le_add_of_le_of_nonneg (U.paid u hf) (V.nn u)

def enforced : Signal := fun d v =>
  motionPay d v ≤ 3.2839 ∧ crest 0 1.42 d v ≤ 2.6588 ∧ crest 1 1.77 d v ≤ 3.3499 ∧
  crest (-0.5) 1.45 d v ≤ 2.3567 ∧ crest (-1.5) 1.5 d v ≤ 1.7907 ∧
  Cord.pressure 32 v ≤ 0.346702

def limits : Guard enforced :=
  (screen high_bar).join ((screen paidBlack).join ((screen paidWhite).join
   ((screen paidBerry).join ((screen paidRed).join
    (screen (Tansy.pressure_free 32 (by norm_num : (0.346701:ℝ) < 0.346702)))))))

variable {p : ℝ}

def charge (U : Guard F) (p : ℝ) : Program := fun d v => U.fee d v/p

theorem Guard.divided (U : Guard F) (hp : 0 < p) : Pays (charge U p) 0 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ε he
  filter_upwards [U.free h hv hk hk' (ε*p) (by positivity)] with j hj
  filter_upwards [hj] with q hq
  intro w _ hw
  filter_upwards [hq w hw] with x hx
  obtain ⟨e,⟨hn,hs⟩,hl⟩ := hx
  refine ⟨fun b => e b / p,⟨fun b => div_nonneg (hn b) hp.le,?_⟩,?_⟩
  · rw [←sum_div,div_le_iff₀ hp,mul_assoc]
    exact hs
  intro b
  simp only [Pecan.trace,weightAt,charge,div_mul_eq_mul_div,←sum_div,zero_add]
  exact div_le_div_of_nonneg_right (by simpa only [Pecan.trace,weightAt,zero_add] using hl b) hp.le

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyRider -/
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

def Guard.add (l : Label) {F : Signal} (U : Guard F) (hp : 0 < c) : Label :=
  ⟨addProgram l.test (charge U c),l.price,l.lower,by
    have h : Pays (addProgram l.test (charge U c)) (l.price+0) :=
      Pays.plus l.cost (U.divided hp)
    rw [add_zero] at h
    exact @h,fun d X _ _ y => add_nonneg (l.nn d X y)
      (div_nonneg (U.nn _) hp.le)⟩

def fair (u : Fin d → ℝ) := valid u ∧ PathRule u ∧ admissible u ∧ enforced d u

end
end Linnik2.Finch.Gannet.Canopy

end

/- OakMerge -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
noncomputable section

theorem joinRows (f : ℕ → ℕ)
    (count80 : f 80 = 760962)
    (count81 : f 81 = 755937)
    (count82 : f 82 = 750850)
    (count83 : f 83 = 746653)
    (count84 : f 84 = 741267)
    (count85 : f 85 = 735831)
    (count86 : f 86 = 731331)
    (count87 : f 87 = 725504)
    (count88 : f 88 = 719632)
    (count89 : f 89 = 714752)
    (count90 : f 90 = 708382)
    (count91 : f 91 = 701957)
    (count92 : f 92 = 696560)
    (count93 : f 93 = 689475)
    (count94 : f 94 = 682301)
    (count95 : f 95 = 676142)
    (count96 : f 96 = 667983)
    (count97 : f 97 = 659753)
    (count98 : f 98 = 652468)
    (count99 : f 99 = 642793)
    (count100 : f 100 = 633016)
    (count101 : f 101 = 624172)
    (count102 : f 102 = 612342)
    (count103 : f 103 = 600485)
    (count104 : f 104 = 589383)
    (count105 : f 105 = 574736)
    (count106 : f 106 = 559917)
    (count107 : f 107 = 545857)
    (count108 : f 108 = 527208)
    (count109 : f 109 = 508399)
    (count110 : f 110 = 490054)
    (count111 : f 111 = 465878)
    (count112 : f 112 = 441400)
    (count113 : f 113 = 416712)
    (count114 : f 114 = 384345)
    (count115 : f 115 = 350712)
    (count116 : f 116 = 316013)
    (count117 : f 117 = 269018)
    (count118 : f 118 = 220970)
    (count119 : f 119 = 180504)
    (count120 : f 120 = 127694)
    (count121 : f 121 = 71718)
    (count122 : f 122 = 39795)
    (count123 : f 123 = 12327)
    : ((List.range' 80 44).map f).sum = 23723188 := by
  rw [show List.range' 80 44 = [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] by decide +kernel]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [count80,count81,count82,count83,count84,
    count85,count86,count87,count88,count89,
    count90,count91,count92,count93,count94,
    count95,count96,count97,count98,count99,
    count100,count101,count102,count103,count104,
    count105,count106,count107,count108,count109,
    count110,count111,count112,count113,count114,
    count115,count116,count117,count118,count119,
    count120,count121,count122,count123]
  decide +kernel
end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakJoin -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Filter
noncomputable section

theorem confirmed : Confirmed :=
  joinRows (fun j => present j 6)
    count80 count81 count82 count83 count84 count85
    count86 count87 count88 count89 count90 count91
    count92 count93 count94 count95 count96 count97
    count98 count99 count100 count101 count102 count103
    count104 count105 count106 count107 count108 count109
    count110 count111 count112 count113 count114 count115
    count116 count117 count118 count119 count120 count121
    count122 count123

theorem ample : ∀ᶠ X : ℕ in Filter.atTop,
    0.483593*Real.log X ≤ ∑ q ∈ pack 124 X, mu q := pack_gain confirmed
end
end Linnik2.Skew.Band.Sedge.Oak

end

/- BlueOak -/
section
namespace Linnik2.Blue
noncomputable section
open Finch.Pine (Law)
variable (ρ : Law)

theorem oak_cost : Pays (trimmed ρ) 1.27101 :=
  sharp_rate ρ Skew.Band.Sedge.Oak.confirmed

def oak : Label := ⟨trimmed ρ,1.27101,by norm_num,oak_cost ρ,(pine ρ).nn⟩

end
end Linnik2.Blue

end

/- CanopyOffer -/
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

lemma fair.slim {u : Fin d → ℝ} (hu : fair u) : slim u :=
  ⟨hu.2.2.1.1,hu.2.2.1.2.1⟩

structure Offer where
  rho : Law
  test : Law
  tax : Law
  A : Input
  a : ℕ → ℝ
  P : Program
  r : ℝ
  t : ℝ
  ok : SlotTest P r t
  amount : ℕ → ℝ
  slope : ℕ → ℝ
  flat : ℕ → ℝ
  value : Program
  evidence : {C : Clash // Engine rho P r C} :=
    ⟨suite test A a,enter rho test A a ok⟩

namespace Offer
variable (B : Offer)

def net : Program := fun d u =>
  B.value d u - B.slope d * trimmed B.tax d u - B.flat d

def flags : Clash := B.evidence.val

def z : Program := selected B.rho

structure Ready (d : ℕ) : Prop where
  floor : 0.000001 ≤ B.amount d
  tax_nn : 0 ≤ B.slope d
  flat_nn : 0 ≤ B.flat d
  max : ∀ u : Fin d → ℝ, fair u → B.net d u ≤ B.amount d
  high : ∀ u : Fin d → ℝ, fair u → B.amount d*B.z d u < B.net d u → B.r ≤ B.P d u
  pair : ∀ u v : Fin d → ℝ, fair u → fair v → ¬ B.flags u v →
    B.amount d * B.z d u < B.net d u → 0 < B.net d v → 0 < B.z d v →
    B.net d u * B.z d v + (1-B.z d u) * B.net d v ≤ B.amount d * B.z d v

def excess : Program := fun d v =>
  if B.Ready d ∧ fair v then B.net d v / B.amount d else 0

variable {B} {u v : Fin d → ℝ}

lemma Ready.pos (h : B.Ready d) : 0 < B.amount d := lt_of_lt_of_le (by norm_num) h.floor

lemma excess_pos (h : 0 < B.excess d v) :
    B.Ready d ∧ fair v ∧ B.excess d v = B.net d v / B.amount d := by
  by_cases g : B.Ready d ∧ fair v
  · exact ⟨g.1,g.2,ite_eq_left g⟩
  simp [excess,g] at h

lemma inspect (hu : valid u) (h : 1 * selected B.rho d u < B.excess d u) :
    B.Ready d ∧ fair u ∧ B.amount d*B.z d u < B.net d u := by
  rw [one_mul] at h
  obtain ⟨hr,hf,he⟩ := excess_pos ((hu.select B.rho).1.trans_lt h)
  rw [he,lt_div_iff₀ hr.pos,mul_comm] at h
  exact ⟨hr,hf,h⟩

theorem deal (B : Offer) : Deal B.rho 1 B.excess B.P B.r B.flags := by
  refine ⟨zero_lt_one,?_,?_⟩
  · intro d u hu h
    obtain ⟨hr,hf,hm⟩ := inspect hu h
    exact hr.high _ hf hm
  intro d u v hu _ h hv hz hc
  obtain ⟨hr,hf,hm⟩ := inspect hu h
  obtain ⟨_,hg,he⟩ := excess_pos hv
  rw [he,lt_div_iff₀ hr.pos,zero_mul] at hv
  by_contra h₁
  have hh := hr.pair u v hf hg h₁ hm hv hz
  have h₂ : B.excess d u = B.net d u/B.amount d := ite_eq_left ⟨hr,hf⟩
  rw [one_mul,h₂,he,div_mul_eq_mul_div,←mul_div_assoc,←add_div,lt_div_iff₀ hr.pos,mul_comm] at hc
  exact (not_lt.mpr hh) hc

end Offer

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyQuote -/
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

namespace Offer
variable (B : Offer)

def main : Label := Engine.label B.evidence.property B.deal

def chargeable : Label := limits.add B.main (by norm_num : (0:ℝ)<0.000001)

def labels (i : Bool) : Label := if i then B.chargeable else oak B.tax

def debit : Program := fun d v =>
  B.amount d * B.chargeable.test d v + B.slope d * trimmed B.tax d v + B.flat d

def quote (d : ℕ) := B.amount d * 2.2043 + B.slope d * 1.27101 + B.flat d * 4.09754

lemma main_nn {u : Fin d → ℝ} (hu : valid u) : 0 ≤ B.main.test d u := add_nonneg (mul_nonneg (sub_nonneg.mpr (hu.select B.rho).2) (climb_mem _).1)
    (mul_nonneg (hu.select B.rho).1 (climb_mem _).1)

lemma charge_le (u : Fin d → ℝ) : B.main.test d u ≤ B.chargeable.test d u :=
  le_add_of_nonneg_right (div_nonneg (limits.nn u) (by norm_num : (0:ℝ) ≤ 0.000001))

variable {B} {u : Fin d → ℝ}

theorem Ready.live (h : B.Ready d) (hu : fair u) :
    B.value d u ≤ B.debit d u := by
  have he : B.excess d u = B.net d u / B.amount d := ite_eq_left ⟨h,hu⟩
  have hg : B.excess d u ≤ 1 := by rw [he]; exact (div_le_one h.pos).mpr (h.max _ hu)
  have ht : B.excess d u ≤ 1*B.main.test d u :=
    Engine.covers B.evidence.property B.deal u hu.1 hg
  rw [he,one_mul] at ht
  have hm := (div_le_iff₀ h.pos).mp (ht.trans (B.charge_le u))
  unfold net at hm
  unfold debit
  linarith only [hm]

theorem Ready.block (h : B.Ready d) (hu : valid u) (hf : ¬enforced d u) :
    1 ≤ B.debit d u := by
  have hc : 1 / (0.000001:ℝ) ≤ B.chargeable.test d u :=
    le_add_of_nonneg_of_le (B.main_nn hu)
      (div_le_div_of_nonneg_right (limits.paid u hf) (by norm_num))
  have hh := mul_le_mul h.floor hc (by norm_num) h.pos.le
  obtain ⟨hz,hz'⟩ := hu.select B.tax
  have h₁ : 0 ≤ trimmed B.tax d u := by unfold Blue.trimmed; nlinarith only [hz,hz']
  unfold debit
  linarith only [hh,mul_nonneg h.tax_nn h₁,h.flat_nn]

end Offer

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyColumn -/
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

open Weave Briar
namespace Offer
variable {B : Offer} {v : J → Fin d → ℝ} {b : J → ℝ}

theorem Ready.totals (h : B.Ready d) (ha : Weave.At v b B.labels) :
    (∑ i, B.debit d (v i)*b i) ≤ B.quote d := by
  have hw : (∑ i, B.chargeable.test d (v i)*b i) ≤ 2.2043 := ha.paid true
  have ht : (∑ i, Blue.trimmed B.tax d (v i)*b i) ≤ 1.27101 := ha.paid false
  simp only [debit,quote,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hw h.pos.le)
    (mul_le_mul_of_nonneg_left ht h.tax_nn)) (mul_le_mul_of_nonneg_left ha.mass h.flat_nn)

variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {x : (ZMod Q)ˣ}

theorem blocked (u : Fin d → ℝ) (hu : valid u) : yield4 d h x u ≤ Briar.mass d h x := by
  refine value_le _ _ _ ?_
  intro i j k l
  change u i * u j * u k * u l ≤ 1
  have hi := hu.2 i
  have hj := hu.2 j
  have hk := hu.2 k
  have hl := hu.2 l
  have hy := (mul_le_of_le_one_left hj.1 hi.2).trans hj.2
  have hz := (mul_le_of_le_one_left hk.1 hy).trans hk.2
  exact (mul_le_of_le_one_left hl.1 hz).trans hl.2

theorem Ready.column [NeZero d] (hr : B.Ready d) (ha : Weave.At v b B.labels)
    (he : 0 ≤ ε)
    (hc : ∀ u : Fin d → ℝ, fair u → yield4 d h x u ≤ Briar.mass d h x * B.value d u + ε) :
    (∑ i, yield4 d h x (v i)*b i) ≤ Briar.mass d h x * B.quote d + ε*4.09754 := by
  have hm := Briar.mass_nn d h x
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (hr.totals ha) hm)
    (mul_le_mul_of_nonneg_left ha.mass he))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_assoc,←add_mul]
  rcases (ha.nn i).eq_or_lt with h₀|hp
  · rw [←h₀,mul_zero,mul_zero]
  have hv : valid (v i) := ⟨NeZero.ne _,ha.box i⟩
  apply mul_le_mul_of_nonneg_right _ hp.le
  by_cases hf : enforced d (v i)
  · have hu : fair (v i) := ⟨hv,ha.path i,ha.low i hp,hf⟩
    exact (hc _ hu).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hr.live hu) hm) _)
  exact (blocked _ hv).trans (le_add_of_le_of_nonneg (le_mul_of_one_le_right hm
    (hr.block hv hf)) he)

end Offer

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyPlan -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {R A : ℝ}

def Bounds (h : Nat.Coprime 3 Q) (d : ℕ) (B : History → I → Offer) (A ε R : ℝ) :=
  ∃ F : (ZMod Q)ˣ → ℝ, (𝔼 b, F b) ≤ A * (𝔼 b, Briar.mass d h b) + ε ∧
  ∀ b (P : History), ∃ (i : I) (e : ℝ), 0 ≤ e ∧ (B P i).Ready d ∧
    (∀ u : Fin d → ℝ, fair u → yield4 d h b u ≤
      Briar.mass d h b * (B P i).value d u + e) ∧
    Briar.mass d h b * (B P i).quote d + e*4.09754 ≤
      F b + R * ((allRows d h b).diff (P d))

def Plan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
    ∃ (I : Type) (_ : Fintype I) (B : History → I → Offer),
      ∀ᶠ q : ℕ in atTop, ∃ (Q : ℕ) (_ : NeZero Q) (s : Arcade.Shell (rack q) Q),
        Bounds s.coprime q.factorial B A ε R

omit [Fintype I] in
theorem Bounds.report [NeZero d] {B : History → I → Offer} {h : Nat.Coprime 3 Q}
    (hh : Bounds h d B A ε R) (hr : 0 ≤ R) :
    Linnik2.Hazel.Report h d (fun P (i : I × Bool) => (B P i.1).labels i.2) A ε R := by
  obtain ⟨F,hF,hc⟩ := hh
  refine ⟨F,hF,?_⟩
  intro b P J _ v r ha
  obtain ⟨i,e,he,hg,hd,hi⟩ := hc b P
  have hp : Weave.At v r (B P i).labels :=
    ⟨ha.box,ha.path,ha.nn,ha.low,ha.mass,fun j => ha.paid (i,j)⟩
  refine (hg.column hp he hd).trans (hi.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) hr)))
  exact expect_nonneg fun _ _ => le_max_left _ _

theorem Plan.catalog (h : Plan A) : Catalog A := by
  intro ε hε
  obtain ⟨R,hR,I,hI,B,hb⟩ := h ε hε
  refine ⟨R,hR,I × Bool,inferInstance,fun P i => (B P i.1).labels i.2,?_⟩
  filter_upwards [hb] with q hq
  obtain ⟨Q,_,s,hs⟩ := hq
  exact ⟨Q,_,s,hs.report hR⟩

theorem Plan.frozen (h : Plan A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  exact h.catalog.frozen ha hA

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryScan -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

def error (f : I → ℝ) (z : Fin m → I) := (𝔼 j, f (z j)) - 𝔼 i, f i

lemma variance₂ [Nonempty I] (f : I → ℝ) (hf : (𝔼 i, f i^2) ≤ 1) (m : ℕ) [NeZero m] :
    (𝔼 z : Fin m → I, (error f z)^2) ≤ 1 / (m:ℝ) := by
  let x := 𝔼 i, f i
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (𝔼 i, (f i-x)) = 0 := by
    rw [expect_sub_distrib,expect_const univ_nonempty,sub_self]
  have hb : (𝔼 i, (f i-x)^2) ≤ 1 := by
    simp only [sub_sq,expect_add_distrib,expect_sub_distrib,←expect_mul,←mul_expect,
      expect_const univ_nonempty]
    unfold x
    linarith only [hf,sq_nonneg (𝔼 i, f i)]
  have hd (z : Fin m → I) : error f z = (∑ j, (f (z j)-x))/(m:ℝ) := by
    simpa only [error,x,expect_sub_distrib,expect_const univ_nonempty,card_univ,Fintype.card_fin]
      using (expect_eq_sum_div_card (s:=univ) (fun j => f (z j)-x))
  simp_rw [hd,div_pow,div_eq_mul_inv]
  rw [←expect_mul,independent (fun i => f i-x) he]
  simp only [←div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (m:ℝ))]

structure Scan (I : Type) where
  mass : Input
  nn : ∀ d i, 0 ≤ mass d i
  sum : ∀ d [NeZero d], (𝔼 i, mass d i) ≤ 1
  read : (d : ℕ) → (Fin d → ℝ) → I → Fin d → ℝ
  unit : ∀ {d} {u : Fin d → ℝ}, valid u → ∀ j, (𝔼 i, read d u j i ^ 2) ≤ 1

variable (A : Scan I) (u : Fin d → ℝ) (z : Fin m → Fin d)
def Scan.loss := ∑ j, (error (A.read d u j) z)^2

lemma Scan.risk (hu : valid u) (m : ℕ) [NeZero m] :
    (𝔼 z : Fin m → Fin d, A.loss u z) ≤ Fintype.card I * (1/(m:ℝ)) := by
  have : NeZero d := ⟨hu.1⟩
  unfold loss
  rw [expect_sum_comm]
  refine (sum_le_sum fun j _ => variance₂ _ (A.unit hu j) m).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryPortion -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

lemma replicate [Nonempty I] (f : I → ℝ) (m : ℕ) :
    (𝔼 z : Fin m → I, ∑ i, f (z i)) = m*(𝔼 i, f i) := by
  induction m with
  | zero => simp only [Fin.sum_univ_zero,expect_const univ_nonempty,Nat.cast_zero,zero_mul]
  | succ m ih =>
    rw [←Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (m+1) => I)) _ _ (fun _ => rfl),
      ←univ_product_univ,expect_product,expect_comm]
    simp only [Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
      expect_add_distrib,expect_const univ_nonempty,ih,Nat.cast_add,Nat.cast_one]
    ring

lemma sample_mean [Nonempty I] (f : I → ℝ) (m : ℕ) [NeZero m] :
    (𝔼 z : Fin m → I, 𝔼 j, f (z j)) = 𝔼 i, f i := by
  have he (z : Fin m → I) : (𝔼 j, f (z j)) = (∑ i, f (z i))/(m:ℝ) := by
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  simp_rw [he]
  rw [←expect_div,replicate,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℝ) ≠ 0)]

omit [Fintype I]
variable (A : Scan I) (δ : ℝ) (m d : ℕ)

def Scan.ticket {m d : ℕ} (z : Fin m → Fin d) :=
  max (1 + δ - (𝔼 j, A.mass d (z j))) 0

def Scan.pot := 𝔼 z : Fin m → Fin d, A.ticket δ z

lemma Scan.pot_ge [NeZero d] [NeZero m] : δ ≤ A.pot δ m d := by
  have h : (𝔼 z : Fin m → Fin d, ((1+δ)-(𝔼 j, A.mass d (z j)))) ≤ A.pot δ m d :=
    expect_le_expect fun _ _ => le_max_left _ _
  rw [expect_sub_distrib,expect_const univ_nonempty,sample_mean] at h
  linarith only [h,A.sum d]

variable {δ m d}
def Scan.weight (A : Scan I) (δ : ℝ) (z : Fin m → Fin d) :=
  A.ticket δ z / A.pot δ m d

variable [NeZero d] [NeZero m] (hδ : 0 < δ)
include hδ

lemma Scan.weight_mem (z : Fin m → Fin d) :
    A.weight δ z ∈ Set.Icc (0:ℝ) ((1+δ)/δ) := by
  have hp := A.pot_ge δ m d
  refine ⟨div_nonneg (le_max_right _ _) (hδ.le.trans hp),?_⟩
  refine div_le_div₀ (by positivity) ?_ hδ hp
  exact max_le (sub_le_self _ (expect_nonneg fun i _ => A.nn d (z i))) (by positivity)

lemma Scan.total : (𝔼 z : Fin m → Fin d, A.weight δ z) = 1 := by
  unfold weight
  rw [←expect_div]
  exact div_self (hδ.trans_le (A.pot_ge δ m d)).ne'

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryRecord -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

variable (A : Scan I) (δ : ℝ)
def Scan.record (v : Fin d → ℝ) (z : Fin m → Fin d) :=
  A.loss v z ≤ δ^2 ∧ (𝔼 j, A.mass d (z j)) ≤ 1+δ

lemma Scan.record.error_le {A : Scan I} {δ : ℝ} {v : Fin d → ℝ} {z : Fin m → Fin d}
    (h : A.record δ v z) (hδ : 0 < δ) (i : I) :
    |error (A.read d v i) z| ≤ δ := by
  have hg : (error (A.read d v i) z)^2 ≤ A.loss v z :=
    single_le_sum (f:=fun a => (error (A.read d v a) z)^2)
      (fun _ _ => sq_nonneg _) (mem_univ _)
  exact le_of_sq_le_sq (by rw [sq_abs];exact hg.trans h.1) hδ.le

variable {δ} [NeZero m] [NeZero d]
lemma Scan.fee (hδ : 0 < δ) (v : Fin d → ℝ) (z : Fin m → Fin d) :
    A.weight δ z * (if F d v then (1:ℝ) else 0) ≤
    A.weight δ z * (if F d v ∧ A.record δ v z then (1:ℝ) else 0)
      + ((1+δ)/δ/δ^2) * A.loss v z := by
  have hl : 0 ≤ A.loss v z := sum_nonneg fun _ _ => sq_nonneg _
  have hl' : 0 ≤ ((1+δ)/δ/δ^2) * A.loss v z := by positivity
  by_cases h : A.record δ v z
  · simp only [h,and_true]
    exact le_add_of_nonneg_right hl'
  have hw := A.weight_mem hδ z
  have hb : A.weight δ z * (if F d v then (1:ℝ) else 0) ≤ A.weight δ z :=
    mul_le_of_le_one_right hw.1 (by split <;> norm_num)
  refine hb.trans (le_add_of_nonneg_of_le (mul_nonneg hw.1 (by split <;> norm_num)) ?_)
  rcases le_or_gt (𝔼 j, A.mass d (z j)) (1+δ) with ht|ht
  · have he : δ^2 ≤ A.loss v z := le_of_not_ge fun hh => h ⟨hh,ht⟩
    refine hw.2.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ (1+δ)/δ/δ^2)))
    rw [div_mul_cancel₀ _ (pow_pos hδ _).ne']
  rw [weight,ticket,max_eq_right (sub_nonpos.mpr ht.le),zero_div]
  exact hl'

lemma Scan.retain (hδ : 0 < δ) {v : Fin d → ℝ} (hv : valid v)
    (hm : (1+δ)/δ/δ^2 * (Fintype.card I * (1/(m:ℝ))) ≤ ε) :
    (1-ε) * (if F d v then (1:ℝ) else 0) ≤
      𝔼 z : Fin m → Fin d, A.weight δ z * (if F d v ∧ A.record δ v z then (1:ℝ) else 0) := by
  by_cases h : F d v
  · have ht := expect_le_expect (s:=univ) fun z (_ : z ∈ (@univ (Fin m → Fin d) _)) =>
      A.fee (F:=F) hδ v z
    rw [expect_add_distrib,←expect_mul,←mul_expect,A.total hδ] at ht
    have hh := (mul_le_mul_of_nonneg_left (A.risk v hv m)
      (by positivity : 0 ≤ (1+δ)/δ/δ^2)).trans hm
    rw [ite_eq_left h] at ht ⊢
    linarith only [ht,hh]
  rw [ite_eq_right h,mul_zero]
  exact expect_nonneg fun z _ => mul_nonneg (A.weight_mem hδ z).1 (by split <;> norm_num)

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberrySlots -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

variable {ρ : Law}

def found (W : I → Clash) (S : Finset I) : Clash := fun u v => ∃ j ∈ S, W j u v

omit [Fintype I] in
lemma expand (W : I → Clash)
    (hw : ∀ {Z : Clash}, Engine ρ P r Z → ∀ j, Engine ρ P r (either Z (W j)))
    (he : Engine ρ P r C) (S : Finset I) : Engine ρ P r (either C (found W S)) := by
  induction S using Finset.induction_on with
  | empty =>
    apply he.relax
    intro _ _ _ _ _ _ h
    rcases h with h|⟨j,hj,_⟩
    · exact h
    exact False.elim (notMem_empty j hj)
  | @insert i s _ ih =>
    apply Engine.relax (hw (Z:=either C (found W s)) ih i)
    intro d n u v _ _ h
    rcases h with h|⟨j,hj,g⟩
    · exact Or.inl (Or.inl h)
    rcases mem_insert.mp hj with rfl|hj
    · exact Or.inr g
    exact Or.inl (Or.inr ⟨j,hj,g⟩)

def site (a : ℕ → Fin m → ℕ) (j : Fin m) :=
  chain fun d => atNat (a d j)

def spike (δ : ℝ) (a : ℕ → Fin m → ℕ) (j : Fin m) : Clash :=
  separates (shaped (site a j)) (1.5+δ^2/4) (δ^2/8)

theorem watch (he : Engine ρ P r C) (hδ : 0 < δ) (a : ℕ → Fin m → ℕ) :
    Engine ρ P r (either C (found (spike δ a) univ)) := by
  apply expand _ _ he
  intro Z hz j
  exact hz.test (shaped_qualified _ (by linarith only [pow_pos hδ 2] :
    1.5 < 1.5+δ^2/4)) (by positivity : 0 < δ^2/8)

lemma site_select {a : ℕ → Fin m → ℕ} {z : Fin m → Fin d}
    (hz : ∀ j, (z j).val = a d j) (j : Fin m) (v : Fin d → ℝ) :
    selected (site a j) d v = v (z j)^2 := by
  change selected (atNat (a d j)) d v = _
  rw [←hz,atNat_select]

theorem spike_at (hδ : 0 < δ) (hk : δ ≤ 0.1) {a : ℕ → Fin m → ℕ} {z : Fin m → Fin d}
    (hz : ∀ j, (z j).val = a d j) {u v : Fin d → ℝ} (hu : valid u) (hv : valid v)
    {j : Fin m} (h : 1+δ^2 ≤ u (z j)^2 + v (z j)^2) :
    spike δ a j u v := by
  obtain ⟨p,q⟩ := hu.select (site a j)
  obtain ⟨p',q'⟩ := hv.select (site a j)
  have hs : δ^2 ≤ (0.1:ℝ)^2 := pow_le_pow_left₀ hδ.le hk 2
  unfold spike separates shaped
  rw [←site_select hz j u,←site_select hz j v] at h
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryShift -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

variable (A : Scan I) (δ : ℝ)
def names (z : Fin m → Fin d) := fun j => (z j).val

def Scan.caseAt (F : Signal) (a : Fin m → ℕ) : Signal := fun d v =>
  F d v ∧ ∃ z : Fin m → Fin d, names z = a ∧ A.record δ v z

def Scan.panel (F G : Signal) (a : Fin m → ℕ) : Program :=
  light ρ (A.caseAt δ F a) (A.caseAt δ G a)

def Scan.conclusive (H : Clash) :=
  ∀ {d m} [NeZero m] {u v : Fin d → ℝ} (z : Fin m → Fin d),
    valid u → valid v → A.record δ u z → A.record δ v z →
    (∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) → ¬H u v

lemma names_eq {x y : Fin m → Fin d} (h : names x = names y) : x = y :=
  funext fun j => Fin.ext (congrFun h j)

lemma Scan.case_names (z : Fin m → Fin d) (v : Fin d → ℝ) :
    A.caseAt δ F (names z) d v ↔ F d v ∧ A.record δ v z := by
  constructor
  · rintro ⟨h,t,he,hr⟩
    rw [names_eq he] at hr
    exact ⟨h,hr⟩
  rintro ⟨h,hr⟩
  exact ⟨h,z,rfl,hr⟩

variable {A δ ρ} {H : Clash}
theorem Scan.spot (he : Engine ρ P r C) (hδ : 0 < δ) (hk : δ ≤ 0.1)
    (ht : A.conclusive δ H) (m : ℕ) [NeZero m] (E : Box J)
    (hf : Strong F P r) (hc : same F G (either (either C H) E.meets)) :
    Flexible (A.panel (m:=m) ρ δ F G) 2.2043 := by
  intro a
  let X (F : Signal) : Signal := fun d => A.caseAt δ F (a d) d
  change Pays (light ρ (X F) (X G)) 2.2043
  apply watch he hδ a E (F:=X F) (G:=X G)
  · exact fun v hv h => hf v hv h.1
  intro d u v hu hv hx hy
  obtain ⟨h₁,z,hz,hx⟩ := hx
  obtain ⟨h₂,t,hh,hy⟩ := hy
  rw [names_eq (hh.trans hz.symm)] at hy
  rcases hc u v hu hv h₁ h₂ with (h|h)|h
  · exact Or.inl (Or.inl h)
  · have hr := mt (ht z hu hv hx hy) (not_not.mpr h)
    push Not at hr
    obtain ⟨j,hj⟩ := hr
    exact Or.inl (Or.inr ⟨j,mem_univ _,spike_at hδ hk (congrFun hz) hu hv hj.le⟩)
  exact Or.inr h

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryDraw -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

variable (A : Scan I) (δ : ℝ)

def Scan.draw (F G : Signal) (m : ℕ) : Program := fun d v =>
  𝔼 z : Fin m → Fin d, A.weight δ z * A.panel ρ δ F G (names z) d v

variable {δ} [NeZero m]
lemma Scan.sample (hδ : 0 < δ) :
    Sampled (A.panel (m:=m) ρ δ F G) (A.draw ρ δ F G m) := by
  intro d _
  let T := Fin m → Fin d
  have hp : 0 < (Fintype.card T : ℝ) := by positivity
  let b := (Fintype.card T : ℝ)⁻¹
  refine ⟨T,inferInstance,fun z => b * A.weight δ z,names,fun z =>
    mul_nonneg (inv_nonneg.mpr hp.le) (A.weight_mem hδ z).1,?_,?_⟩
  · have ht := A.total (m:=m) (d:=d) hδ
    rw [expect_eq_sum_div_card,card_univ,div_eq_inv_mul] at ht
    rw [←mul_sum]
    exact ht
  intro v
  rw [draw,expect_eq_sum_div_card,card_univ,div_eq_inv_mul,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

omit [NeZero m] in
lemma Scan.inline (z : Fin m → Fin d) (v : Fin d → ℝ) :
    A.weight δ z * A.panel ρ δ F G (names z) d v =
      (1-selected ρ d v)*(A.weight δ z * (if F d v ∧ A.record δ v z then (1:ℝ) else 0)) +
      selected ρ d v*(A.weight δ z * (if G d v ∧ A.record δ v z then (1:ℝ) else 0)) := by
  simp only [panel,light,case_names,mul_add,mul_left_comm (A.weight δ z)]

lemma Scan.below [NeZero d] (hδ : 0 < δ) {v : Fin d → ℝ} (hv : valid v)
    (hm : (1+δ)/δ/δ^2 * (Fintype.card I * (1/(m:ℝ))) ≤ ε) :
    (1-ε)*light ρ F G d v ≤ A.draw ρ δ F G m d v := by
  obtain ⟨hp,hq⟩ := hv.select ρ
  rw [draw]
  simp_rw [Scan.inline (F:=F) (G:=G) (δ:=δ) ρ A]
  rw [expect_add_distrib,←mul_expect,←mul_expect,light,mul_add,mul_left_comm (1-ε),
    mul_left_comm (1-ε) (selected ρ d v)]
  exact add_le_add (mul_le_mul_of_nonneg_left (A.retain hδ hv hm) (sub_nonneg.mpr hq))
    (mul_le_mul_of_nonneg_left (A.retain hδ hv hm) hp)

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryEngine -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

variable {ρ : Law} {H : Clash} {A : Scan I}

lemma sample_size (η δ R : ℝ) (hη : 0 < η) (hδ : 0 < δ) (hr : 0 ≤ R) :
    ∃ m : ℕ, NeZero m ∧ (1+δ)/δ/δ^2 * (R * (1/(m:ℝ))) ≤ η := by
  let u := (1+δ)/δ/δ^2 * R
  have hu : 0 ≤ u := by unfold u; positivity
  obtain ⟨m,hm₀,hm⟩ := size_choice (show 0 < η/(u+1) by positivity)
  refine ⟨m,hm₀,?_⟩
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_left hm hu).trans
  rw [←mul_div_assoc]
  exact (div_le_iff₀ (by positivity : 0 < u+1)).mpr (by linarith only [hη])

theorem Scan.extend (he : Engine ρ P r C) (ht : A.conclusive δ H)
    (hδ : 0 < δ) (hkδ : δ ≤ 0.1) : Engine ρ P r (either C H) := by
  intro J _ E F G hf hc ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  let η := min (ν/47) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/4 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  obtain ⟨m,hm₀,hm⟩ := sample_size η δ (Fintype.card I) hη hδ (by positivity)
  have hPay : Pays (A.draw ρ δ F G m) 2.2043 :=
    (Scan.spot he hδ hkδ ht m E hf hc).sample (A.sample ρ hδ)
  filter_upwards [hPay h hv hk hk' (21*η) (by positivity)] with j hj
  filter_upwards [hj] with q hq
  intro w _ hw
  filter_upwards [hq w hw] with x hx
  exact hx.floor hη (hη'.trans (by norm_num)) hη''
    (fun y => A.below ρ hδ ⟨NeZero.ne _,envelope_mem _ y⟩ hm)

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryStats -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

def arc (x : ℝ) := x*√(1-x^2)

lemma arc_mem {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : arc x ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨mul_nonneg h.1 (sqrt_nonneg _),
    (mul_le_of_le_one_left (sqrt_nonneg _) h.2).trans
      (sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [sq_nonneg x]⟩)⟩

def centre (u : Fin d → ℝ) := fun i => u i - plain d u

lemma mean_mem {u : Fin d → ℝ} (hu : valid u) : plain d u ∈ Set.Icc (0:ℝ) 1 := by
  have : NeZero d := ⟨hu.1⟩
  exact ⟨expect_nonneg fun i _ => (hu.2 i).1,expect_le univ_nonempty fun i _ => (hu.2 i).2⟩

lemma centre_le {u : Fin d → ℝ} (hu : valid u) (i : Fin d) : centre u i ^2 ≤ 1 := by
  obtain ⟨p,q⟩ := hu.2 i
  obtain ⟨r,s⟩ := mean_mem hu
  unfold centre
  nlinarith only [mul_nonneg (show 0 ≤ 1-(u i - plain d u) by linarith)
    (show 0 ≤ 1+(u i - plain d u) by linarith)]

lemma centre_eq [NeZero d] (u : Fin d → ℝ) :
    (𝔼 i, centre u i^2) = squared d u - plain d u^2 := by
  simp only [plain,squared,centre,sub_sq,expect_add_distrib,expect_sub_distrib,←expect_mul,
    ←mul_expect,expect_const univ_nonempty]
  ring

structure Gauge where
  field : Input
  unit : ∀ d [NeZero d], (𝔼 i, field d i^2) ≤ 1

variable (T : Gauge)

def Gauge.cov (u : Fin d → ℝ) := 𝔼 i, T.field d i * centre u i

def Gauge.read (d : ℕ) (u : Fin d → ℝ) : Fin 4 → Fin d → ℝ :=
  ![u,fun i => centre u i ^2,fun i => T.field d i * centre u i,fun i => arc (u i)]

def Gauge.scan : Scan (Fin 4) where
  mass := fun d i => T.field d i^2
  nn := fun _ _ => sq_nonneg _
  sum := T.unit
  read := T.read
  unit := by
    intro d u hu j
    have : NeZero d := ⟨hu.1⟩
    fin_cases j
    · exact expect_le univ_nonempty fun i _ => pow_le_one₀ (hu.2 i).1 (hu.2 i).2
    · exact expect_le univ_nonempty fun i _ => pow_le_one₀ (sq_nonneg _) (centre_le hu i)
    · refine (expect_le_expect ?_).trans (T.unit d)
      intro i _
      change (T.field d i * centre u i)^2 ≤ _
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (centre_le hu i)
    exact expect_le univ_nonempty fun i _ =>
      pow_le_one₀ (arc_mem (hu.2 i)).1 (arc_mem (hu.2 i)).2

lemma Gauge.cov_le {u : Fin d → ℝ} (hu : valid u) :
    (T.cov u)^2 ≤ squared d u - plain d u^2 := by
  have : NeZero d := ⟨hu.1⟩
  rw [←centre_eq]
  exact (expect_mul_sq_le_sq_mul_sq univ (T.field d) (centre u)).trans
    (mul_le_of_le_one_left (expect_nonneg fun _ _ => sq_nonneg _) (T.unit d))

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryFibre -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

variable {T : Gauge} {u v : Fin d → ℝ} {z : Fin m → Fin d}
def Gauge.rim (T : Gauge) (v : Fin d → ℝ) :=
  radius 1 (plain d v) (squared d v) (rawGap (T.field d) v)

structure Observe (T : Gauge) (δ : ℝ) (z : Fin m → Fin d) (v : Fin d → ℝ) : Prop where
  validAt : valid v
  norm : (𝔼 j, T.field d (z j)^2) ≤ 1+δ
  avg : plain d v - δ ≤ 𝔼 j, v (z j)
  second : (𝔼 j, centre v (z j)^2) ≤ squared d v - plain d v^2 + δ
  grad : |(𝔼 j, T.field d (z j)*centre v (z j)) - T.cov v| ≤ δ
  mixed : (𝔼 j, arc (v (z j))) ≤ T.rim v + δ

lemma observe (hδ : 0 < δ) (hv : valid v) (h : T.scan.record δ v z) : Observe T δ z v := by
  have : NeZero d := ⟨hv.1⟩
  refine ⟨hv,h.2,?_,?_,h.error_le hδ 2,?_⟩
  · have hl : -δ ≤ (𝔼 j, v (z j)) - plain d v := (abs_le.mp (h.error_le hδ 0)).1
    linarith only [hl]
  · have ht : (𝔼 j, centre v (z j)^2) - (𝔼 i, centre v i^2) ≤ δ :=
      (abs_le.mp (h.error_le hδ 1)).2
    rw [centre_eq] at ht
    linarith only [ht]
  have hh : (𝔼 j, arc (v (z j))) - (𝔼 i, arc (v i)) ≤ δ :=
    (abs_le.mp (h.error_le hδ 3)).2
  have hs : (𝔼 i, arc (v i)) ≤ T.rim v :=
    radius_bound (T.field d) hv.2 (by simpa only [one_pow] using T.unit d)
  linarith only [hh,hs]

lemma point_bound {x y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ)
    (ht : x^2+y^2 ≤ 1+δ^2) : x*y ≤ arc y + δ := by
  have hl : 0 ≤ 1-y^2 := sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2)
  have hb : x ≤ √(1-y^2)+δ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [ht,sq_sqrt hl,mul_nonneg (sqrt_nonneg (1-y^2)) hδ.le]
  unfold arc
  linarith only [mul_le_mul_of_nonneg_right hb hy.1,mul_le_of_le_one_right hδ.le hy.2]

lemma Observe.cross [NeZero m] (hu : Observe T δ z u) (hv : Observe T δ z v)
    (hδ : 0 < δ) (ht : ∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) :
    (𝔼 j, centre u (z j) * centre v (z j)) ≤
      T.rim v - plain d u * plain d v + 4*δ := by
  let U := plain d u
  let V := plain d v
  have hb (j) : centre u (z j) * centre v (z j) ≤
      arc (v (z j)) + δ - U*v (z j) - V*u (z j) + U*V := by
    unfold centre U V
    linarith only [point_bound (hv.validAt.2 _) hδ (ht j)]
  have hg := expect_le_expect (s:=univ) fun j _ => hb j
  simp only [expect_add_distrib,expect_sub_distrib,expect_const univ_nonempty,←mul_expect,U,V] at hg
  obtain ⟨x,y⟩ := mean_mem hu.validAt
  obtain ⟨x',y'⟩ := mean_mem hv.validAt
  linarith only [hg,hv.mixed,mul_le_mul_of_nonneg_left hu.avg x',
    mul_le_mul_of_nonneg_left hv.avg x, mul_le_of_le_one_right hδ.le y,
    mul_le_of_le_one_right hδ.le y']

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryGram -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

variable {T : Gauge} {u v : Fin d → ℝ} {z : Fin m → Fin d} {a b : ℝ}

lemma gram (w x y : I → ℝ) (a b h : ℝ) :
    2*h*(a*(𝔼 i, w i*x i)+b*(𝔼 i, w i*y i)) ≤
      h^2*(𝔼 i, w i^2)+a^2*(𝔼 i, x i^2)+b^2*(𝔼 i, y i^2)+2*a*b*(𝔼 i, x i*y i) := by
  simp only [mul_expect,←expect_add_distrib]
  apply expect_le_expect
  intro i _
  linarith only [sq_nonneg (a*x i+b*y i-h*w i)]

lemma Gauge.cov_abs {T : Gauge} (hu : valid u) : |T.cov u| ≤ 1 := by
  have : NeZero d := ⟨hu.1⟩
  have h : squared d u ≤ 1 :=
    expect_le univ_nonempty fun i _ => pow_le_one₀ (hu.2 i).1 (hu.2 i).2
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  linarith only [T.cov_le hu,h,sq_nonneg (plain d u)]

lemma linear_le {x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : |x| ≤ z) (hy : |y| ≤ z) :
    |a*x+b*y| ≤ (a+b)*z := by
  rw [add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hx ha
  rw [abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left hy hb

lemma estimate {x h c : ℝ} (hδ : 0 < δ) (hh : |h| ≤ c) (hx : |x-h| ≤ c*δ) :
    h^2 - 3*c^2*δ ≤ 2*h*x - h^2*(1+δ) := by
  have hp := mul_le_mul hh hx (abs_nonneg _) ((abs_nonneg _).trans hh)
  rw [←abs_mul] at hp
  have hg := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hh 2) hδ.le
  rw [sq_abs] at hg
  linarith only [hg,(neg_le_abs _).trans hp]

lemma Observe.project [NeZero m] (hu : Observe T δ z u) (hv : Observe T δ z v)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) :
    (a*T.cov u + b*T.cov v)^2 - 3*(a+b)^2*δ ≤
      a^2*(squared d u - plain d u^2 + δ) + b^2*(squared d v - plain d v^2 + δ)
      + 2*a*b*(T.rim v - plain d u*plain d v + 4*δ) := by
  let h := a*T.cov u + b*T.cov v
  let w := fun j => T.field d (z j)
  let x := fun j => centre u (z j)
  let y := fun j => centre v (z j)
  have hh : |h| ≤ a+b := by
    simpa only [mul_one] using linear_le ha hb (Gauge.cov_abs (T:=T) hu.validAt)
      (Gauge.cov_abs (T:=T) hv.validAt)
  have he : |a*(𝔼 i, w i*x i)+b*(𝔼 i, w i*y i)-h| ≤ (a+b)*δ := by
    unfold h
    rw [add_sub_add_comm,←mul_sub,←mul_sub]
    exact linear_le ha hb hu.grad hv.grad
  refine (estimate hδ hh he).trans ?_
  have hg := (gram w x y a b h).trans (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hu.norm (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hu.second (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left hv.second (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (hu.cross hv hδ ht) (by positivity)))
  linarith only [hg]

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- MulberryCone -/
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

namespace Mulberry
variable {C : Clash} {F G : Signal}

lemma cone {A B C : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2*a*b*C ≤ a^2*A+b^2*B) :
    C ≤ √A * √B := by
  have ht := h (√B) (√A) (sqrt_nonneg _) (sqrt_nonneg _)
  have hp : 0 < 2 * √B * √A := by positivity
  apply le_of_mul_le_mul_left _ hp
  refine ht.trans_eq ?_
  calc
    _ = 2 * (√B)^2 * (√A)^2 := by rw [sq_sqrt ha.le,sq_sqrt hb.le]; ring
    _ = _ := by ring

variable {T : Gauge} {u : Fin d → ℝ} {v : Fin n → ℝ}

def Gauge.diag (T : Gauge) (δ : ℝ) (u : Fin d → ℝ) :=
  squared d u - plain d u^2 - T.cov u^2 + 11*δ

lemma Gauge.diag_pos (T : Gauge) (hδ : 0 < δ) (hu : valid u) :
    0 < T.diag δ u := by
  unfold diag
  linarith only [T.cov_le hu,hδ]

def Gauge.fits (T : Gauge) (δ : ℝ) (u : Fin d → ℝ) (v : Fin n → ℝ) :=
  plain d u * plain n v + T.cov u * T.cov v ≤ T.rim v + √(T.diag δ u)*√(T.diag δ v)

lemma Observe.compatible [NeZero m] {z : Fin m → Fin d} {v : Fin d → ℝ}
    (hu : Observe T δ z u) (hv : Observe T δ z v)
    (hδ : 0 < δ) (ht : ∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) :
    T.fits δ u v := by
  unfold Gauge.fits
  rw [←sub_le_iff_le_add']
  apply cone (T.diag_pos hδ hu.validAt) (T.diag_pos hδ hv.validAt)
  intro a b ha hb
  unfold Gauge.diag
  linarith only [hu.project hv hδ ha hb ht,mul_nonneg (sq_nonneg (a-b)) hδ.le]

def Gauge.failure (T : Gauge) (δ : ℝ) : Clash := fun u v =>
  ¬(T.fits δ u v ∧ T.fits δ v u)

theorem Gauge.certain (T : Gauge) (hδ : 0 < δ) : T.scan.conclusive δ (T.failure δ) := by
  intro d m _ u v z hu hv hx hy ht
  have h := observe hδ hu hx
  have k := observe hδ hv hy
  exact not_not.mpr ⟨h.compatible k hδ ht,k.compatible h hδ (fun j => by rw [add_comm];exact ht j)⟩

theorem Gauge.extend {ρ : Law} (T : Gauge) (he : Engine ρ P r C) (hδ : 0 < δ) (hk : δ ≤ 0.1) :
    Engine ρ P r (either C (T.failure δ)) :=
  Scan.extend he (T.certain hδ) hδ hk

end Mulberry

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyLook -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

lemma gap_via {Z : Type} [Fintype Z] (x y z : Z → ℝ) :
    gap x y ≤ gap x z + gap y z := by
  unfold gap
  rw [←expect_add_distrib]
  exact expect_le_expect fun i _ => by
    simpa only [abs_sub_comm (z i) (y i)] using abs_sub_le (x i) (z i) (y i)

theorem via (x y z : Row d) : x.diff y ≤ x.diff z + y.diff z := by
  unfold Row.diff
  exact (add_le_add (add_le_add (gap_via x.u y.u z.u) (gap_via x.v y.v z.v))
    (gap_via x.w y.w z.w)).trans_eq (by ring)

lemma pair_gap {Z : Type} [Fintype Z] {f : Z → ℝ} (hf : ∀ i, |f i| ≤ K) (x y : Z → ℝ) :
    pairK f x - pairK f y ≤ K * gap x y := by
  unfold pairK gap
  rw [←expect_sub_distrib,mul_expect]
  refine expect_le_expect fun i _ => ?_
  rw [←mul_sub]
  exact (le_abs_self _).trans (by rw [abs_mul];gcongr;exact hf _)

lemma unit_entry (d : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) :
    Briar.mass d h b = pairK 1 (allRows d h b).u := by
  have ha := first_mean d h b 1
  simpa [gather,Heron.Pack.one,show ((1:ℝ)+1+1+1)/4=1 by norm_num,
    allRows,pairK,p1,value_const] using (show Briar.mass d h b =
        value d h b (fun i j k l => (gather d 1 i j k l).one) from by
      simp [gather,Heron.Pack.one,show ((1:ℝ)+1+1+1)/4=1 by norm_num,value_const]).trans ha

theorem row_gap (d : ℕ) (h : Nat.Coprime 3 Q) (b b' : (ZMod Q)ˣ) :
    Briar.mass d h b - Briar.mass d h b' ≤ gap (allRows d h b).u (allRows d h b').u := by
  rw [unit_entry,unit_entry d h b']
  simpa only [one_mul] using pair_gap (f := 1) (K := 1) (fun _ => by simp)
    (allRows d h b).u (allRows d h b').u

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyForm -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

structure Small (K : ℝ) (L : Form d) : Prop where
  first : ∀ i, |L.base + L.one i| ≤ K
  second : ∀ i, |L.two i| ≤ K
  third : ∀ i, |L.three i| ≤ K

theorem folded (L : Form d) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) :
    L.score h b (fullGrid d h) =
      pairK (fun i => L.base + L.one i) (allRows d h b).u +
      pairK L.two (allRows d h b).v + pairK L.three (allRows d h b).w := by
  rw [Form.score,unit_entry]
  simp only [allRows,pairK,Pi.one_apply,one_mul,add_mul,expect_add_distrib,mul_expect]

theorem Small.control {L : Form d} (hl : Small K L) (h : Nat.Coprime 3 Q)
    (b b' : (ZMod Q)ˣ) :
    L.score h b (fullGrid d h) - L.score h b' (fullGrid d h) ≤
      K * (allRows d h b).diff (allRows d h b') := by
  rw [folded,folded L h b',Row.diff,mul_add,mul_add]
  convert add_le_add (add_le_add
    (pair_gap hl.first (allRows d h b).u (allRows d h b').u)
    (pair_gap hl.second (allRows d h b).v (allRows d h b').v))
    (pair_gap hl.third (allRows d h b).w (allRows d h b').w) using 1
  ring

def CoversAll (h : Nat.Coprime 3 Q) (u : Fin d → ℝ) (L : Form d) :=
  ∀ b : (ZMod Q)ˣ, yield4 d h b u ≤ L.score h b (fullGrid d h)

lemma covers_active {L : Form d} {u : Fin d → ℝ} (hu : valid u) (ha : active u L) :
    CoversAll h u L := fun b => ha.cost hu.2 h b

def Fits (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (K : ℝ) (u : Fin d → ℝ) (c : ℝ) :=
  Briar.mass d h b ≤ c ∨ ∃ L : Form d, CoversAll h u L ∧ Small K L ∧
    L.score h b (fullGrid d h) ≤ c

theorem mass_move (hK : 1 ≤ K) (h : Nat.Coprime 3 Q) (b b' : (ZMod Q)ˣ) :
    Briar.mass d h b ≤ Briar.mass d h b' + K * (allRows d h b).diff (allRows d h b') := by
  rw [add_comm,←sub_le_iff_le_add]
  exact (row_gap _ _ _ _).trans (((allRows d h b).u_bound _).trans
    (le_mul_of_one_le_left (Row.diff_nn ..) hK))

theorem Fits.move (hK : 1 ≤ K) {u : Fin d → ℝ} (hu : valid u) (hc : Fits h b' K u c) :
    yield4 d h b u ≤ c + K * (allRows d h b).diff (allRows d h b') := by
  rcases hc with hc|⟨L,ha,hl,hc⟩
  · exact (Offer.blocked _ hu).trans ((mass_move hK h b b').trans (add_le_add hc le_rfl))
  exact (ha b).trans ((sub_le_iff_le_add'.mp (hl.control h b b')).trans
    (add_le_add hc le_rfl))

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyVoucher -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

def Voucher (d : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (B : Offer) (K c : ℝ) :=
  B.Ready d ∧ ∃ D e : ℝ, Briar.mass d h b ≤ D ∧ 0 ≤ e ∧
    (∀ u : Fin d → ℝ, fair u → Fits h b K u (D * B.value d u + e)) ∧
    D * B.quote d + e * 4.09754 ≤ c

variable {B : Offer} {v : J → Fin d → ℝ} {r₀ : J → ℝ}

theorem Voucher.cross [NeZero d] (hc : Voucher d h b' B K c) (hK : 1 ≤ K)
    (ha : Weave.At v r₀ B.labels) (b : (ZMod Q)ˣ) :
    (∑ i, yield4 d h b (v i)*r₀ i) ≤
      c + 4.09754*K * (allRows d h b).diff (allRows d h b') := by
  obtain ⟨hr,D,e,hD,he,hf,ht⟩ := hc
  let a := K * (allRows d h b).diff (allRows d h b')
  have hm := (Briar.mass_nn d h b').trans hD
  have hz : 0 ≤ a := mul_nonneg (zero_le_one.trans hK) (Row.diff_nn ..)
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left (hr.totals ha) hm)
    (mul_le_mul_of_nonneg_left ha.mass (add_nonneg he hz))).trans ?_)
  · rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [←mul_assoc,←add_mul,←add_assoc]
    rcases (ha.nn i).eq_or_lt with h₀|hp
    · rw [←h₀,mul_zero,mul_zero]
    have hv : valid (v i) := ⟨NeZero.ne _,ha.box i⟩
    apply mul_le_mul_of_nonneg_right _ hp.le
    by_cases hg : enforced d (v i)
    · have hu : fair (v i) := ⟨hv,ha.path i,ha.low i hp,hg⟩
      exact ((hf _ hu).move hK hv).trans
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hr.live hu) hm) le_rfl) le_rfl)
    exact (Offer.blocked _ hv).trans ((mass_move hK h b b').trans (add_le_add
      (hD.trans ((le_mul_of_one_le_right hm (hr.block hv hg)).trans
        (le_add_of_nonneg_right he))) le_rfl))
  unfold a
  linarith only [ht]

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyRoute -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

def chooseRow (h : Nat.Coprime 3 Q) (F : (ZMod Q)ˣ → ℝ) (R : ℝ) (z : Row d) :=
  Classical.choose (exists_min_image (univ : Finset (ZMod Q)ˣ)
    (fun b => F b + R * (allRows d h b).diff z) univ_nonempty)

theorem route (h : Nat.Coprime 3 Q) (F : (ZMod Q)ˣ → ℝ) (hR : 0 ≤ R)
    (z : Row d) (b : (ZMod Q)ˣ) :
    F (chooseRow h F R z) + R * (allRows d h b).diff (allRows d h (chooseRow h F R z)) ≤
    F b + 2*R * (allRows d h b).diff z := by
  have hm := (Classical.choose_spec (exists_min_image (univ : Finset (ZMod Q)ˣ)
    (fun x => F x + R * (allRows d h x).diff z) univ_nonempty)).2 b (mem_univ b)
  change F (chooseRow h F R z) + R * (allRows d h (chooseRow h F R z)).diff z ≤ _ at hm
  have ht := mul_le_mul_of_nonneg_left
    (via (allRows d h b) (allRows d h (chooseRow h F R z)) z) hR
  linarith only [hm,ht]

def papers (M : Finset Offer) (i : M × Bool) := i.1.val.labels i.2

theorem paper [NeZero d] (F : (ZMod Q)ˣ → ℝ) (z : Row d)
    (hK : 1 ≤ K) (M : Finset Offer)
    (hp : let x := chooseRow h F (4.09754*K) z
          ∃ B ∈ M, Voucher d h x B K (F x))
    (b : (ZMod Q)ˣ) (v : J → Fin d → ℝ) (r₀ : J → ℝ) (ha : Weave.At v r₀ (papers M)) :
    (∑ i, yield4 d h b (v i)*r₀ i) ≤ F b + 2*(4.09754*K) * (allRows d h b).diff z := by
  obtain ⟨B,hB,hc⟩ := hp
  have hh : Weave.At v r₀ B.labels :=
    ⟨ha.box,ha.path,ha.nn,ha.low,ha.mass,fun i => ha.paid (⟨B,hB⟩,i)⟩
  exact (hc.cross hK hh b).trans (route h F (by have := zero_le_one.trans hK; positivity) z b)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyLedger -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

theorem bundle_cost [NeZero d] (hK : 1 ≤ K) (F : (ZMod Q)ˣ → ℝ) (T : I → Row d)
    (M : I → Finset Offer) (ht : (𝔼 x, F x) ≤ A * (𝔼 x, Briar.mass d h x) + ε)
    (hi : ∃ f : (ZMod Q)ˣ → I, (𝔼 x, (allRows d h x).diff (T (f x))) ≤ δ)
    (hm : ∀ i, let x := chooseRow h F (4.09754*K) (T i)
          ∃ B ∈ M i, Voucher d h x B K (F x)) :
    Estimate h d (papers (univ.biUnion M)) A (ε + 2*(4.09754*K)*δ) 0 := by
  have hK' := zero_le_one.trans hK
  obtain ⟨f,hf⟩ := hi
  refine ⟨fun x => F x + 2*(4.09754*K) * (allRows d h x).diff (T (f x)),?_,?_⟩
  · rw [expect_add_distrib,←mul_expect,←add_assoc]
    exact add_le_add ht (mul_le_mul_of_nonneg_left hf (by positivity))
  intro x J _ v r₀ ha
  rw [zero_mul,add_zero]
  apply paper F (T (f x)) hK _ _ x v r₀ ha
  obtain ⟨B,hB,hc⟩ := hm (f x)
  exact ⟨B,mem_biUnion.mpr ⟨_,mem_univ _,hB⟩,hc⟩

structure Accounts where
  base : ℕ → ℕ
  nz : ∀ q, NeZero (base q)
  co : ∀ q, Nat.Coprime 3 (base q)
  shell : ∀ᶠ q in atTop, Arcade.Shell (rack q) (base q)
  price : ∀ q, (ZMod (base q))ˣ → ℝ

instance accountNonzero (M : Accounts) (q : ℕ) : NeZero (M.base q) := M.nz q

def Accounts.Valid (M : Accounts) (A ε K : ℝ) :=
  1 ≤ K ∧
  (∀ᶠ q in atTop, (𝔼 b, M.price q b) ≤
     A * (𝔼 b, Briar.mass q.factorial (M.co q) b) + ε) ∧
  ∀ x : ∀ q, (ZMod (M.base q))ˣ, ∃ S : Finset Offer, ∀ᶠ q in atTop,
    ∃ B ∈ S, Voucher q.factorial (M.co q) (x q) B K (M.price q (x q))

def UnitPlan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : Accounts) (K : ℝ), M.Valid A ε K

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyUnits -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

theorem UnitPlan.rates (hp : UnitPlan A) : Rates A := by
  intro ε hε
  obtain ⟨M,K,hK,hc,ha⟩ := hp _ (half_pos hε)
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  let δ := ε / 2 / (2*(4.09754*K))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ε/2 + 2*(4.09754*K)*δ = ε := by unfold δ; field_simp; ring
  obtain ⟨I,hI,T,hT⟩ := Linnik2.Hazel.menu hδ
  let b := fun (i : I) (q : ℕ) =>
    chooseRow (M.co q) (M.price q) (4.09754*K) (T i q.factorial)
  choose S hS using fun i => ha (b i)
  refine ⟨0,le_rfl,_,inferInstanceAs (Fintype ((univ.biUnion S) × Bool)),
    papers (univ.biUnion S),?_⟩
  filter_upwards [hc,M.shell,eventually_all.mpr hS] with q hm hs hk
  refine ⟨M.base q,M.nz q,hs,?_⟩
  rw [←he]
  exact bundle_cost hK (M.price q) (fun i => T i q.factorial) S hm
    (hT (Weave.wide hs) (M.co q)) hk

theorem UnitPlan.frozen (h : UnitPlan A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  exact h.rates.frozen ha hA

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyLimited -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

namespace Limited
open Heron

variable {x y a z : ℝ} {u : Fin d → ℝ} {V : ℝ}

lemma mul (hx : |x| ≤ a) (hy : |y| ≤ z) : |x*y| ≤ a*z := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma pos (a : ℝ) (h : 0 ≤ a := by norm_num) : |a| ≤ a := (abs_of_nonneg h).le

lemma plus (hx : |x| ≤ a) (hy : |y| ≤ z) : |x+y| ≤ a+z :=
  (abs_add_le _ _).trans (add_le_add hx hy)

lemma minus (hx : |x| ≤ a) (hy : |y| ≤ z) : |x-y| ≤ a+z :=
  (abs_sub _ _).trans (add_le_add hx hy)

lemma pw (hx : |x| ≤ 1) (n : ℕ) : |x^n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hx

lemma unit (hu : valid u) (i) : |u i| ≤ 1 := by
  rw [abs_of_nonneg (hu.2 i).1]
  exact (hu.2 i).2

lemma const (ha : |a| ≤ 1) (hV : |V| ≤ 1) (hx : |x| ≤ 1) : |Petal.constant a V x| ≤ 4 :=
  (plus (plus (pw ha 4) (pw hV 2)) (mul (mul (pos 2) (pw hx 2)) hV)).trans (by norm_num)

lemma step (ha : |a| ≤ 1) (hV : |V| ≤ 1) (hx : |x| ≤ 1) : |Petal.entry a V x| ≤ 6 :=
  (minus (minus (pw ha 3) (pw hx 3)) (mul (minus ha hx) (plus hV (pw hx 2)))).trans
    (by norm_num)

lemma curve (hu : valid u) (ha : |a| ≤ 1) (hV : |V| ≤ 1) (hx : |x| ≤ 1) (i) :
    |Briar.residual d (a-x) (V+x^2) u i| ≤ 11 := by
  unfold Briar.residual
  rw [sq (u i - (a-x))]
  have he := minus (unit hu i) (minus ha hx)
  exact (minus (mul he he) (plus hV (pw hx 2))).trans (by norm_num)

end Limited

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyStems -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

namespace Limited
open Heron
variable {a x V : ℝ} {u : Fin d → ℝ}

theorem small4 (hu : valid u) (ha : |a| ≤ 1) (hV : |V| ≤ 1) (hx : |x| ≤ 1) :
    Small 200 (stencil4 u a V x) := by
  have hf (i) : |Briar.displaced d a u i| ≤ 1+1 := minus (unit hu i) ha
  have hg (i) : |Briar.residual d 0 (V+a^2) u i| ≤ 1+(1+1) := by
    unfold Briar.residual
    rw [sub_zero]
    exact minus (pw (unit hu i) 2) (plus hV (pw ha 2))
  have he := curve hu ha hV hx
  constructor
  · intro i
    exact (plus (const ha hV hx) (plus (mul (mul (pos 4) (step ha hV hx)) (hf i))
      (mul (mul (pos 2) (plus hV (pw hx 2))) (hg i)))).trans (by norm_num)
  · intro i
    exact (plus (mul (mul (pos 6) (minus (pw ha 2) (pw hx 2))) (mul (hf i.1) (hf i.2)))
      (mul (pos 1) (mul (he i.1) (he i.2)))).trans (by norm_num)
  intro i
  exact (mul (mul (pos 4) (minus ha hx)) (mul (mul (hf i.1.1) (hf i.1.2)) (hf i.2))).trans
    (by norm_num)

theorem small3 (hu : valid u) (ha : |a| ≤ 1) : Small 200 (stencil3 u a) := by
  have hf (i) : |Briar.displaced d a u i| ≤ 1+1 := minus (unit hu i) ha
  constructor <;> intro i <;> simp only [stencil3,Briar.form,zero_mul,add_zero,one_mul]
  · exact (plus (pw ha 3) (mul (mul (pos 3) (pw ha 2)) (hf i))).trans (by norm_num)
  · exact (mul (mul (pos 3) ha) (mul (hf i.1) (hf i.2))).trans (by norm_num)
  exact (mul (mul (hf i.1.1) (hf i.1.2)) (hf i.2)).trans (by norm_num)

theorem smallC (hu : valid u) (ha : |a| ≤ 1) : Small 200 (stencilC u a) := by
  have hf (i) : |Briar.displaced d a u i| ≤ 1+1 := minus (unit hu i) ha
  have hh := minus (pos 1) (mul (pos 3) ha)
  constructor <;> intro i <;> simp only [stencilC,Briar.form,zero_mul,add_zero]
  · rw [sq (1-3*a)]
    exact (plus (plus (minus ha (mul (pos 3) (pw ha 2))) (mul (pos 3) (pw ha 3)))
      (mul (mul hh hh) (hf i))).trans (by norm_num)
  · exact (mul (minus (mul (pos 9) ha) (pos 3)) (mul (hf i.1) (hf i.2))).trans (by norm_num)
  exact (mul (pos 3) (mul (mul (hf i.1.1) (hf i.1.2)) (hf i.2))).trans (by norm_num)

end Limited

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyMix -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

variable {M : Finset Label} {v : J → Fin d → ℝ} {r₀ : J → ℝ}

def posts (M : Finset Label) (i : M) := i.val

def Mix (d : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (M : Finset Label) (K c : ℝ) :=
  ∀ {J : Type} [Fintype J] (v : J → Fin d → ℝ) (r₀ : J → ℝ),
    Weave.At v r₀ (posts M) → ∃ T : J → ℝ, (∑ j, T j*r₀ j) ≤ c ∧
      (∀ j, valid (v j) → 0 ≤ T j) ∧ (∀ j, fair (v j) → Fits h b K (v j) (T j))

theorem blend {L : I → Label} (hl : ∀ i, L i ∈ M) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : (∑ i, a i * (L i).price) ≤ c)
    (hp : ∀ u : Fin d → ℝ, valid u → 0 ≤ ∑ i, a i * (L i).test d u)
    (hf : ∀ u : Fin d → ℝ, fair u → Fits h b K u (∑ i, a i * (L i).test d u)) :
    Mix d h b M K c := by
  intro J _ v r₀ hv
  refine ⟨fun j => ∑ i, a i * (L i).test d (v j),?_,fun j => hp _,fun j => hf _⟩
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  exact le_trans (sum_le_sum fun i _ => by
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hv.paid ⟨L i,hl i⟩) (ha i)) hc

def fence (hδ : 0 < δ) : Label :=
  limits.add volume hδ

theorem cover_fee (hδ : 0 < δ) (ha : Weave.At v r₀ (posts M)) (hh : fence hδ ∈ M) :
    (∑ i, limits.fee d (v i) * r₀ i) ≤ δ * 4.09754 := by
  have hp := ha.paid ⟨_,hh⟩
  change (∑ i, ((1:ℝ) + limits.fee d (v i) / δ)*r₀ i) ≤ 4.09754 at hp
  rw [mul_comm,←div_le_iff₀ hδ,sum_div]
  refine le_trans (sum_le_sum fun i _ => ?_) hp
  rw [←div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (ha.nn i)

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyMatch -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

variable {M M' : Finset Label} {v : J → Fin d → ℝ} {r₀ : J → ℝ}

theorem shrink (ha : Weave.At v r₀ (posts M)) (hs : M' ⊆ M) :
    Weave.At v r₀ (posts M') :=
  ⟨ha.box,ha.path,ha.nn,ha.low,ha.mass,fun i => ha.paid ⟨i.val,hs i.property⟩⟩

theorem Mix.cross [NeZero d] (hc : Mix d h b' M' K c) (hK : 1 ≤ K)
    (ha : Weave.At v r₀ (posts M)) (hs : M' ⊆ M) (hδ : 0 < δ) (hf : fence hδ ∈ M)
    (b : (ZMod Q)ˣ) :
    (∑ i, yield4 d h b (v i)*r₀ i) ≤
      c + 4.09754*K * (allRows d h b).diff (allRows d h b') +
      δ*4.09754 * Briar.mass d h b := by
  obtain ⟨T,ht,hn,hc⟩ := hc v r₀ (shrink ha hs)
  have hm := Briar.mass_nn d h b
  have hz := mul_nonneg (zero_le_one.trans hK) ((allRows d h b).diff_nn (allRows d h b'))
  rw [mul_comm (δ*4.09754),mul_assoc 4.09754 K,mul_comm (4.09754:ℝ)]
  refine le_trans ?_ (add_le_add (add_le_add ht (mul_le_mul_of_nonneg_left ha.mass hz))
    (mul_le_mul_of_nonneg_left (cover_fee hδ ha hf) hm))
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←add_mul,←mul_assoc,←add_mul]
  rcases (ha.nn i).eq_or_lt with h₀|hp
  · rw [←h₀,mul_zero,mul_zero]
  have hv : valid (v i) := ⟨NeZero.ne _,ha.box i⟩
  apply mul_le_mul_of_nonneg_right _ hp.le
  by_cases he : enforced d (v i)
  · have hu : fair (v i) := ⟨hv,ha.path i,ha.low i hp,he⟩
    exact ((hc i hu).move hK hv).trans (le_add_of_nonneg_right (mul_nonneg hm (limits.nn _)))
  exact (Offer.blocked _ hv).trans (le_add_of_nonneg_of_le (add_nonneg (hn _ hv) hz)
    (le_mul_of_one_le_right hm (limits.paid _ he)))

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyBlends -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

def joined (M : I → Finset Label) (hδ : 0 < δ) := insert (fence hδ) (univ.biUnion M)

theorem blend_cost [NeZero d] (hK : 1 ≤ K) (F : (ZMod Q)ˣ → ℝ) (T : I → Row d)
    (M : I → Finset Label) (ht : (𝔼 x, F x) ≤ A * (𝔼 x, Briar.mass d h x) + ε)
    (hi : ∃ f : (ZMod Q)ˣ → I, (𝔼 x, (allRows d h x).diff (T (f x))) ≤ η)
    (hm : ∀ i, let x := chooseRow h F (4.09754*K) (T i)
          Mix d h x (M i) K (F x)) (hδ : 0 < δ) :
    Estimate h d (posts (joined M hδ)) (A + δ*4.09754) (ε + 2*(4.09754*K)*η) 0 := by
  have hK' := zero_le_one.trans hK
  obtain ⟨f,hf⟩ := hi
  refine ⟨fun x => F x + 2*(4.09754*K) * (allRows d h x).diff (T (f x)) +
      δ*4.09754*Briar.mass d h x,?_,?_⟩
  · rw [expect_add_distrib,expect_add_distrib,←mul_expect,←mul_expect]
    exact le_trans (add_le_add (add_le_add ht (mul_le_mul_of_nonneg_left hf
      (show 0 ≤ 2*(4.09754*K) by positivity))) le_rfl) (by apply le_of_eq; ring)
  intro x J _ v r₀ ha
  rw [zero_mul,add_zero]
  have hs : M (f x) ⊆ joined M hδ := by
    intro B hB
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,mem_univ _,hB⟩)
  have hb := Mix.cross (@hm (f x)) hK ha hs hδ (mem_insert_self ..) x
  exact hb.trans (add_le_add (route h F (by positivity) (T (f x)) x) le_rfl)

def Accounts.Varied (M : Accounts) (A ε K : ℝ) :=
  1 ≤ K ∧
  (∀ᶠ q in atTop, (𝔼 b, M.price q b) ≤
     A * (𝔼 b, Briar.mass q.factorial (M.co q) b) + ε) ∧
  ∀ x : ∀ q, (ZMod (M.base q))ˣ, ∃ S : Finset Label, ∀ᶠ q in atTop,
    Mix q.factorial (M.co q) (x q) S K (M.price q (x q))

def MixedPlan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : Accounts) (K : ℝ), M.Varied A ε K

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyMixed -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}
theorem MixedPlan.rates (hp : MixedPlan A) (ht : 0 < t) : Rates (A + t*4.09754) := by
  intro ε hε
  obtain ⟨M,K,hK,hc,ha⟩ := hp _ (half_pos hε)
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  let δ := ε / 2 / (2*(4.09754*K))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ε/2 + 2*(4.09754*K)*δ = ε := by unfold δ; field_simp; ring
  obtain ⟨I,hI,T,hT⟩ := Linnik2.Hazel.menu hδ
  let b := fun (i : I) (q : ℕ) =>
    chooseRow (M.co q) (M.price q) (4.09754*K) (T i q.factorial)
  choose S hS using fun i => ha (b i)
  refine ⟨0,le_rfl,_,inferInstanceAs (Fintype (↥(joined S ht))),
    posts (joined S ht),?_⟩
  filter_upwards [hc,M.shell,eventually_all.mpr hS] with q hm hs hk
  refine ⟨M.base q,M.nz q,hs,?_⟩
  rw [←he]
  exact blend_cost hK (M.price q) (fun i => T i q.factorial) S hm
    (hT (Weave.wide hs) (M.co q)) hk ht

theorem MixedPlan.frozen (h : MixedPlan A) (ha : 0 ≤ A) (hA : A < 7/8) :
(
by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let R := fun N h : ℕ => ∑ p ∈ Finset.Icc 1 (N-h), w p * w (p+h)
    let twin := fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1
    let singular := fun h : ℕ => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ h.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2)
    let h := fun d : ℕ × ℕ => (d.1-d.2)+(d.2-d.1)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Nat.log 2 N / 20
      let D := ((Finset.Icc 1 L).powersetCard 2).image (fun J => ∑ j ∈ J, (2 : ℕ)^j)
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 ≠ 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 < t ∧ A+t*4.09754 < 7/8 := ⟨(7/8-A)/5,by linarith,by linarith⟩
  exact (h.rates ht).frozen (by positivity) he

end
end Linnik2.Finch.Gannet.Canopy

end

/- CanopyPool -/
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

open Weave Briar Arcade Linnik2.Hazel
variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q}
variable {b b' : (ZMod Q)ˣ} {K R A : ℝ}

-- Admit arbitrary sets of high cells in the master half-space. The opposing
-- cells can include every profile separated from all the chosen high cells.
def acrossAll (F : Signal) (C : Clash) : Signal := fun d v =>
  ∀ u : Fin d → ℝ, valid u → F d u → C u v

def topSet (H : Signal) (P : Program) (r : ℝ) : Signal := fun d u =>
  fair u ∧ r ≤ P d u ∧ H d u

lemma nonneg_light {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (p q : Prop) :
    0 ≤ (1-z)*(if p then (1:ℝ) else 0) + z*(if q then (1:ℝ) else 0) := add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (by split <;> norm_num))
    (mul_nonneg hz.1 (by split <;> norm_num))

variable {ρ} {F G : Signal} {C : Clash}

def Engine.lightLabel (he : Engine ρ P r C) (hf : Strong F P r) (hg : same F G C) :
    Label :=
  ⟨light ρ F G,2.2043,by norm_num,he.paid hf hg,by
    intro d X _ _ y
    exact nonneg_light (selected_mem (d:=d) ρ y) _ _⟩

structure Tool where
  tag : Label
  safe : ∀ {d} (v : Fin d → ℝ), valid v → 0 ≤ tag.test d v

def Engine.choose (he : Engine ρ P r C) (H : Signal) : Tool :=
  ⟨he.lightLabel (F:=topSet H P r) (G:=acrossAll (topSet H P r) C)
    (fun _ _ h => h.2.1) (fun u _ hu _ hf hg => hg u hu hf),
    fun _ hv => nonneg_light (hv.select ρ) _ _⟩

def taxTool (τ : Law) : Tool :=
  ⟨oak τ,by
    intro d v hv
    obtain ⟨hz,hz'⟩ := hv.select τ
    change 0 ≤ trimmed τ d v
    unfold Blue.trimmed
    nlinarith only [hz,hz']⟩

def lump : Tool := ⟨volume,fun _ _ => zero_le_one⟩

theorem pool {M : Finset Label} {L : I → Tool} (hl : ∀ i, (L i).tag ∈ M)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : (∑ i, a i * (L i).tag.price) ≤ c)
    (hf : ∀ u : Fin d → ℝ, fair u → Fits h b K u (∑ i, a i * (L i).tag.test d u)) :
    Mix d h b M K c :=
  blend (L:=fun i => (L i).tag) hl a ha hc
    (fun u hu => sum_nonneg fun i _ => mul_nonneg (ha i) ((L i).safe u hu)) hf

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraStage -/
section
namespace Linnik2.Finch.Gannet.Katsura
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

-- Each summand of the high part must occur in the low part, and must
-- clash with every summand of the low part, including itself.
structure Stage (C : I → J → Lane) (D i : ℕ)
    (p q : ℕ → ZMod N → ℝ) : Prop where
  fee : Fare (p i) (Fennel.charge i)
  price : Fare (q i) (Fennel.charge i)
  high : Level D (p i)
  low : Level D (q i)
  bound : ∀ x, p i x ∈ Set.Icc (0:ℝ) 1
  safe : ∀ x, (q i) x ∈ Set.Icc (0:ℝ) 1
  parts : ∃ (u : I → ℕ → ZMod N → ℝ) (v : J → ℕ → ZMod N → ℝ) (e : I → J),
    (∀ x, Sym (u x i)) ∧ (∀ y, Sym (v y i)) ∧ (p i = ∑ x, u x i) ∧
    (q i = ∑ y, v y i) ∧ (∀ x, v (e x) = u x) ∧ ∀ x y, clash (C x y) D i (u x) (v y)

lemma small_sum (he : 0 ≤ ε) :
    (Fintype.card I:ℝ)*Fintype.card I*(ε/units I (I ⊕ J)) ≤ ε ∧
    (Fintype.card I:ℝ)*Fintype.card J*(ε/units I (I ⊕ J)) ≤ ε := by
  have hx : 0 ≤ (Fintype.card I:ℝ)*Fintype.card I := by positivity
  have hy : 0 ≤ (Fintype.card I:ℝ)*Fintype.card J := by positivity
  have h : 0 ≤ ε/units I (I ⊕ J) := div_nonneg he (zero_le_one.trans (units_ge ..))
  have eq := mul_div_cancel₀ ε (zero_lt_one.trans_le (units_ge I (I ⊕ J))).ne'
  constructor <;> refine le_trans (mul_le_mul_of_nonneg_right ?_ h) eq.le <;>
    simp only [units,Fintype.card_sum,Nat.cast_add,mul_add] <;> linarith

variable [NeZero (span d₀ N)]

lemma plain_cross (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : clash L D i p q') (hz : L.read d₀ k b₀ D i z a b) :
    |pair z (act (p i) f * act (q' i) f)| ≤ ε := by
  rcases hp with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact Lane.control ht hf hp hq hz
  rw [mul_comm]
  exact Lane.control ht hf hq hp hz

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraCross -/
section
namespace Linnik2.Finch.Gannet.Katsura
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

variable [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)]

variable (ht : Budget i R a b δ (ε/units I (I ⊕ J))) (hf : Near d₀ k b₀ R δ f)
    (hp : Stage C D i p q') (hz : ∀ x y, (C x y).read d₀ k b₀ D i z a b) (he : 0 ≤ ε)
include ht hf hp hz he

omit [NeZero D] [NeZero (span D N)] in
lemma Stage.square : |pair z (act (p i) f * act (p i) f)| ≤ ε := by
  obtain ⟨u,v,e,hu,_,heq,_,hi,hc⟩ := hp.parts
  rw [heq,act_sum _ hu,Finset.sum_mul]
  simp_rw [Finset.mul_sum,pair_sum]
  refine le_trans (arr_sum fun x y => ?_) (small_sum (I:=I) (J:=J) he).1
  rw [←hi y]
  exact plain_cross ht hf (hc x (e y)) (hz x (e y))

lemma Stage.wavePart : |pair z (act (p i) f * act (wave ρ D N) (act (p i) f))| ≤ ε := by
  obtain ⟨u,v,e,hu,_,heq,_,hi,hc⟩ := hp.parts
  let A := linear ((law_level ρ D N).even)
  rw [heq,act_sum _ hu]
  change |pair z ((∑ x, act (u x i) f) * A (∑ x, act (u x i) f))| ≤ _
  rw [map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum,pair_sum]
  refine le_trans (arr_sum fun x y => ?_) (small_sum (I:=I) (J:=J) he).1
  rw [←hi y]
  exact clash.pairing ρ ht hf (hc x (e y)) (hz x (e y))

lemma Stage.mixed : |pair z (act (p i) f * act (wave ρ D N) (act (q' i) f))| ≤ ε := by
  obtain ⟨u,v,_,hu,hv,heq,hh,_,hc⟩ := hp.parts
  let A := linear ((law_level ρ D N).even)
  rw [heq,hh,act_sum _ hu,act_sum _ hv]
  change |pair z ((∑ x, act (u x i) f) * A (∑ y, act (v y i) f))| ≤ _
  rw [map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum,pair_sum]
  exact (arr_sum fun x y => clash.pairing ρ ht hf (hc x y) (hz x y)).trans
    (small_sum (I:=I) (J:=J) he).2

lemma Stage.cross :
    |pair z (act (p i) f * act (wave ρ D N) (act (q' i) f - act (p i) f))| ≤ 2*ε := by
  have hs (a b : ZMod N → ℝ) :
      act (wave ρ D N) (a-b) = act (wave ρ D N) a - act (wave ρ D N) b :=
    map_sub (linear ((law_level ρ D N).even)) _ _
  rw [hs,mul_sub,pair_symm,pair_sub,pair_symm _ z,pair_symm _ z,two_mul]
  exact (abs_sub _ _).trans (add_le_add (Stage.mixed ρ ht hf hp hz he)
    (Stage.wavePart ρ ht hf hp hz he))

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraReport -/
section
namespace Linnik2.Finch.Gannet.Katsura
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
section
variable [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)]

theorem Stage.report (hx₀ : Budget i R a b δ (ε/units I (I ⊕ J))) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R δ f) (hp : Stage C D i p q')
    (hr : L.review d₀ k b₀ D i P Y Ω W a b)
    (hr₁ : ∀ x y, (C x y).review d₀ k b₀ D i P Y Ω W a b) (he : 0 ≤ ε) :
    Report P Ω W (act (p i) f) (act (q' i) f - act (p i) f)
      (act (wave ρ D N) (act (q' i) f - act (p i) f)) f ε := by
  have hread : ∀ x y, (C x y).read d₀ k b₀ D i (Y-Ω) a b := by
    intro x y
    let : Chosen (C x y).credit := (C x y).use
    exact (hr₁ x y).read
  let : Chosen L.credit := L.use
  have ht := enlarge hx₀ he
  have h := hf.act hp.high.even hp.fee (charge_pos i) ht.rad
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
    (le_of_abs_le (Stage.square hx₀ hf hp hread he))
    (le_of_abs_le (Stage.cross ρ hx₀ hf hp hread he)) (ht.law_twin ρ (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he',
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end

variable {M₀ : ℕ} [NeZero M₀]

theorem Stage.settle [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
    (he₀ : 0 < ε) (he : ε ≤ 1) (hd : √(δ*7) ≤ ε)
    (hb : Budget i R a b η (ε/units I (I ⊕ J))) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R η f) (hp : Stage C D i p q')
    (hh : Area D M₀ P Ω W f z δ ε)
    (hr : Prepared L d₀ k b₀ D i P Y Ω W a b)
    (hr₁ : ∀ x y, Prepared (C x y) d₀ k b₀ D i P Y Ω W a b)
    (hl : Listens M₀ P Ω z (act (lBlend ρ D (p i) (q' i)) f) ε) :
    Enough M₀ W f (lJoint ρ D (p i) (q' i)) 2.2043 (21*ε) := by
  refine partial_trace (hp.high.lJoint ρ hp.low) hh.hw hh.hn hh.inv hh.wpos ?_
  intro S
  have hv : Invariant (wheel D) (arrayPaint S : ZMod N → ℝ) :=
    inv_widen hh.hw fun _ _ => sum_congr rfl (fun l _ => paint_inv l (hh.hw.trans hh.hn) _ _)
  have hc : (arrayPaint S : ZMod N → ℝ) ∈ Cube (ZMod N) 1 := by
    refine Model.cube.mpr fun x => ?_
    rcases arrayPaint_values S x with hx|hx <;> simp [hx]
  have ht := Stage.report ρ hb hb₀ hf hp (hr _ hc hv (array_nn S))
    (fun x y => hr₁ x y _ hc hv (array_nn S)) he₀.le
  exact law_charge_trace ρ hp.high hp.low hp.bound hp.safe (inv_times hv hh.inv)
    (fun x => mul_nonneg (array_nn _ _) (hh.wpos x)) ht
    (fun x => mul_nonneg (array_nn _ _) (hh.opos x)) (hh.cap S) (hh.value S)
    (hl S) (hh.close S) (hh.energy S) he hd

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraBooth -/
section
namespace Linnik2.Finch.Gannet.Katsura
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

structure Booth (C : I → J → Lane) where
  top : Base
  layer : Base
  late : ∀ᶠ i in atTop, ∀ D [NeZero D] N [NeZero N],
    Stage C D i (top D N) (layer D N)

variable (B : Booth C)

def Booth.ready (i : ℕ) :=
  ∀ D [NeZero D] N [NeZero N], Stage C D i (B.top D N) (B.layer D N)

def probe (i D : ℕ) : FieldAt :=
  fun x => lBlend ρ D (B.top D x.modulus i) (B.layer D x.modulus i)

def meter (i D : ℕ) : FieldAt :=
  fun x => lJoint ρ D (B.top D x.modulus i) (B.layer D x.modulus i)

theorem stable [NeZero D] (h : Family 𝒱 k V₀) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hp : B.ready i) :
    StableBound 𝒱 k (fun x => act (probe ρ B i D x) (V₀ x)) := by
  apply Family.stable
  refine h.act (b:=Fennel.charge i + 1*(Fennel.charge i + Fennel.charge i)) ?_ ?_
  · filter_upwards [(o.span (NeZero.pos D)).filter_mono hv] with x hx
    let : NeZero (span D x.modulus) := ⟨hx.ne'⟩
    have ht := hp D x.modulus
    exact ⟨(ht.high.lBlend ρ ht.low).even,
      lBlend_pay ρ ht.fee ht.price⟩
  linarith only [charge_min i]

theorem armed [NeZero M₀] (hv : (𝒱 : Filter Sample) ≤ o₀.models)
    (hk : Depth k) (h : Family 𝒱 (k+1) V₀)
    (hp : B.ready i) (hw : M₀ ∣ wheel r₀.factorial)
    (hη : 0 < η) :
    ∀ᶠ x in 𝒱, Listens M₀ (primeField x) (liveWeight x) (totalResidue x)
      (act (probe ρ B i r₀.factorial x) (V₀ x)) η :=
  read_portion hv (o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)) hw
    (stable ρ B h hv hp) hη

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraLimit -/
section
namespace Linnik2.Finch.Gannet.Katsura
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

variable (B : Booth C)

theorem many_limit (L : Lane) [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ j in ℱ, ∀ᶠ i : ℕ in atTop, ∀ᶠ r₀ : ℕ in atTop,
    ∀ M₀ [NeZero M₀], M₀ ∣ wheel r₀.factorial →
    ∀ᶠ x in 𝒱, Enough M₀ (fixedWeight r₀ x) (A₁ j x)
      (meter ρ B i r₀.factorial x) 2.2043 (21*η) := by
  obtain ⟨net⟩ := Acorn.choose_net
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) hη
  filter_upwards [coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends g₀).eventually (trained ..)] with j hj hc hj'
  have hf := of_trained hj' hv
  obtain ⟨r₁,b₀,hb₀,R,hR,hr⟩ := hf.exists
  have h₁ := Nat.factorial_pos r₁
  obtain ⟨a,ha,ht⟩ := budget hR (div_pos hη (zero_lt_one.trans_le (units_ge I (I ⊕ J))))
  filter_upwards [B.late,L.prep net o₀ h₁ hk b₀ ha,together fun x y =>
    (C x y).prep net o₀ h₁ hk b₀ ha]
    with i hp hi hj'
  obtain ⟨b,τ,hb⟩ := ht i
  filter_upwards [hi b hb.second,together fun x y => hj' x y b hb.second,hj] with r₀ hr₀ hr₁ hs₀
  intro M₀ _ hw
  filter_upwards [hr₀.filter_mono hv,(together hr₁).filter_mono hv,area hv hw hη hc hs₀,
    armed ρ B hv hk hf hp hw hη,hr τ hb.rad,
    (o₀.span h₁).filter_mono hv,(o₀.span (Nat.factorial_pos r₀)).filter_mono hv]
    with x hx hy hA hB hC hx₁ hx₂
  let : NeZero (span r₁.factorial x.modulus) := ⟨hx₁.ne'⟩
  let : NeZero (span r₀.factorial x.modulus) := ⟨hx₂.ne'⟩
  exact Stage.settle ρ (M₀:=M₀) (P:=primeField x) (Ω:=liveWeight x) (Y:=wide net x) (W:=fixedWeight r₀ x)
    (z:=totalResidue x) (f:=A₁ j x) (D:=r₀.factorial) (d₀:=r₁.factorial) (k:=k+1) (b₀:=b₀)
    (N:=x.modulus) hη hη' hd hb hb₀ hC (hp r₀.factorial x.modulus) hA hx hy hB

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraCut -/
section
namespace Linnik2.Finch.Gannet.Katsura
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

variable {H₀ H₁ : Finset (Finset I)} {U : I → Tray}
variable {M : I → Lane}

lemma attachCut (S : Finset (Finset I)) (U : I → Tray) (D N i : ℕ) :
    cut U S D N i = ∑ s : ↥S, item U s.val D N i := by
  simp only [cut,Finset.sum_apply]
  exact (Finset.sum_attach S (fun s => item U s D N i)).symm

def panel {C : ↥H₀ → ↥H₁ → Lane}
    (h : ∀ j, Soft (U j)) (hs : H₀ ⊆ H₁)
    (hc : ∀ x y, screen (C x y) (item U x.val) (item U y.val)) :
    Booth C where
  top := lift (cut U H₀)
  layer := lift (cut U H₁)
  late := by
    filter_upwards [(cut_soft h H₀).late,(cut_soft h H₁).late,
      eventually_all.mpr fun x : ↥H₀ => (item_soft h x.val).late,
      eventually_all.mpr fun y : ↥H₁ => (item_soft h y.val).late] with i ha hb hx hy
    intro D _ N _
    obtain ⟨ha,ha'⟩ := ha.now (D:=D) (N:=N)
    obtain ⟨hb,hb'⟩ := hb.now (D:=D) (N:=N)
    refine ⟨ha',hb',ha,hb,(cut_soft h _).unit D N i,(cut_soft h _).unit D N i,?_⟩
    exact ⟨fun x => item U x.val D N,fun y => item U y.val D N,
      fun x => ⟨x.val,hs x.property⟩,
      fun x => (hx x).now.1.even, fun y => (hy y).now.1.even,
      attachCut _ _ _ _ _,attachCut _ _ _ _ _,fun _ => rfl,fun x y =>
        (hc x y).clash_at (item_soft h _) (item_soft h _) (hx x) (hy y)⟩

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraTeam -/
section
namespace Linnik2.Finch.Gannet.Katsura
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

open Canopy (Gates opens)
variable {M : I → Lane} {A B : I → ℝ} (U : Team M A B μ) (h : Gates I)

def lowSets : Finset (Finset (I ⊕ I)) :=
  univ.filter fun T => ∃ S ∈ h.low, S.image Sum.inr ⊆ T

def highSets : Finset (Finset (I ⊕ I)) :=
  (lowSets h).filter fun T => ∃ S ∈ h.high, S.image Sum.inl ⊆ T

lemma member (x : ↥(highSets h)) (y : ↥(lowSets h)) :
    ∃ j : I, Sum.inl j ∈ x.val ∧ Sum.inr j ∈ y.val := by
  obtain ⟨S,hS,hx⟩ := (mem_filter.mp x.property).2
  obtain ⟨T,hT,hy⟩ := (mem_filter.mp y.property).2
  obtain ⟨j,hu,hv⟩ := h.meet S hS T hT
  exact ⟨j,hx (mem_image_of_mem _ hu),hy (mem_image_of_mem _ hv)⟩

def pick (x : ↥(highSets h)) (y : ↥(lowSets h)) := (member h x y).choose

def cards := Sum.elim U.up U.down

omit [Fintype I] in
lemma soft_cards (j : I ⊕ I) : Soft (cards U j) := by
  cases j with
  | inl i => exact U.strong i
  | inr i => exact U.weak i

def layout : Booth (fun x y => M (pick h x y)) := by
  apply panel (soft_cards U) (filter_subset _ _)
  intro x y
  obtain ⟨ha,hb⟩ := (member h x y).choose_spec
  exact (U.cross (pick h x y)).down (item_below (soft_cards U) ha)
    (item_below (soft_cards U) hb)

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraEarn -/
section
namespace Linnik2.Finch.Gannet.Katsura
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

open Canopy (Gates opens)
variable {M : I → Lane} {A B : I → ℝ} (U : Team M A B μ) (h : Gates I)

def award (ρ : Pine.Law) (M : I → Lane) (A B : I → ℝ) (h : Gates I) (D : ℕ) (x : ZMod N) :=
  (1-wave ρ D N x)*(if Canopy.opens h.high A (fun j => (M j).glow D x) ∧
    Canopy.opens h.low B (fun j => (M j).glow D x) then (1:ℝ) else 0) +
  wave ρ D N x*(if Canopy.opens h.low B (fun j => (M j).glow D x) then (1:ℝ) else 0)

lemma paid [NeZero D] (hμ : 0 ≤ μ)
    (he : (Fintype.card (I ⊕ I):ℝ)*μ ≤ ε) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-ε) * award ρ M A B h D x ≤ lJoint ρ D
      ((layout U h).top D N i) ((layout U h).layer D N i) x := by
  have hw : wave ρ D N x ∈ Set.Icc (0:ℝ) 1 := wave_unit ρ x
  have hu := fun j => (soft_cards U j).unit D N i x
  unfold award lJoint
  rw [mul_add,mul_left_comm (1-ε),mul_left_comm (1-ε)]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hw.2)
    apply back_gate ((cut_soft (soft_cards U) (highSets h)).unit D N i x)
    rintro ⟨⟨S,hS,ha⟩,⟨T,hT,hb⟩⟩
    rw [cut_at]
    refine le_trans (nearly (S:=S.image Sum.inl ∪ T.image Sum.inr) hu hμ ?_ ?_) he
    · intro V hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,T,hT,subset_union_right.trans hv⟩,
        S,hS,subset_union_left.trans hv⟩
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨a,ha',rfl⟩ := mem_image.mp hj
      exact U.front a D N i x hi (ha a ha')
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hj
    exact U.rear b D N i x hi (hb b hb')
  refine mul_le_mul_of_nonneg_left ?_ hw.1
  apply back_gate ((cut_soft (soft_cards U) (lowSets h)).unit D N i x)
  rintro ⟨T,hT,hb⟩
  rw [cut_at]
  refine le_trans (nearly (S:=T.image Sum.inr) hu hμ ?_ ?_) he
  · exact fun _ hv => mem_filter.mpr ⟨mem_univ _,T,hT,hv⟩
  intro j hj
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hj
  exact U.rear b D N i x hi (hb b hb')

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraDelivery -/
section
namespace Linnik2.Finch.Gannet.Katsura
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

open Canopy (Gates opens)
variable {M : I → Lane} {A B : I → ℝ} (U : Team M A B μ) (h : Gates I)
variable {M₀ r₀ g₀ t₀ : ℕ}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable {o : Run g₀ (t₀+1) neutral ε} {o₀ : Run g₀ (k+1) neutral ε}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}

theorem deliver [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (L : Lane) (hK : ∀ j, Fits (M j) (max (A j) (B j)) (min (A j) (B j)))
    (hc : Gates I) (he : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w₀ [NeZero w₀], w₀ ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w₀ (fixedWeight q x) (A₁ j x)
        (award ρ M A B hc q.factorial) 2.2043 ν := by
  let η := min (ν/47) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/4 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  let μ := η/((Fintype.card (I ⊕ I):ℝ)+1)
  have hm : 0 < μ := by unfold μ; positivity
  have hh : ((Fintype.card (I ⊕ I):ℝ)+1)*μ ≤ η :=
    (mul_div_cancel₀ _ (by positivity)).le
  have hh' : (Fintype.card (I ⊕ I):ℝ)*μ ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm.le) hh
  obtain ⟨Q⟩ := team hK hm
  filter_upwards [many_limit ρ (layout Q hc) L h hv hk hη (hη'.trans (by norm_num))] with j hj
  obtain ⟨i,hi,hn⟩ := (hj.and (lowFee_tends.eventually (ge_mem_nhds (half_pos hm)))).exists
  filter_upwards [hi] with q hq
  intro M _ hw
  filter_upwards [hq M hw] with x hx
  exact hx.floor hη (hη'.trans (by norm_num)) hη''
    (paid ρ Q (D:=q.factorial) (N:=x.modulus) hc hm.le hh' hn)

end
end Linnik2.Finch.Gannet.Katsura

end

/- KatsuraProgram -/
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

variable {A B : I → ℝ} {Q : I → Program}

def bothProgram (Q : I → Program) (A B : I → ℝ) (h : Gates I) :
    Program := fun d v =>
  (1-selected ρ d v)*(if opens h.high A (fun j => Q j d v) ∧ opens h.low B (fun j => Q j d v)
    then (1:ℝ) else 0) +
  selected ρ d v*(if opens h.low B (fun j => Q j d v) then (1:ℝ) else 0)

theorem both_paid
    (hQ : ∀ i, SlotTest (Q i) (max (A i) (B i)) (min (A i) (B i))) (h' : Gates I) :
    Pays (bothProgram ρ Q A B h') 2.2043 := by
  obtain ⟨L,_⟩ := (plain_qualified.slotTest (r:=1) (t:=1)
    (by norm_num) le_rfl le_rfl (by norm_num)).pass
  choose M hM eM using fun i => (hQ i).pass
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  have eq (q X : ℕ) [NeZero X] :
      weightAt (bothProgram ρ Q A B h') q.factorial X =
        Katsura.award ρ M A B h' q.factorial := by
    funext y
    simp_rw [weightAt,bothProgram,selected_wave,eM,Katsura.award]
  simp_rw [eq]
  exact Katsura.deliver ρ h hv hk L hM h' hν

variable {F G : Signal}

def both (F G : Signal) : Signal := fun d v => F d v ∨ G d v

theorem shared_cost (D : Box I) (h : same F (both F G) D.meets) :
    Pays (light ρ F G) 2.2043 := by
  let R (i : Gates I) := bothProgram ρ D.Q D.A D.B i
  apply vary (L:=R) (fun i => both_paid ρ D.slot i)
    (fun d => gatesOf D (restrict h d))
  intro d X _ _ y
  have hs := selected_mem (d:=d) ρ y
  have hv : valid (envelope d y) := ⟨NeZero.ne _,envelope_mem _ y⟩
  unfold weightAt light R bothProgram
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left (Nectar.monotone ?_) (sub_nonneg.mpr hs.2)
    exact fun hx => ⟨present (G:=fix F d) D.Q D.A hv ⟨rfl,hx⟩,
      present (G:=fix (both F G) d) D.Q D.B hv ⟨rfl,Or.inl hx⟩⟩
  refine mul_le_mul_of_nonneg_left (Nectar.monotone ?_) hs.1
  exact fun hx => present (G:=fix (both F G) d) D.Q D.B hv ⟨rfl,Or.inr hx⟩

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraChoir -/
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

def Choir (C : Clash) : Prop :=
  ∀ {J : Type} [Fintype J] (E : Box J) {F G : Signal},
    same F (both F G) (either C E.meets) → Pays (light ρ F G) 2.2043

variable {C C' : Clash} {ρ : Law}

theorem Choir.start : Choir ρ apart := by
  intro J _ E F G hc
  apply shared_cost ρ E
  intro d u v hu hv h₁ h₂
  exact (hc u v hu hv h₁ h₂).resolve_left id

theorem Choir.withBox (he : Choir ρ C) (D : Box I) :
    Choir ρ (either C D.meets) := by
  intro J _ E F G hc
  apply he (D.merge E)
  intro d u v hu hv h₁ h₂
  rcases hc u v hu hv h₁ h₂ with (hx|hy)|hz
  · exact Or.inl hx
  · exact Or.inr (D.intro_merge E u v (Or.inl hy))
  exact Or.inr (D.intro_merge E u v (Or.inr hz))

theorem Choir.paid (he : Choir ρ C) {F G : Signal}
    (hc : same F (both F G) C) : Pays (light ρ F G) 2.2043 := by
  apply he emptyBox
  intro d u v hu hv h₁ h₂
  exact Or.inl (hc u v hu hv h₁ h₂)

theorem Choir.relax (he : Choir ρ C)
    (h : ∀ {d n} (u : Fin d → ℝ) (v : Fin n → ℝ), valid u → valid v → C' u v → C u v) :
    Choir ρ C' := by
  intro J _ E F G hc
  apply he E
  intro d u v hu hv h₁ h₂
  exact (hc u v hu hv h₁ h₂).imp_left (h u v hu hv)

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraSpike -/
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

variable {Q : Program}
variable {C : Clash} {ρ : Law}

theorem Choir.test (he : Choir ρ C) (hq : Qualified Q c) (hd : 0 < δ) :
    Choir ρ (either C (separates Q c δ)) := by
  obtain ⟨m,hm₀,hm⟩ := size_choice hd
  apply Choir.relax (he.withBox (scale m hq))
  intro d n u v _ _ h
  rcases h with h|⟨a,b,f,g,k⟩
  · exact Or.inl h
  obtain ⟨i,hi,hi'⟩ := rounded (n:=m) (show Q d u ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,b⟩)
  obtain ⟨j,hj,hj'⟩ := rounded (n:=m) (show Q n v ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,g⟩)
  have h₁ : 0.468 < level i := by linarith only [hi',hm,a]
  have h₂ : 0.468 < level j := by linarith only [hj',hm,f]
  have h₃ : c < level i + level j := by linarith only [hi',hj',hm,k]
  exact Or.inr ⟨⟨(i,j),h₁,h₂,h₃⟩,hi,hj⟩

open Mulberry

omit [Fintype I] in
lemma Choir.expand (W : I → Clash)
    (hw : ∀ {Z : Clash}, Choir ρ Z → ∀ j, Choir ρ (either Z (W j)))
    (he : Choir ρ C) (S : Finset I) : Choir ρ (either C (found W S)) := by
  induction S using Finset.induction_on with
  | empty =>
    apply he.relax
    intro _ _ _ _ _ _ h
    rcases h with h|⟨j,hj,_⟩
    · exact h
    exact False.elim (notMem_empty j hj)
  | @insert i s _ ih =>
    apply Choir.relax (hw (Z:=either C (found W s)) ih i)
    intro d n u v _ _ h
    rcases h with h|⟨j,hj,g⟩
    · exact Or.inl (Or.inl h)
    rcases mem_insert.mp hj with rfl|hj
    · exact Or.inr g
    exact Or.inl (Or.inr ⟨j,hj,g⟩)
theorem Choir.watch (he : Choir ρ C) (hδ : 0 < δ) (a : ℕ → Fin m → ℕ) :
    Choir ρ (either C (found (spike δ a) univ)) := by
  apply Choir.expand _ _ he
  intro Z hz j
  exact hz.test (shaped_qualified _ (by linarith only [pow_pos hδ 2] :
    1.5 < 1.5+δ^2/4)) (by positivity : 0 < δ^2/8)

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraSample -/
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

open Mulberry
variable {C : Clash} {F G : Signal} {ρ : Law} {H : Clash} {A : Scan I}

theorem Choir.spot (he : Choir ρ C) (hδ : 0 < δ) (hk : δ ≤ 0.1)
    (ht : A.conclusive δ H) (m : ℕ) [NeZero m] (E : Box J)
    (hc : same F (both F G) (either (either C H) E.meets)) :
    Flexible (A.panel (m:=m) ρ δ F G) 2.2043 := by
  intro a
  let X (F : Signal) : Signal := fun d => A.caseAt δ F (a d) d
  change Pays (light ρ (X F) (X G)) 2.2043
  apply Choir.watch he hδ a E (F:=X F) (G:=X G)
  intro d u v hu hv hx hy
  obtain ⟨h₁,z,hz,hx⟩ := hx
  have hb : X (both F G) d v := by
    rcases hy with ⟨k,l⟩|⟨k,l⟩
    · exact ⟨Or.inl k,l⟩
    exact ⟨Or.inr k,l⟩
  obtain ⟨h₂,t,hh,hy⟩ := hb
  rw [names_eq (hh.trans hz.symm)] at hy
  rcases hc u v hu hv h₁ h₂ with (h|h)|h
  · exact Or.inl (Or.inl h)
  · have hr := mt (ht z hu hv hx hy) (not_not.mpr h)
    push Not at hr
    obtain ⟨j,hj⟩ := hr
    exact Or.inl (Or.inr ⟨j,mem_univ _,spike_at hδ hk (congrFun hz) hu hv hj.le⟩)
  exact Or.inr h

theorem Choir.extend (he : Choir ρ C) (ht : A.conclusive δ H)
    (hδ : 0 < δ) (hkδ : δ ≤ 0.1) : Choir ρ (either C H) := by
  intro J _ E F G hc ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  let η := min (ν/47) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/4 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  obtain ⟨m,hm₀,hm⟩ := sample_size η δ (Fintype.card I) hη hδ (by positivity)
  have hPay : Pays (A.draw ρ δ F G m) 2.2043 :=
    (Choir.spot he hδ hkδ ht m E hc).sample (A.sample ρ hδ)
  filter_upwards [hPay h hv hk hk' (21*η) (by positivity)] with j hj
  filter_upwards [hj] with q hq
  intro w _ hw
  filter_upwards [hq w hw] with x hx
  exact hx.floor hη (hη'.trans (by norm_num)) hη''
    (fun y => A.below ρ hδ ⟨NeZero.ne _,envelope_mem _ y⟩ hm)

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraBend -/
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

open Mulberry
open Nectar (slack front back)
variable {h x y : ℝ}

lemma bendBounds (hl : 0.5 ≤ h) (_hu : h ≤ 1) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    front h x ∈ Set.Icc (0:ℝ) 1 ∧ back h x ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 < h := by linarith only [hl]
  have hn : |h-x| ≤ h := abs_le.mpr ⟨by linarith only [hl,hx.2],by linarith only [hx.1]⟩
  have hv : (h-x)^2 ≤ h^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hn 2
  have hs : slack h x ≤ h :=
    max_le (sub_le_self _ (Real.sqrt_nonneg _)) hp.le
  unfold front back
  exact ⟨⟨sub_nonneg.mpr ((div_le_one (by positivity : 0 < h^2)).mpr hv),
    sub_le_self _ (by positivity)⟩,by positivity,
    (div_le_one (by positivity : 0 < h^2)).mpr (pow_le_pow_left₀ (le_max_right _ _) hs 2)⟩

def bendScan (hl : 0.5 ≤ h) (hu : h ≤ 1) : Mulberry.Scan Bool where
  mass := fun _ _ => 0
  nn := fun _ _ => le_rfl
  sum := by intros; simp
  read := fun _ u b i => if b then front h (u i) else back h (u i)
  unit := by
    intro d u hv b
    have : NeZero d := ⟨hv.1⟩
    apply expect_le univ_nonempty
    intro i _
    obtain ⟨hx,hy⟩ := bendBounds hl hu (hv.2 i)
    split
    · exact pow_le_one₀ hx.1 hx.2
    exact pow_le_one₀ hy.1 hy.2

lemma bendPair (hl : 0.5 ≤ h) (hu : h ≤ 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (hh : x^2+y^2 ≤ 1+δ^2) :
    front h x + back h y ≤ 1+8*δ := by
  have hr : 0 ≤ 1-y^2 := sub_nonneg.mpr (pow_le_one₀ hy.1 hy.2)
  have hb : x ≤ √(1-y^2)+δ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hh,sq_sqrt hr,mul_nonneg (sqrt_nonneg (1-y^2)) hδ.le]
  have ha : slack h y ≤ |h-x|+δ := max_le
    (by linarith only [hb,le_abs_self (h-x)]) (by positivity)
  have ho : slack h y ≤ 1 :=
    max_le (le_trans (sub_le_self _ (sqrt_nonneg _)) hu) zero_le_one
  have hh' : 0 ≤ slack h y := le_max_right _ _
  have ht := mul_le_mul_of_nonneg_left ha hh'
  have hz : slack h y ^ 2 ≤ (h-x)^2+2*δ := by
    linarith only [ht,sq_nonneg (slack h y - |h-x|),sq_abs (h-x),mul_le_mul_of_nonneg_right ho hδ.le]
  have hp : 0 < h := by linarith only [hl]
  unfold front back
  field_simp
  linarith only [hz,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5)
    hl 2) hδ.le]

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraDual -/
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

open Mulberry
open Nectar (slack front back)
variable {h x y : ℝ}

variable (A : Input) (a : ℕ → ℝ)
variable {u v : Fin d → ℝ}

lemma bend_along (hl : 0.5 ≤ h) (hh : h ≤ 1)
    (hδ : 0 < δ) (hk : δ ≤ 0.00000001) (hu : valid u) (hv : valid v)
    [NeZero m] {z : Fin m → Fin d} (hx : (bendScan hl hh).record δ u z)
    (hy : (bendScan hl hh).record δ v z)
    (ht : ∀ j, u (z j)^2 + v (z j)^2 ≤ 1+δ^2) :
    ¬surge h A a u v := by
  have hx' := (abs_le.mp (hx.error_le hδ true)).1
  have hy' := (abs_le.mp (hy.error_le hδ false)).1
  simp only [error,bendScan,ite_true,Bool.false_eq_true,ite_false] at hx' hy'
  have hs : (𝔼 j, front h (u (z j))) + (𝔼 j, back h (v (z j))) ≤ 1+8*δ := by
    rw [←expect_add_distrib]
    exact expect_le univ_nonempty (fun j _ => bendPair hl hh (hv.2 (z j)) hδ (ht j))
  intro hb
  have ha := excess A a (by linarith only [hl] : 0 < h) hh hu hv hb
  change 1+4*0.0000001 < (𝔼 i, front h (u i))+(𝔼 i, back h (v i)) at ha
  linarith only [hx',hy',hk,hs,ha]

lemma certain_dual (hl : 0.5 ≤ h) (hh : h ≤ 1) :
    (bendScan hl hh).conclusive 0.00000001 (dual A a h) := by
  intro d m _ u v z hu hv hx hy ht
  rintro (h|h)
  · exact bend_along A a hl hh (by norm_num) le_rfl hu hv hx hy ht h
  exact bend_along A a hl hh (by norm_num) le_rfl hv hu hy hx
    (fun j => by rw [add_comm]; exact ht j) h

variable {ρ : Law} {C : Clash}

theorem Choir.bend (he : Choir ρ C) (hl : 0.5 ≤ h) (hh : h ≤ 1) :
    Choir ρ (either C (dual A a h)) :=
  he.extend (certain_dual A a hl hh) (by norm_num) (by norm_num)

end
end Linnik2.Finch.Gannet.Canopy

end

/- KatsuraSuite -/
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

variable (σ : Law) (A : Input) (a : ℕ → ℝ)

lemma Choir.testing : Choir ρ (violation σ) := by
  have h : 0 < (0.0000001:ℝ) := by norm_num
  have hc : 1.5 < (1.5000001:ℝ) := by norm_num
  apply Choir.relax (C':=violation σ) (Choir.test (Choir.test (Choir.test (Choir.test
    (Choir.test (Choir.start (ρ:=ρ)) plain_qualified h) birch_qualified h)
    coral_qualified h) (shaped_qualified uniform hc) h) (shaped_qualified σ hc) h)
  intro d n u v hu hv hh
  rcases violate σ hu hv hh with (((h₁|h₂)|h₃)|h₄)|h₅
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h₁))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h₂)))
  · exact Or.inl (Or.inl (Or.inr h₃))
  · exact Or.inl (Or.inr h₄)
  exact Or.inr h₅

theorem Choir.enter : Choir ρ (suite σ A a) := by
  exact Choir.bend A a (h:=1) (Choir.bend A a (h:=0.93)
    (Choir.bend A a (h:=0.815) (Choir.testing ρ σ) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)) (by norm_num) le_rfl

open Mulberry

def menuTests (T : Gauge) (δ : ℝ) : Clash := either (suite σ A a) (T.failure δ)

theorem Choir.trials (T : Gauge) (hδ : 0 < δ) (hk : δ ≤ 0.1) :
    Choir ρ (menuTests σ A a T δ) :=
  Choir.extend (Choir.enter ρ σ A a) (T.certain hδ) hδ hk

end
end Linnik2.Finch.Gannet.Canopy

end
