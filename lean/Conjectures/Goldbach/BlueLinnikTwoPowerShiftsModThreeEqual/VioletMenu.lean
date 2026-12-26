import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger080
import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletArithmetic
-- SPDX-License-Identifier: Apache-2.0

/- Yclip -/
section
namespace Linnik2.Violet.Clip
open Heron Redwood
noncomputable section

def comb {R : Type} [CommRing R] (a b c d : R) :=
  a*b+a*c+a*d+b*c+b*d+c*d

def gap {R : Type} [CommRing R] (j : Fin 3) (u v w z : R × R) : R :=
  let a := u.1
  let b := v.1
  let c := w.1
  let d := z.1
  let l := a-u.2
  let m := b-v.2
  let r := c-w.2
  let s := d-z.2
  let A := 144*(a+b+c+d)
  let B := 8*comb a b c d
  let C := a*b*c+a*b*d+a*c*d+b*c*d
  let D := (a+b+c+d)*(l+m+r+s)-(a*l+b*m+c*r+d*s)
  625*(864 + 126*(u.2+v.2+w.2+z.2)) -
    (if j.val = 0 then 625*(A-3*B+3*C)
     else if j.val = 1 then 625*B+648*(A-B)-1800*(B-C)
     else 625*(C+72*(l+m+r+s)-6*D+4*comb l m r s))

def knot {R : Type} [CommRing R] (i : Fin 5) : R × R :=
  let k : R := i.val
  (3*k,k*(k-1))

set_option maxHeartbeats 8000000 in
theorem corners : ∀ (j : Fin 3) (a b c d : Fin 5),
    (0:ℤ) ≤ gap j (knot a) (knot b) (knot c) (knot d) := by
  decide +kernel

lemma knots (j : Fin 3) (a b c d : Fin 5) :
    (0:ℝ) ≤ gap j (knot a) (knot b) (knot c) (knot d) := by
  have h := Int.cast_le (R:=ℝ) |>.mpr (corners j a b c d)
  simp only [gap,knot,comb] at *
  push_cast at h
  exact h

def coord (a : ℝ) : ℝ × ℝ := (12*a,12*a^2)

variable (j : Fin 3) (u v w z : ℝ × ℝ)

set_option maxHeartbeats 1600000 in
lemma cycle : gap j u v w z = gap j v w z u := by
  fin_cases j <;> norm_num [gap,comb] <;> ring

set_option maxHeartbeats 2500000 in
lemma linear (x : ℝ × ℝ) :
    gap j x v w z = gap j (0,0) v w z +
      x.1 * (gap j (1,0) v w z - gap j (0,0) v w z) +
      x.2 * (gap j (0,1) v w z - gap j (0,0) v w z) := by
  fin_cases j <;> norm_num [gap,comb] <;> ring

set_option maxHeartbeats 1400000 in
lemma interpolate (a : ℝ) :
    gap j (coord a) v w z =
      (1-a)^4*gap j (knot 0) v w z + 4*a*(1-a)^3*gap j (knot 1) v w z +
      6*a^2*(1-a)^2*gap j (knot 2) v w z +
      4*a^3*(1-a)*gap j (knot 3) v w z + a^4*gap j (knot 4) v w z := by
  rw [linear j v w z (coord a),linear j v w z (knot 0),linear j v w z (knot 1),
    linear j v w z (knot 2),linear j v w z (knot 3),linear j v w z (knot 4)]
  norm_num [coord,knot]
  ring

lemma lift {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i : Fin 5, 0 ≤ gap j v w z (knot i)) : 0 ≤ gap j (coord a) v w z := by
  rw [interpolate]
  have h' (i : Fin 5) : 0 ≤ gap j (knot i) v w z := (h i).trans_eq (cycle j (knot i) v w z).symm
  have ha₀ := ha.1
  have ha₁ := sub_nonneg.mpr ha.2
  exact add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg (by positivity) (h' 0)) (mul_nonneg (by positivity) (h' 1)))
    (mul_nonneg (by positivity) (h' 2))) (mul_nonneg (by positivity) (h' 3)))
    (mul_nonneg (by positivity) (h' 4))

lemma nonneg {x : Pack} (hx : x.Valid) :
    0 ≤ gap j (coord x.a) (coord x.b) (coord x.c) (coord x.d) := by
  refine lift j _ _ _ hx.1 (fun a => lift j _ _ _ hx.2.1 (fun b =>
    lift j _ _ _ hx.2.2.1 (fun c => lift j _ _ _ hx.2.2.2 (fun d => ?_))))
  exact knots j a b c d


end
end Linnik2.Violet.Clip
end

/- Yroof -/
section
namespace Linnik2.Violet.Clip
open Heron Redwood
noncomputable section

def roof (x : Pack) := (1 + 7*x.sq.one)/8

def chordal (x : Pack) (t : ℝ) :=
  x.two + 2*t^2*(x.one-x.two) - 4*t*(x.two-x.three)

variable {x : Pack} (hx : x.Valid)

include hx

lemma roof_topC : topC x ≤ roof x := by
  have h := nonneg 0 hx
  have h₁ : gap 0 (coord x.a) (coord x.b) (coord x.c) (coord x.d) =
      4320000*(roof x - topC x) := by
    norm_num [coord,gap,comb,roof,topC,Pack.one,Pack.two,Pack.three,Pack.sq]
    ring
  rw [h₁] at h
  linarith only [h]

lemma roof_tip : chordal x 0.72 ≤ roof x := by
  have h := nonneg 1 hx
  have h₁ : gap 1 (coord x.a) (coord x.b) (coord x.c) (coord x.d) =
      4320000*(roof x - chordal x 0.72) := by
    norm_num [coord,gap,comb,roof,chordal,Pack.one,Pack.two,Pack.three,Pack.sq]
    ring
  rw [h₁] at h
  linarith only [h]

lemma roof_sharp : x.sharp ≤ roof x := by
  have h := nonneg 2 hx
  have h₁ : gap 2 (coord x.a) (coord x.b) (coord x.c) (coord x.d) =
      4320000*(roof x - x.sharp) := by
    norm_num [coord,gap,comb,roof,Pack.sharp,Pack.cross,Pack.leaf,Pack.one,Pack.two,
      Pack.three,Pack.sq]
    ring
  rw [h₁] at h
  linarith only [h]

lemma roof_two : x.two ≤ roof x := by
  have h : x.two ≤ x.sq.one := by
    simp only [Pack.sq,Pack.one,Pack.two]
    linarith only [sq_nonneg (x.a-x.b),sq_nonneg (x.a-x.c),sq_nonneg (x.a-x.d),
      sq_nonneg (x.b-x.c),sq_nonneg (x.b-x.d),sq_nonneg (x.c-x.d)]
  unfold roof
  linarith only [h,(first_pair hx).1,first_le hx]

lemma roof_three : x.three ≤ roof x := (third_pair hx).trans (roof_two hx)

lemma roof_four {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 0.72) : top4 x t ≤ roof x := by
  unfold top4
  refine (add_le_add_right (upper2 hx t) _).trans ?_
  rw [Redwood.interpolate]
  have h₁ := mul_le_mul_of_nonneg_left (roof_tip hx) ht.1
  have h₂ := mul_le_mul_of_nonneg_left (roof_two hx) (sub_nonneg.mpr ht.2)
  have h₃ := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    (sub_nonneg.mpr (first_pair hx).1)
  unfold chordal at h₁
  linarith only [h₁,h₂,h₃]


end
end Linnik2.Violet.Clip
end

/- Ymarginal -/
section
namespace Linnik2.Violet.Clip
open Finset Real Heron
open Briar (Point gather)
open Cinnamon (avg4)
open Blue
open Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

def Positive (D : Point n) := ∀ i j k l, 0 ≤ D i j k l

def massAt (D : Point n) (a : Fin n) :=
  Redwood.cost D (Redwood.slice (fun i => if i = a then 1 else 0) Pack.one)

variable (D : Point n)
lemma read (f : Fin n → ℝ) :
    ∑ a, massAt D a * f a = Redwood.cost D (Redwood.slice f Pack.one) := by
  simp only [massAt,Redwood.cost,avg4,expect_mul,←expect_sum_comm]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
  simp only [Redwood.slice,gather,Pack.one,mul_right_comm _ (D i j k l),←sum_mul]
  simp [div_mul_eq_mul_div,←sum_div,add_mul,sum_add_distrib]

lemma total : ∑ i, massAt D i = avg4 D := by
  have h := read D (fun _ => 1)
  norm_num [Redwood.cost,Redwood.slice,Pack.one,Briar.gather,avg4] at h
  exact h

variable {D}
lemma mass_nn (h : Positive D) (a : Fin n) : 0 ≤ massAt D a := by
  have h₀ (i : Fin n) : (0:ℝ) ≤ if i = a then 1 else 0 := by split <;> norm_num
  refine expect_nonneg fun i _ => expect_nonneg fun j _ => expect_nonneg fun k _ =>
    expect_nonneg fun l _ => mul_nonneg ?_ (h i j k l)
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (h₀ i) (h₀ j)) (h₀ k)) (h₀ l))
    (by norm_num)

lemma law (h : Positive D) :
    ∃ ρ : Finch.Pine.Law, ∀ i, massAt D i = avg4 D * ρ.p n i := by
  have h₀ := mass_nn h
  have h₁ := sum_nonneg (s:=univ) (fun i _ => h₀ i)
  rw [total] at h₁
  rcases h₁.eq_or_lt with h₂|h₂
  · refine ⟨uniform,fun i => ?_⟩
    rw [←h₂,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => h₀ j)).mp ((total D).trans h₂.symm) i (mem_univ _)
  have hn : 0 < (n:ℝ) := by
    by_contra! hn
    have he : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
    rw [←total] at h₂
    subst n
    exact h₂.not_ge (sum_nonpos fun j _ => Fin.elim0 j)
  let f (i : Fin n) := (n:ℝ)*massAt D i / avg4 D
  have hf : Aspen.PDF f := by
    refine ⟨fun i => div_nonneg (mul_nonneg hn.le (h₀ i)) h₂.le,?_⟩
    rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
    simp only [f,←sum_div,←mul_sum,total]
    field_simp
  refine ⟨hf.law,fun i => ?_⟩
  change _ = _ * (Aspen.supply f n i / (n:ℝ))
  rw [Aspen.supply_self]
  unfold f
  field_simp

lemma price (h : Positive D) :
    ∃ ρ : Finch.Pine.Law, ∀ u : Fin n → ℝ,
      Redwood.cost D (Redwood.slice u roof) = avg4 D / 8 + 7 * avg4 D / 8 * selected ρ n u := by
  obtain ⟨ρ,hρ⟩ := law h
  refine ⟨ρ,fun u => ?_⟩
  have he := read D (fun i => u i ^ 2)
  simp only [hρ,mul_assoc,←mul_sum] at he
  change avg4 D * selected ρ n u = _ at he
  rw [show 7 * avg4 D / 8 * selected ρ n u = 7 / 8 * (avg4 D * selected ρ n u) by ring,he]
  simp only [Redwood.cost,avg4,expect_div,mul_expect,←expect_add_distrib]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
  simp only [Redwood.slice,roof,gather,Pack.one,Pack.sq]
  ring

end
end Linnik2.Violet.Clip
end

/- Ytransfer -/
section
namespace Linnik2.Violet.Clip
open Finset Real Heron
open Redwood (menu item min_step top4 topC)
open Briar (Point gather)
open Cinnamon (avg4)
open Blue Finch.Gannet.Canopy
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}
variable {W L D : Point n} {u : Fin n → ℝ}

lemma first (hL : Positive L) (hu : valid u) :
    Redwood.cost L (Redwood.slice u Pack.three) ≤ Redwood.cost L 1 :=
  expect_le_expect fun i _ => expect_le_expect fun j _ =>
    expect_le_expect fun k _ => expect_le_expect fun l _ =>
      mul_le_mul_of_nonneg_right (Redwood.top3_mem (Briar.gather_valid n u hu.2 i j k l)).2
        (hL i j k l)

lemma move (hD : Positive D) (hW : ∀ i j k l, W i j k l ≤ L i j k l + D i j k l)
    (hu : valid u) (F : Pack → ℝ)
    (hf : ∀ x : Pack, x.Valid → 0 ≤ F x ∧ F x ≤ roof x) :
    Redwood.cost W (Redwood.slice u F) ≤ Redwood.cost L (Redwood.slice u F)
      + Redwood.cost D (Redwood.slice u roof) := by
  simp only [Redwood.cost,Redwood.slice,avg4,←expect_add_distrib]
  refine expect_le_expect fun i _ => expect_le_expect fun j _ =>
    expect_le_expect fun k _ => expect_le_expect fun l _ => ?_
  have h := hf _ (Briar.gather_valid n u hu.2 i j k l)
  refine (mul_le_mul_of_nonneg_left (hW i j k l) h.1).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.2 (hD i j k l))

theorem transfer (hL : Positive L) (hD : Positive D)
    (hW : ∀ i j k l, W i j k l ≤ L i j k l + D i j k l) (hu : fair u) :
    menu W u ≤ menu L u + Redwood.cost D (Redwood.slice u roof) := by
  let e := Redwood.cost D (Redwood.slice u roof)
  have hj (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : item W u t ≤ item L u t + e := by
    have ha := (Mulberry.mean_mem hu.1).1
    have hb := hu.slim.1
    have hs : plain n u-plain n u*t ∈ Set.Icc (0:ℝ) 0.72 :=
      ⟨sub_nonneg.mpr (mul_le_of_le_one_right ha ht.2),
        (sub_le_self _ (mul_nonneg ha ht.1)).trans (by linarith only [hb])⟩
    exact move hD hW hu.1 (fun x => top4 x _) fun x hx =>
      ⟨(Redwood.top4_mem hx ⟨hs.1,hs.2.trans (by norm_num)⟩).1,roof_four hx hs⟩
  have hg := move hD hW hu.1 Pack.three
    (fun _ hx => ⟨(Redwood.top3_mem hx).1,roof_three hx⟩)
  rw [menu,menu,←min_add_add_right]
  refine le_min ?_ ?_
  · exact (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le
      (min_le_of_left_le hg)))).trans (add_le_add (first hL hu.1) le_rfl)
  refine min_le_of_right_le (min_step (min_step (hj _ ?_) (hj _ ?_))
    (min_step (min_step (hj _ ?_) (hj _ ?_)) (min_step hg (min_step
      (move hD hW hu.1 topC fun _ hx => ⟨(Redwood.topC_mem hx).1,roof_topC hx⟩)
      (move hD hW hu.1 Pack.sharp fun _ hx => ⟨(Redwood.sharp_mem hx).1,roof_sharp hx⟩)))))
  all_goals norm_num [Set.mem_Icc]

theorem allowance (hL : Positive L) (hD : Positive D)
    (hW : ∀ i j k l, W i j k l ≤ L i j k l + D i j k l) :
    ∃ ρ : Finch.Pine.Law, ∀ u : Fin n → ℝ, fair u →
      menu W u ≤ menu L u + (avg4 D / 8 + 7 * avg4 D / 8 * selected ρ n u) := by
  obtain ⟨ρ,hρ⟩ := price hD
  exact ⟨ρ,fun u hu => (transfer hL hD hW hu).trans_eq (congrArg _ (hρ u))⟩


end
end Linnik2.Violet.Clip
end

/- Yorder -/
section
namespace Linnik2.Violet.Clip
open Finset Real Heron
open Redwood (menu Ready bid net)
open Briar (Point)
open Cinnamon (avg4)
open Blue Finch.Gannet.Canopy Finch.Gannet.Canopy.BalsamPlan
open Finch.Pine (Law)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {W L D : Point n} {c : ℝ}

lemma selected_fee (ρ : Law) : Pays (selected ρ) 2.2043 := by
  have h : Pays (light ρ (fun _ _ => False) (fun _ _ => True)) 2.2043 := Choir.paid (ρ:=ρ) (C:=apart) Choir.start (F:=fun _ _ => False) (G:=fun _ _ => True)
    (fun _ _ _ _ h => h.elim)
  have he : light ρ (fun _ _ => False) (fun _ _ => True) = selected ρ := by
    funext d u
    simp [light]
  rw [he] at h
  exact @h

def single (ρ : Law) : Tool :=
  ⟨⟨selected ρ,2.2043,by norm_num,selected_fee ρ,fun d _ _ _ y => (selected_mem (d:=d) ρ y).1⟩,
    fun _ hu => (hu.select ρ).1⟩

structure Order (n : ℕ) where
  main : Billet n
  extra : Law
  weight : ℝ
  pos : 0 ≤ weight

instance : Inhabited (Order n) := ⟨⟨default,uniform,0,le_rfl⟩⟩

def Order.price (T : Order n) := T.main.quote + T.weight * 2.2043

def Order.score (T : Order n) (u : Fin n → ℝ) :=
  T.main.score u + T.weight * selected T.extra n u

def Order.Approved (T : Order n) (W : Point n) (c : ℝ) :=
  T.price ≤ c ∧ ∀ u : Fin n → ℝ, fair u → menu W u ≤ T.score u

theorem prepare (F : Banyan.OfferAt n) (Y : (Fin n → ℝ) → ℝ) (H : Ready F Y)
    (hL : Positive L) (hD : Positive D)
    (hW : ∀ i j k l, W i j k l ≤ L i j k l + D i j k l)
    (hy : ∀ u, fair u → menu L u ≤ Y u) (hz : F.quote + 2.440955 * avg4 D ≤ c) :
    ∃ T : Order n, T.Approved W c := by
  have he : 0 ≤ avg4 D :=
    expect_nonneg fun i _ => expect_nonneg fun j _ => expect_nonneg fun k _ =>
      expect_nonneg fun l _ => hD i j k l
  obtain ⟨ρ,hρ⟩ := allowance hL hD hW
  refine ⟨⟨bid F Y H (by positivity : 0 ≤ avg4 D/8),ρ,7*avg4 D/8,by positivity⟩,?_,?_⟩
  · change F.p*2.2043 + F.β*1.27101 + (F.γ+avg4 D/8)*4.09754 +
      (7*avg4 D/8)*2.2043 ≤ c
    unfold Banyan.OfferAt.quote at hz
    linarith only [hz]
  intro u hu
  change _ ≤ F.p * (net F Y u/F.p) + F.β * trimmed F.tax n u +
    (F.γ+avg4 D/8) + (7*avg4 D/8)*selected ρ n u
  rw [mul_div_cancel₀ _ F.pos.ne',net]
  linarith only [hρ u hu,hy u hu]

namespace Order
variable (T : ∀ n, Order n)

def core := fun d => (T d).main
def group : Fin 4 → Tool :=
  ![Billet.firstTool (core T),taxTool (Billet.taxLaw (core T)),lump,
    single (Aloe.chain fun d => (T d).extra)]

def rates (n : ℕ) : Fin 4 → ℝ :=
  ![(T n).main.amount,(T n).main.slope,(T n).main.flat,(T n).weight]

def labels := univ.image (fun i => (group T i).tag)

lemma rates_nn (n : ℕ) (i : Fin 4) : 0 ≤ rates T n i := by
  fin_cases i
  · exact (T n).main.pos
  · exact (T n).main.rate
  · exact (T n).main.floor
  exact (T n).pos

lemma quote (h : (T n).Approved W c) : (∑ i, rates T n i * (group T i).tag.price) ≤ c := by
  rw [Fin.sum_univ_four]
  exact h.1

lemma cap (h : (T n).Approved W c) (u : Fin n → ℝ) (hu : fair u) :
    menu W u ≤ ∑ i, rates T n i * (group T i).tag.test n u := by
  refine (h.2 u hu).trans ?_
  rw [Fin.sum_univ_four]
  change (T n).main.score u + _ ≤
    (T n).main.amount * (Billet.firstTool (core T)).tag.test n u +
    (T n).main.slope * trimmed (T n).main.tax n u + (T n).main.flat * 1 +
      (T n).weight * selected (T n).extra n u
  rw [mul_one]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (Billet.firstTool_le (core T) hu) (T n).main.pos) le_rfl) le_rfl) le_rfl

end Order

end
end Linnik2.Violet.Clip
end

/- Ylayer -/
section
namespace Linnik2.Violet.Clip
open Finset Real Aster Juniper
open Briar (Point)
open Cinnamon (avg4)
open Redwood (layer diluted loss charge ValidPrice Actions)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {X U V A B ε δ η c : ℝ}
variable (w : Plot) (k : Point n) (d : Actions w n) (t : w.Space)

lemma compare (hk : Positive k) (h : ValidPrice (layer w k d (diluted w t)) c) :
    ∃ T : Order n, T.Approved (layer w k d (natural w t)) (c+2.440955*charge w k d t) := by
  obtain ⟨F,Y,hF,hy,hz⟩ := h
  refine prepare F Y hF (D:=layer w k d (loss w t))
    (fun i j p q => mul_nonneg (hk i j p q) (Redwood.diluted_nn ..))
    (fun i j p q => mul_nonneg (hk i j p q) (Redwood.loss_nn ..))
    ?_ hy (add_le_add hz le_rfl)
  intro i j p q
  simp only [layer,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hk i j p q)
  rw [Redwood.loss]
  linarith only [Redwood.floor w t (d i j p q)]

lemma reserve (hA : A ≤ 2.440955)
    (hr : B+(2.440955-A)*δ+2.440955*η ≤ A)
    (hv : 0 ≤ V) (hx : X ≤ B*V+ε)
    (hu : U ≤ (1+δ)*V) (hc : 1-η ≤ c) :
    X + 2.440955*(U-c*V) ≤ A*U+ε := by
  linarith only [hx,mul_le_mul_of_nonneg_right hr hv,mul_le_mul_of_nonneg_right hc hv,
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hA)]

def normFactor : ℝ := 82944/96775
def excess : ℝ := 0.0024518*normFactor

lemma tolerance :
    0.868437+(2.440955-0.874999)*excess+2.440955*0.00134 ≤ (0.874999:ℝ) := by
  norm_num [excess,normFactor]

lemma bound (hv : 1 ≤ normFactor*V) (hx : X ≤ 0.868437*V+ε)
    (hu : U-V ≤ 0.0024518) (hc : 1-0.00134 ≤ c) :
    X + 2.440955*(U-c*V) ≤ 0.874999*U+ε := by
  apply reserve (by norm_num) tolerance _ hx _ hc
  · unfold normFactor at hv
    linarith only [hv]
  unfold excess
  linarith only [hv,hu]

end
end Linnik2.Violet.Clip
end

/- Ygrid -/
section
/- HazelWalk -/
section
namespace Linnik2.Hazel.Violet
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable [NeZero n] {a : ZMod Q}
variable {B I : Type} [Fintype B] [Fintype I] {L : B → I → ZMod Q}

theorem walk (w : Wide Q n) (ha : a+a+a=0)
    (h : Density L (drift n j k (tint a (baseWeight Q))))
    (hj : 0 < j+k) (hd : 0 < d+e) (hε : 0 < ε)
    (ht : smallTail T (ε^2/21)) (hS : S ⊆ Q.divisors)
    (hi : Disjoint (Q.divisors \ S) T) :
    (𝔼 b, 𝔼 i, |drift n d e (tint a (baseWeight Q)) (L b i)-tint a (band Q d e S) (L b i)|) ≤ ε := by
  let r := fun x => drift n d e (tint a (baseWeight Q)) x - tint a (band Q d e S) x
  let g := drift n j k (tint a (baseWeight Q))
  have hr : (𝔼 x, |r x|^2) ≤ 4*(ε^2/21) := by
    simp only [sq_abs,r]
    exact (omitted w ha hS d e).trans
      (mul_le_mul_of_nonneg_left (ht _ (w.prime_to_two sdiff_subset) hi _ hd) (by norm_num))
  refine (h (fun x => |r x|)).le.trans ?_
  apply le_of_sq_le_sq _ hε.le
  exact (expect_mul_sq_le_sq_mul_sq univ g (fun x => |r x|)).trans
    ((mul_le_mul (first w ha hj) hr (expect_nonneg (fun _ _ => sq_nonneg _))
       (by norm_num)).trans (by linarith only [sq_nonneg ε]))


end
end Linnik2.Hazel.Violet
end
/- HazelKey -/
section
namespace Linnik2.Hazel.Violet
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable {p F : ℕ} [NeZero p] [NeZero F]

theorem window (h : p ∣ Q) (a : ZMod Q) (d e : ℕ) (x : ZMod Q) :
    tint a (Briar.band Q d e p.divisors) x =
    tint (-(-(reduce h a))) (Briar.band p d e p.divisors) (reduce h x) := by
  rw [neg_neg]
  simp only [tint,project h,map_add,map_sub]


end
end Linnik2.Hazel.Violet
end
/- HazelRows -/
section
namespace Linnik2.Hazel.Violet
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable {F : ℕ}

variable (i : Fin F) (hd : digit i ∣ 3*Q) (h : Nat.Coprime 3 Q)
def encode (b : (ZMod Q)ˣ) : Key F :=
  ⟨i,-reduce hd (cut h 1),reduce hd (atOne h b)⟩

theorem mk1 : g1 n h (Briar.Violet.lowGrid (digit i).divisors h) =
    fun b => track1 (encode i hd h b) := by
  funext b r
  simp only [g1,blendK,shift,negshift,Briar.Violet.lowGrid,window hd,track1,encode,atKey,spark,
    map_add,map_pow,map_ofNat,sub_eq_add_neg,map_neg]
  rfl

theorem mk2 : g2 n h (Briar.Violet.lowGrid (digit i).divisors h) =
    fun b => track2 (encode i hd h b) := by
  funext b r
  simp only [g2,blendK,addtwo,subtwo,mix,shift,negshift,Briar.Violet.lowGrid,window hd,track2,encode,atKey,
    spark,map_add,map_pow,map_ofNat,sub_eq_add_neg,map_neg,add_assoc]
  rfl

theorem mk3 : g3 n h (Briar.Violet.lowGrid (digit i).divisors h) =
    fun b => track3 (encode i hd h b) := by
  funext b r
  simp only [g3,blendK,addsub,subadd,addtwo,mix,shift,Briar.Violet.lowGrid,window hd,track3,encode,atKey,
    spark,map_add,map_pow,map_ofNat,sub_eq_add_neg,map_neg,add_assoc]
  rfl


end
end Linnik2.Hazel.Violet
end
/- HazelCosts -/
section
namespace Linnik2.Hazel.Violet
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable {B I : Type} [Fintype B] [Fintype I] {c : ℝ}
variable {U U' V V' : B → I → ℝ}

variable [NeZero n]

lemma small (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hε : 0 < ε)
    (ht : smallTail T (ε^2/21)) (hS : S ⊆ (3*Q).divisors)
    (hi : Disjoint ((3*Q).divisors \ S) T)
    {L : (ZMod Q)ˣ → I → Site Q}
    (hl : Density L (drift n j k (origin h))) (hj : 0 < j+k) (hd : 0 < d+e) :
    Near ε (fun b i => Briar.Violet.fullGrid n h d e (L b i)) (fun b i => Briar.Violet.lowGrid S h d e (L b i)) :=
  walk w (third h 1) hl hj hd hε ht hS hi


end
end Linnik2.Hazel.Violet
end
/- HazelPanel -/
section
namespace Linnik2.Hazel.Violet
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable [NeZero n]
def Panel (ε : ℝ) (n : ℕ) (h : Nat.Coprime 3 Q) (D : Grid Q) : Prop :=
  Near ε (g1 n h (Briar.Violet.fullGrid n h)) (g1 n h D) ∧
  Near ε (g2 n h (Briar.Violet.fullGrid n h)) (g2 n h D) ∧
  Near ε (g3 n h (Briar.Violet.fullGrid n h)) (g3 n h D)

theorem estimates (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hε : 0 < ε)
    (ht : smallTail T (ε^2/21)) (hS : S ⊆ (3*Q).divisors)
    (hi : Disjoint ((3*Q).divisors \ S) T) :
    Panel ε n h (Briar.Violet.lowGrid S h) := by
  have c : (1/2:ℝ) ∈ Set.Icc 0 1 := by norm_num
  have a : (2/3:ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hp : Density (shift n h) (drift n 0 1 (origin h)) := Briar.one n h
  refine ⟨?_,?_,?_⟩
  · exact (small (d:=1) (e:=2) w h hε ht hS hi hp (by decide) (by decide)).mix
      (small (d:=2) (e:=1) w h hε ht hS hi (negone n h) (by decide) (by decide)) c
  · exact ((small (d:=0) (e:=2) w h hε ht hS hi (twice n h) (by decide) (by decide)).mix
      (small (d:=2) (e:=0) w h hε ht hS hi (ntwice n h) (by decide) (by decide)) c).mix
      (small (d:=1) (e:=1) w h hε ht hS hi (couple n h) (by decide) (by decide)) a
  exact (small (d:=0) (e:=1) w h hε ht hS hi (ptriple n h) (by decide) (by decide)).mix
    (small (d:=1) (e:=0) w h hε ht hS hi (ntriple n h) (by decide) (by decide)) c


end
end Linnik2.Hazel.Violet
end
/- HazelMenu -/
section
namespace Linnik2.Hazel.Violet
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}


abbrev All (F : ℕ) (ε : ℝ) :=
  ∀ {Q n : ℕ} [NeZero Q] [NeZero n], Wide (3*Q) n →
    ∀ h : Nat.Coprime 3 Q, ∃ K : (ZMod Q)ˣ → Key F,
       Near ε (g1 n h (Briar.Violet.fullGrid n h)) (fun b => track1 (K b)) ∧
       Near ε (g2 n h (Briar.Violet.fullGrid n h)) (fun b => track2 (K b)) ∧
       Near ε (g3 n h (Briar.Violet.fullGrid n h)) (fun b => track3 (K b))

theorem universal (hε : 0 < ε) : ∃ F : ℕ, 0 < F ∧ All F ε := by
  obtain ⟨T,ht⟩ := finite (show 0 < ε^2/21 by positivity)
  obtain ⟨F,hF,hc⟩ := cover T
  let : NeZero F := ⟨hF.ne'⟩
  refine ⟨F,hF,?_⟩
  intro Q n _ _ w h
  obtain ⟨i,hi,ha⟩ := key hc (3*Q)
  have a := estimates w h hε ht (Nat.divisors_subset_of_dvd (NeZero.ne _) hi) ha
  unfold Panel at a
  rw [mk1 i hi,mk2 i hi,mk3 i hi] at a
  exact ⟨encode i hi h,a⟩


end
end Linnik2.Hazel.Violet
end
/- HazelData -/
section
namespace Linnik2.Hazel.Violet
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}


def allRows (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) : Row n :=
  ⟨g1 n h (Briar.Violet.fullGrid n h) b,g2 n h (Briar.Violet.fullGrid n h) b,g3 n h (Briar.Violet.fullGrid n h) b⟩

theorem menu (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (P : I → ∀ n, Row n),
     ∀ {Q n : ℕ} [NeZero Q] [NeZero n], Wide (3*Q) n →
       ∀ h : Nat.Coprime 3 Q, ∃ K : (ZMod Q)ˣ → I,
          (𝔼 b, (allRows n h b).diff (P (K b) n)) ≤ ε := by
  obtain ⟨F,_,hF⟩ := universal (show 0 < ε/3 by positivity)
  refine ⟨Key F,inferInstance,choices,?_⟩
  intro Q n _ _ w h
  obtain ⟨K,u,v,a⟩ := hF w h
  refine ⟨K,?_⟩
  rw [show ε = ε/3 + ε/3 + ε/3 by ring]
  simp only [Row.diff,expect_add_distrib]
  exact add_le_add (add_le_add u v) a


end
end Linnik2.Hazel.Violet
end
end

/- Ymallow -/
section
/- MallowLinear -/
section
namespace Linnik2.Briar.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}


open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}


variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)


open Heron (Pack)


def schedule (D : Grid Q) (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ)
    (f g e : Fin n → ℝ) : ℝ :=
  c₀*mass n h b + c₁*p1 n h b D f + c₂*p1 n h b D g +
    c₃*p2 n h b D f + c₄*p3 n h b D f + c₅*p2 n h b D e

theorem invoice (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) (v f g e : Fin n → ℝ)
    (hF : ∀ i j k l, (gather n v i j k l).four ≤ c₀ +
      c₁*(gather n f i j k l).one + c₂*(gather n g i j k l).one +
      c₃*(gather n f i j k l).two + c₄*(gather n f i j k l).three +
      c₅*(gather n e i j k l).two) :
    yield4 n h b v ≤ schedule n h b (fullGrid n h) c₀ c₁ c₂ c₃ c₄ c₅ f g e := by
  refine (value_le n h b hF).trans_eq ?_
  simp only [value_add,value_scale,value_const,first_mean,second_mean,third_mean,schedule]


end
end Linnik2.Briar.Violet
end
/- MallowPetals -/
section
namespace Linnik2.Briar.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}


open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}


variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)


open Heron (Pack)


open Heron
variable (a V x : ℝ) (f : Fin n → ℝ)

theorem invoice4 :
    yield4 n h b f ≤ schedule n h b (fullGrid n h)
      (Petal.constant a V x) (4*Petal.entry a V x) (2*(V+x^2))
      (6*(a^2-x^2)) (4*(a-x)) 1
      (displaced n a f) (residual n 0 (V+a^2) f)
      (residual n (a-x) (V+x^2) f) := by
  apply invoice
  intro i j k l
  have ht := Petal.quartic (gather n f i j k l) a V x
  refine ht.trans_eq ?_
  have hz : gather n (residual n 0 (V+a^2) f) i j k l =
      (gather n f i j k l).sq.center (V+a^2) := by
    simp only [gather,Pack.center,Pack.sq,residual,sub_zero]
  rw [hz]
  change _ = Petal.constant a V x + 4*Petal.entry a V x * ((gather n f i j k l).center a).one +
    2*(V+x^2)*((gather n f i j k l).sq.center (V+a^2)).one +
    6*(a^2-x^2)*((gather n f i j k l).center a).two +
    4*(a-x)*((gather n f i j k l).center a).three +
    1*(((gather n f i j k l).center (a-x)).sq.center (V+x^2)).two
  ring


end
end Linnik2.Briar.Violet
end
/- MallowForm -/
section
namespace Linnik2.Briar.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}


open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}


def Form.score (L : Form n) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (D : Grid Q) : ℝ :=
  L.base*mass n h b + pairK L.one (g1 n h D b) +
    pairK L.two (g2 n h D b) + pairK L.three (g3 n h D b)

theorem score_eq (D : Grid Q) (b : (ZMod Q)ˣ) (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ)
    (f g e : Fin n → ℝ) :
    Form.score (form c₀ c₁ c₂ c₃ c₄ c₅ f g e) h b D =
    schedule n h b D c₀ c₁ c₂ c₃ c₄ c₅ f g e := by
  unfold Form.score pairK
  simp only [form,add_mul,expect_add_distrib,mul_assoc,←mul_expect,schedule,p1,p2,p3]
  ring


end
end Linnik2.Briar.Violet
end
/- MallowThrees -/
section
namespace Linnik2.Briar.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}


open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}


variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)


open Heron (Pack)


open Heron
variable (a : ℝ) (f : Fin n → ℝ)

theorem invoice3 (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    yield4 n h b f ≤ schedule n h b (fullGrid n h)
      (a^3) (3*a^2) 0 (3*a) 1 0 (displaced n a f) 0 0 := by
  apply invoice
  intro i j k l
  refine ((gather n f i j k l).second (gather_valid n f hf ..) a).trans_eq ?_
  simp only [Heron.triple,zero_mul,add_zero,mul_one,one_mul]
  rfl

theorem invoice_other (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    yield4 n h b f ≤ schedule n h b (fullGrid n h)
      (a-3*a^2+3*a^3) ((1-3*a)^2) 0 (9*a-3) 3 0 (displaced n a f) 0 0 := by
  apply invoice
  intro i j k l
  refine ((gather n f i j k l).third (gather_valid n f hf ..) a).trans_eq ?_
  simp only [other,zero_mul,add_zero,mul_one]
  rfl


end
end Linnik2.Briar.Violet
end
/- MallowSheet -/
section
namespace Linnik2.Briar.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}


open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}


open Heron

theorem active.cost {v : Fin n → ℝ} {L : Form n} (hu : active v L)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) :
    yield4 n h b v ≤ Form.score L h b (fullGrid n h) := by
  rcases hu with ⟨a,V,x,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · rw [stencil4,score_eq]
    exact invoice4 ..
  · rw [stencil3,score_eq]
    exact invoice3 _ _ _ _ _ hv
  rw [stencilC,score_eq]
  exact invoice_other _ _ _ _ _ hv

end
end Linnik2.Briar.Violet
end
end

/- Yfits -/
section
/- CanopyColumn -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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

variable {Q : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {x : (ZMod Q)ˣ}

theorem blocked (u : Fin d → ℝ) (hu : valid u) : Briar.Violet.yield4 d h x u ≤ Briar.Violet.mass d h x := by
  refine Briar.Violet.value_le _ _ _ ?_
  intro i j k l
  change u i * u j * u k * u l ≤ 1
  have hi := hu.2 i
  have hj := hu.2 j
  have hk := hu.2 k
  have hl := hu.2 l
  have hy := (mul_le_of_le_one_left hj.1 hi.2).trans hj.2
  have hz := (mul_le_of_le_one_left hk.1 hy).trans hk.2
  exact (mul_le_of_le_one_left hl.1 hz).trans hl.2

end Offer

end
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- CanopyLook -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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

lemma unit_entry (d : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) :
    Briar.Violet.mass d h b = pairK 1 (Hazel.Violet.allRows d h b).u := by
  have ha := Briar.Violet.first_mean d h b 1
  simpa [gather,Heron.Pack.one,show ((1:ℝ)+1+1+1)/4=1 by norm_num,
    Hazel.Violet.allRows,pairK,p1,Briar.Violet.value_const] using (show Briar.Violet.mass d h b =
        Briar.Violet.value d h b (fun i j k l => (gather d 1 i j k l).one) from by
      simp [gather,Heron.Pack.one,show ((1:ℝ)+1+1+1)/4=1 by norm_num,Briar.Violet.value_const]).trans ha

theorem row_gap (d : ℕ) (h : Nat.Coprime 3 Q) (b b' : (ZMod Q)ˣ) :
    Briar.Violet.mass d h b - Briar.Violet.mass d h b' ≤ gap (Hazel.Violet.allRows d h b).u (Hazel.Violet.allRows d h b').u := by
  rw [unit_entry,unit_entry d h b']
  simpa only [one_mul] using pair_gap (f := 1) (K := 1) (fun _ => by simp)
    (Hazel.Violet.allRows d h b).u (Hazel.Violet.allRows d h b').u


end
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- CanopyForm -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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

theorem folded (L : Form d) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) :
    Briar.Violet.Form.score L h b (Briar.Violet.fullGrid d h) =
      pairK (fun i => L.base + L.one i) (Hazel.Violet.allRows d h b).u +
      pairK L.two (Hazel.Violet.allRows d h b).v + pairK L.three (Hazel.Violet.allRows d h b).w := by
  rw [Briar.Violet.Form.score,unit_entry]
  simp only [Hazel.Violet.allRows,pairK,Pi.one_apply,one_mul,add_mul,expect_add_distrib,mul_expect]

theorem Small.control {L : Form d} (hl : Small K L) (h : Nat.Coprime 3 Q)
    (b b' : (ZMod Q)ˣ) :
    Briar.Violet.Form.score L h b (Briar.Violet.fullGrid d h) - Briar.Violet.Form.score L h b' (Briar.Violet.fullGrid d h) ≤
      K * (Hazel.Violet.allRows d h b).diff (Hazel.Violet.allRows d h b') := by
  rw [folded,folded L h b',Row.diff,mul_add,mul_add]
  convert add_le_add (add_le_add
    (pair_gap hl.first (Hazel.Violet.allRows d h b).u (Hazel.Violet.allRows d h b').u)
    (pair_gap hl.second (Hazel.Violet.allRows d h b).v (Hazel.Violet.allRows d h b').v))
    (pair_gap hl.third (Hazel.Violet.allRows d h b).w (Hazel.Violet.allRows d h b').w) using 1
  ring

def CoversAll (h : Nat.Coprime 3 Q) (u : Fin d → ℝ) (L : Form d) :=
  ∀ b : (ZMod Q)ˣ, Briar.Violet.yield4 d h b u ≤ Briar.Violet.Form.score L h b (Briar.Violet.fullGrid d h)

lemma covers_active {L : Form d} {u : Fin d → ℝ} (hu : valid u) (ha : active u L) :
    CoversAll h u L := fun b => Briar.Violet.active.cost ha hu.2 h b

def Fits (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (K : ℝ) (u : Fin d → ℝ) (c : ℝ) :=
  Briar.Violet.mass d h b ≤ c ∨ ∃ L : Form d, CoversAll h u L ∧ Small K L ∧
    Briar.Violet.Form.score L h b (Briar.Violet.fullGrid d h) ≤ c

theorem mass_move (hK : 1 ≤ K) (h : Nat.Coprime 3 Q) (b b' : (ZMod Q)ˣ) :
    Briar.Violet.mass d h b ≤ Briar.Violet.mass d h b' + K * (Hazel.Violet.allRows d h b).diff (Hazel.Violet.allRows d h b') := by
  rw [add_comm,←sub_le_iff_le_add]
  exact (row_gap _ _ _ _).trans (((Hazel.Violet.allRows d h b).u_bound _).trans
    (le_mul_of_one_le_left (Row.diff_nn ..) hK))

theorem Fits.move (hK : 1 ≤ K) {u : Fin d → ℝ} (hu : valid u) (hc : Fits h b' K u c) :
    Briar.Violet.yield4 d h b u ≤ c + K * (Hazel.Violet.allRows d h b).diff (Hazel.Violet.allRows d h b') := by
  rcases hc with hc|⟨L,ha,hl,hc⟩
  · exact (Offer.blocked _ hu).trans ((mass_move hK h b b').trans (add_le_add hc le_rfl))
  exact (ha b).trans ((sub_le_iff_le_add'.mp (Small.control hl h b b')).trans
    (add_le_add hc le_rfl))


end
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- KatsuraCard -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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

open Mulberry (Gauge)

lemma Fits.more {u : Fin d → ℝ} (h₀ : Fits h b K u c) (he : c ≤ t) :
    Fits h b K u t := by
  rcases h₀ with h₀|⟨L,hl,hk,hg⟩
  · exact Or.inl (h₀.trans he)
  exact Or.inr ⟨L,hl,hk,hg.trans he⟩


end
end Linnik2.Finch.Gannet.Canopy.Violet
end
end

/- Ymixing -/
section
/- CanopyRoute -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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
    (fun b => F b + R * (Hazel.Violet.allRows d h b).diff z) univ_nonempty)

theorem route (h : Nat.Coprime 3 Q) (F : (ZMod Q)ˣ → ℝ) (hR : 0 ≤ R)
    (z : Row d) (b : (ZMod Q)ˣ) :
    F (chooseRow h F R z) + R * (Hazel.Violet.allRows d h b).diff (Hazel.Violet.allRows d h (chooseRow h F R z)) ≤
    F b + 2*R * (Hazel.Violet.allRows d h b).diff z := by
  have hm := (Classical.choose_spec (exists_min_image (univ : Finset (ZMod Q)ˣ)
    (fun x => F x + R * (Hazel.Violet.allRows d h x).diff z) univ_nonempty)).2 b (mem_univ b)
  change F (chooseRow h F R z) + R * (Hazel.Violet.allRows d h (chooseRow h F R z)).diff z ≤ _ at hm
  have ht := mul_le_mul_of_nonneg_left
    (via (Hazel.Violet.allRows d h b) (Hazel.Violet.allRows d h (chooseRow h F R z)) z) hR
  linarith only [hm,ht]

end
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- CanopyMix -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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

end
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- CanopyMatch -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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

theorem Mix.cross [NeZero d] (hc : Mix d h b' M' K c) (hK : 1 ≤ K)
    (ha : Weave.At v r₀ (posts M)) (hs : M' ⊆ M) (hδ : 0 < δ) (hf : fence hδ ∈ M)
    (b : (ZMod Q)ˣ) :
    (∑ i, Briar.Violet.yield4 d h b (v i)*r₀ i) ≤
      c + 4.09754*K * (Hazel.Violet.allRows d h b).diff (Hazel.Violet.allRows d h b') +
      δ*4.09754 * Briar.Violet.mass d h b := by
  obtain ⟨T,ht,hn,hc⟩ := hc v r₀ (shrink ha hs)
  have hm := Briar.Violet.mass_nn d h b
  have hz := mul_nonneg (zero_le_one.trans hK) ((Hazel.Violet.allRows d h b).diff_nn (Hazel.Violet.allRows d h b'))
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
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- CanopyBlends -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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

theorem blend_cost [NeZero d] (hK : 1 ≤ K) (F : (ZMod Q)ˣ → ℝ) (T : I → Row d)
    (M : I → Finset Label) (ht : (𝔼 x, F x) ≤ A * (𝔼 x, Briar.Violet.mass d h x) + ε)
    (hi : ∃ f : (ZMod Q)ˣ → I, (𝔼 x, (Hazel.Violet.allRows d h x).diff (T (f x))) ≤ η)
    (hm : ∀ i, let x := chooseRow h F (4.09754*K) (T i)
          Mix d h x (M i) K (F x)) (hδ : 0 < δ) :
    Weave.Violet.Estimate h d (posts (joined M hδ)) (A + δ*4.09754) (ε + 2*(4.09754*K)*η) 0 := by
  have hK' := zero_le_one.trans hK
  obtain ⟨f,hf⟩ := hi
  refine ⟨fun x => F x + 2*(4.09754*K) * (Hazel.Violet.allRows d h x).diff (T (f x)) +
      δ*4.09754*Briar.Violet.mass d h x,?_,?_⟩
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
     A * (𝔼 b, Briar.Violet.mass q.factorial (M.co q) b) + ε) ∧
  ∀ x : ∀ q, (ZMod (M.base q))ˣ, ∃ S : Finset Label, ∀ᶠ q in atTop,
    Mix q.factorial (M.co q) (x q) S K (M.price q (x q))

def MixedPlan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : Accounts) (K : ℝ), Accounts.Varied M A ε K


end
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- CanopyMixed -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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
theorem MixedPlan.rates (hp : MixedPlan A) (ht : 0 < t) : Weave.Violet.Rates (A + t*4.09754) := by
  intro ε hε
  obtain ⟨M,K,hK,hc,ha⟩ := hp _ (half_pos hε)
  have h₀ : 0 < K := zero_lt_one.trans_le hK
  let δ := ε / 2 / (2*(4.09754*K))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ε/2 + 2*(4.09754*K)*δ = ε := by unfold δ; field_simp; ring
  obtain ⟨I,hI,T,hT⟩ := Linnik2.Hazel.Violet.menu hδ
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
      let H := (D.product D).filter (fun d => d.1 ≠ d.2 ∧ h d % 3 = 0)
      (∑ d ∈ H, R N (h d)) ≤ (15/8 : ℝ)*(N : ℝ)*(∑ d ∈ H, singular (h d))
) := by
  obtain ⟨t,ht,he⟩ : ∃ t : ℝ, 0 < t ∧ A+t*4.09754 < 7/8 := ⟨(7/8-A)/5,by linarith,by linarith⟩
  exact (h.rates ht).frozen (by positivity) he




end
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- CanopyPool -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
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
variable {ρ} {F G : Signal} {C : Clash}

theorem pool {M : Finset Label} {L : I → Tool} (hl : ∀ i, (L i).tag ∈ M)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hc : (∑ i, a i * (L i).tag.price) ≤ c)
    (hf : ∀ u : Fin d → ℝ, fair u → Fits h b K u (∑ i, a i * (L i).tag.test d u)) :
    Mix d h b M K c :=
  blend (L:=fun i => (L i).tag) hl a ha hc
    (fun u hu => sum_nonneg fun i _ => mul_nonneg (ha i) ((L i).safe u hu)) hf


end
end Linnik2.Finch.Gannet.Canopy.Violet
end
end

/- Ybanyan -/
section
/- BanyanBoost -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
open Linnik2.Blue Linnik2.Briar Linnik2.Heron
variable {Q d n k : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {b : (ZMod Q)ˣ}
variable {K c m r s t x : ℝ} {u : Fin d → ℝ}
namespace Banyan
open Linnik2.Finch.Gannet.Canopy.Banyan

theorem covers (hu : valid u) (m r : ℝ) : CoversAll h u (shape u m r) := by
  intro b
  rw [shape,Briar.Violet.score_eq]
  apply Briar.Violet.invoice
  intro i j k l
  let y := gather d u i j k l
  refine (y.fourth (gather_valid d u hu.2 ..) m r).trans_eq ?_
  change _ = m^3+(1-3*m+r)*r/2 + (3*m^2+(1-3*m-r)/2)*(y.center m).one +
    ((3*m-1)/2-r)*(y.sq.center (m-r)).one + (3*m-9/8)*(y.center m).two +
    1*(y.center m).three + 1/2*(y.boosted.center (3*m/2-r)).two
  ring


end Banyan
end
end Linnik2.Finch.Gannet.Canopy.Violet
end
/- BanyanChoice -/
section
namespace Linnik2.Finch.Gannet.Canopy.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
open Linnik2.Blue Linnik2.Briar Linnik2.Heron
variable {Q d n k : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {b : (ZMod Q)ˣ}
variable {K c m r s t x : ℝ} {u : Fin d → ℝ}
namespace Banyan
open Linnik2.Finch.Gannet.Canopy.Banyan
open Mulberry

variable (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

def read (L : Form d) := Briar.Violet.Form.score L h b (Briar.Violet.fullGrid d h)

def chosen (u : Fin d → ℝ) (x : ℝ) :=
  let m := plain d u
  let s := squared d u - m^2
  read h b (stencil4 u m s (m*x))

def best (u : Fin d → ℝ) :=
  let m := plain d u
  let V := squared d u
  min (Briar.Violet.mass d h b)
    (min (min (chosen h b u 0) (chosen h b u 0.16))
      (min (min (chosen h b u 0.33) (chosen h b u 0.5))
        (min (read h b (stencil3 u m))
          (min (read h b (stencilC u m)) (read h b (shape u m (m-V)))))))

lemma minFits {x y : ℝ} (he : Fits h b K u x) (hf : Fits h b K u y) :
    Fits h b K u (min x y) := by
  rcases min_choice x y with z|z
  · rw [z];exact he
  rw [z];exact hf

lemma choice (hu : valid u) (hx : |x| ≤ 1) : Fits h b 200 u (chosen h b u x) := by
  obtain ⟨hm,hs,_⟩ := moments hu
  exact Or.inr ⟨_,covers_active hu (.inl ⟨_,_,_,rfl⟩),
    Limited.small4 hu hm hs ((Limited.mul hm hx).trans (by norm_num)),le_rfl⟩

theorem best_fits (hu : valid u) : Fits h b 200 u (best h b u) := by
  obtain ⟨hm,_,hr⟩ := moments hu
  unfold best
  refine minFits h b (.inl le_rfl) (minFits h b (minFits h b ?_ ?_)
    (minFits h b (minFits h b ?_ ?_) (minFits h b ?_ (minFits h b ?_ ?_))))
  · exact choice h b hu (by norm_num)
  · exact choice h b hu (by norm_num)
  · exact choice h b hu (by norm_num)
  · exact choice h b hu (by norm_num)
  · exact .inr ⟨_,covers_active hu (.inr (.inl ⟨_,rfl⟩)),Limited.small3 hu hm,le_rfl⟩
  · exact .inr ⟨_,covers_active hu (.inr (.inr ⟨_,rfl⟩)),Limited.smallC hu hm,le_rfl⟩
  exact .inr ⟨_,covers hu _ _,small hu hm hr,le_rfl⟩


end Banyan
end
end Linnik2.Finch.Gannet.Canopy.Violet
end
end

/- Ymenu -/
section
namespace Linnik2.Violet
open Finset Real Arcade GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
variable {Q n : ℕ} [NeZero Q]

def window (b : (ZMod Q)ˣ) (i j k l : Fin n) : ℝ :=
  if Caper.disp (Q:=3) i j k l = 0 then 3*baseWeight Q (b.val+Caper.disp i j k l) else 0

lemma port_eq (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (i j k l : Fin n) :
    Briar.Violet.port n h b i j k l = window b i j k l := by
  rw [Briar.Violet.port_formula,window,Caper.disp,Caper.disp,←add_sub_assoc,←add_sub_assoc,←add_assoc]

lemma window_nn (b : (ZMod Q)ˣ) (i j k l : Fin n) : 0 ≤ window b i j k l := by
  unfold window baseWeight
  split_ifs <;> positivity

end
end Linnik2.Violet
/- RedwoodSlot -/
section
namespace Linnik2.Redwood.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather Point)
open Briar.Violet (value mass fullGrid score_eq)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

lemma cost_eq (A : Point n) : cost (Linnik2.Violet.window b) A = value n h b A := by
  simp only [value,Linnik2.Violet.port_eq,cost,avg4]

lemma evaluate (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) (f g e : Fin n → ℝ) :
    Linnik2.Finch.Gannet.Canopy.Violet.Banyan.read h b (Briar.form a₀ a₁ a₂ a₃ a₄ a₅ f g e) =
    cost (Linnik2.Violet.window b) (recipe a₀ a₁ a₂ a₃ a₄ a₅ f g e) := by
  rw [Linnik2.Finch.Gannet.Canopy.Violet.Banyan.read,score_eq,cost_eq h]
  unfold recipe
  simp only [Briar.Violet.value_add,Briar.Violet.value_const,Briar.Violet.value_scale,Briar.Violet.first_mean,
    Briar.Violet.second_mean,Briar.Violet.third_mean,Briar.Violet.schedule]


end
end Linnik2.Redwood.Violet
end
/- RedwoodPicks -/
section
namespace Linnik2.Redwood.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather Point)
open Briar.Violet (value mass fullGrid score_eq)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

lemma three_use : Linnik2.Finch.Gannet.Canopy.Violet.Banyan.read h b (Briar.stencil3 u m) =
    cost (Linnik2.Violet.window b) (slice u Pack.three) := by
  rw [Briar.stencil3,evaluate]
  congr 1
  funext i j k l
  simp only [recipe,slice,gather,Briar.displaced,Pack.one,Pack.two,Pack.three]
  ring

lemma other_use : Linnik2.Finch.Gannet.Canopy.Violet.Banyan.read h b (Briar.stencilC u m) =
    cost (Linnik2.Violet.window b) (slice u topC) := by
  rw [Briar.stencilC,evaluate]
  congr 1
  funext i j k l
  simp only [recipe,slice,gather,Briar.displaced,topC,Pack.one,Pack.two,Pack.three]
  ring

lemma sharp_use : Linnik2.Finch.Gannet.Canopy.Violet.Banyan.read h b (Banyan.shape u m r) =
    cost (Linnik2.Violet.window b) (slice u Pack.sharp) := by
  rw [Banyan.shape,evaluate]
  congr 1
  funext i j k l
  rw [slice,Pack.centered_sharp _ m r]
  simp only [recipe,gather,Briar.displaced,Banyan.boost,Pack.one,Pack.two,Pack.three,
    Pack.leaf,Pack.center,Pack.boosted]
  ring


end
end Linnik2.Redwood.Violet
end
/- RedwoodFourth -/
section
namespace Linnik2.Redwood.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather Point)
open Briar.Violet (value mass fullGrid score_eq)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

lemma four_use : Linnik2.Finch.Gannet.Canopy.Violet.Banyan.read h b (Briar.stencil4 u m s z) =
    cost (Linnik2.Violet.window b) (slice u (fun x => top4 x (m-z))) := by
  rw [Briar.stencil4,evaluate]
  congr 1
  funext i j k l
  rw [slice,←fourth_formula m s z]
  simp only [recipe,gather,Briar.displaced,Briar.residual,Pack.center,Pack.sq,sub_zero]

lemma base_use :
    mass n h b = cost (Linnik2.Violet.window b) (1 : Point n) := by
  rw [cost_eq h,mass]


end
end Linnik2.Redwood.Violet
end
/- RedwoodMenu -/
section
namespace Linnik2.Redwood.Violet
open Finset Real Aster Juniper
open scoped BigOperators Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable {p n Q : ℕ} [NeZero p] (w : Plot)
open Heron
variable {x : Pack} {t a b c : ℝ}
open Briar (gather Point)
open Briar.Violet (value mass fullGrid score_eq)
open Linnik2.Blue Linnik2.Finch.Gannet.Canopy
open Cinnamon (avg4)
variable [NeZero Q] (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
variable (u : Fin n → ℝ) (m s r z : ℝ)

theorem menu_eq :
    Linnik2.Finch.Gannet.Canopy.Violet.Banyan.best h b u = menu (Linnik2.Violet.window b) u := by
  simp only [Linnik2.Finch.Gannet.Canopy.Violet.Banyan.best,Linnik2.Finch.Gannet.Canopy.Violet.Banyan.chosen,menu,item,base_use,three_use,other_use,sharp_use,four_use]

end
end Linnik2.Redwood.Violet
end
end

/- Yplan -/
section
namespace Linnik2.Violet
open Finset Real Filter Blue Kiln Arcade
open Finch.Gannet.Canopy
open Clip (Order)
open scoped BigOperators Classical
noncomputable section
variable {Q n : ℕ} [NeZero Q] {A ε c : ℝ}

theorem applyAt (T : ∀ n, Order n) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)
    (hw : (T n).Approved (window b) c) :
    Finch.Gannet.Canopy.Violet.Mix n h b (Order.labels T) 200 c := by
  apply Finch.Gannet.Canopy.Violet.pool (L:=Order.group T)
    (fun i => mem_image_of_mem (fun j => (Order.group T j).tag) (mem_univ i)) (Order.rates T n)
    (Order.rates_nn T n) (Order.quote T hw)
  intro u hu
  refine Finch.Gannet.Canopy.Violet.Fits.more
    (Finch.Gannet.Canopy.Violet.Banyan.best_fits h b hu.1) ?_
  rw [Redwood.Violet.menu_eq]
  exact Order.cap T hw u hu

def Plan (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ M : Accounts,
    ∀ᶠ q in atTop, (𝔼 b, M.price q b) ≤ A*(𝔼 b, Briar.Violet.mass q.factorial (M.co q) b) + ε ∧
      ∀ b, ∃ T : Order q.factorial, T.Approved (window b) (M.price q b)

theorem Plan.mix (hp : Plan A) : Finch.Gannet.Canopy.Violet.MixedPlan A := by
  intro ε hε
  obtain ⟨M,hM⟩ := hp ε hε
  refine ⟨M,200,by norm_num,hM.mono (fun _ e => e.1),?_⟩
  intro x
  let G (q n : ℕ) (T : Order n) := T.Approved (window (x q)) (M.price q (x q))
  let T (n : ℕ) := Classical.epsilon (G (indexAt n) n)
  refine ⟨Order.labels T,?_⟩
  filter_upwards [hM,eventually_gt_atTop 1] with q hq hq'
  apply applyAt T
  change G q _ (Classical.epsilon (G (indexAt q.factorial) _))
  rw [indexAt_fact hq']
  exact Classical.epsilon_spec (hq.2 (x q))

def volume (n d : ℕ) [NeZero d] :=
  𝔼 a : (ZMod d)ˣ, Cinnamon.avg4 (window (n:=n) a)

lemma volume_mass (n : ℕ) (h : Nat.Coprime 3 Q) :
    (𝔼 a, Briar.Violet.mass n h a) = volume n Q := by
  simp only [Briar.Violet.mass,volume,Briar.Violet.value,Cinnamon.avg4,port_eq,Pi.one_apply,one_mul]

def PriceAt (n Q : ℕ) [NeZero Q] (z : ℝ) :=
  ∃ F : (ZMod Q)ˣ → ℝ, (𝔼 b, F b) ≤ z ∧ ∀ b, ∃ T : Order n, T.Approved (window b) (F b)

def Criterion (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ Q : ℕ, ∀ [NeZero Q],
    Shell (rack q) Q → PriceAt q.factorial Q (A*volume q.factorial Q+ε)

theorem Criterion.plan (h : Criterion A) : Plan A := by
  intro ε hε
  choose D hs using Redwood.base_exists
  let (q : ℕ) : NeZero (D q) := (hs q).1
  let co := fun q => (hs q).2.1
  have sh : ∀ᶠ q : ℕ in atTop, Shell (rack q) (D q) :=
    (eventually_ge_atTop 3).mono (fun q hq => (hs q).2.2 hq)
  let C (q : ℕ) := PriceAt q.factorial (D q) (A * volume q.factorial (D q)+ε)
  let F (q : ℕ) : (ZMod (D q))ˣ → ℝ := if e : C q then e.choose else 0
  refine ⟨⟨D,fun _ => inferInstance,co,sh,F⟩,?_⟩
  filter_upwards [h ε hε,sh] with q hm ht
  have e : C q := hm (D q) ht
  change (𝔼 b, F q b) ≤ A*(𝔼 b, Briar.Violet.mass q.factorial (co q) b)+ε ∧
    ∀ b, ∃ T : Order q.factorial, T.Approved (window b) (F q b)
  rw [volume_mass]
  simp only [F,dite_eq_left e]
  exact e.choose_spec

end
end Linnik2.Violet
end
