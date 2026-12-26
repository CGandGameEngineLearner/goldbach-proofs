import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.V01
-- SPDX-License-Identifier: Apache-2.0
/-
Source: Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual,
contributed by @quietsmile, commit c2bccb448e7789569ae89675e0cd08da77cf2cee.
VioletMenu, VioletReduction, VioletProjection.
Regrouped proof sections and shared their local declarations. The ledger
is imported through the compatible short-variance modules.
-/

namespace Linnik2.Violet.Clip
section
/- Yclip -/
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
end
section
/- Yroof -/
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
end
section
/- Ymarginal -/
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
end
section
/- Ytransfer -/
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
end
section
/- Yorder -/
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
end
section
/- Ylayer -/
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
end
end Linnik2.Violet.Clip

namespace Linnik2.Hazel.Violet
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section
variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

section
/- Ygrid HazelWalk -/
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
section
/- HazelKey -/
variable {p F : ℕ} [NeZero p] [NeZero F]

theorem window (h : p ∣ Q) (a : ZMod Q) (d e : ℕ) (x : ZMod Q) :
    tint a (Briar.band Q d e p.divisors) x =
    tint (-(-(reduce h a))) (Briar.band p d e p.divisors) (reduce h x) := by
  rw [neg_neg]
  simp only [tint,project h,map_add,map_sub]

end
section
/- HazelRows -/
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
section
/- HazelCosts -/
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
section
/- HazelPanel -/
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
section
/- HazelMenu -/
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
section
/- HazelData -/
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
end
end Linnik2.Hazel.Violet

namespace Linnik2.Briar.Violet
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

section
/- Ymallow MallowLinear -/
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
section
/- MallowPetals -/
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
section
/- MallowForm -/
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
section
/- MallowThrees -/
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
section
/- MallowSheet -/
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
end
end Linnik2.Briar.Violet

namespace Linnik2.Finch.Gannet.Canopy.Violet
section
/- Yfits CanopyColumn -/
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
end
section
/- CanopyLook -/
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
end
section
/- CanopyForm -/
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
end
section
/- KatsuraCard -/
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
end
section
/- Ymixing CanopyRoute -/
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
end
section
/- CanopyMix -/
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
end
section
/- CanopyMatch -/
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
end
section
/- CanopyBlends -/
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
end
section
/- CanopyMixed -/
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
end
section
/- CanopyPool -/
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
end
section
/- Ybanyan BanyanBoost -/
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
end
section
/- BanyanChoice -/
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
end
end Linnik2.Finch.Gannet.Canopy.Violet

namespace Linnik2.Violet
open Finset Real Arcade GBLin GBLin.Alias GBLin.AliasPack GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
variable {Q n : ℕ} [NeZero Q]

/- Ymenu -/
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

section
/- RedwoodSlot -/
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
section
/- RedwoodPicks -/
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
section
/- RedwoodFourth -/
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
section
/- RedwoodMenu -/
theorem menu_eq :
    Linnik2.Finch.Gannet.Canopy.Violet.Banyan.best h b u = menu (Linnik2.Violet.window b) u := by
  simp only [Linnik2.Finch.Gannet.Canopy.Violet.Banyan.best,Linnik2.Finch.Gannet.Canopy.Violet.Banyan.chosen,menu,item,base_use,three_use,other_use,sharp_use,four_use]

end
end
end Linnik2.Redwood.Violet

namespace Linnik2.Violet
section
/- Yplan -/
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
end
section
/- Ytail -/
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade

def charge (q : ℕ) : ℕ := if q % 3=0 then 4 else 1
def support (H q : ℕ) :=
  if H.factorial % q ≠ 0 then charge q * Redwood.grain q else 0

theorem tail_bill : Sumac.test (support 127) = 678875054 := by decide +kernel

end
section
/- Ysmall -/
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical
noncomputable section
open Avenue
variable {S : Finset ℕ}

def part (q : ℕ) := (charge q : ℝ) * tailMoment q 2

lemma full127 (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ q < 16384 ∧
    ¬q ∣ Nat.factorial 127) : (∑ q ∈ S, part q) ≤ 0.000678875054 := by
  have hg (q) (hq : q ∈ S) : good q = true :=
    (good_iff q).mpr ⟨(h q hq).2.2.1,(h q hq).1,(h q hq).2.1⟩
  have hs : S ⊆ oddSquarefreeDenominators 16383 := by
    rw [head_eq]
    exact fun q hq => mem_filter.mpr ⟨mem_range.mpr (h q hq).2.2.1,hg q hq⟩
  have hr (q) (hq : q ∈ S) : part q ≤ (support 127 q:ℝ)/1000000000000 := by
    have hn : (Nat.factorial 127) % q ≠ 0 :=
      fun e => (h q hq).2.2.2 (Nat.dvd_of_mod_eq_zero e)
    rw [support,ite_eq_left hn,Nat.cast_mul,part,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Redwood.grain_bound (hg q hq)) (Nat.cast_nonneg _)
  refine (sum_le_sum hr).trans ?_
  have hc : ∑ q ∈ S, support 127 q ≤ Sumac.test (support 127) := by
    rw [Sumac.test_eq]
    exact sum_le_sum_of_subset_of_nonneg hs (by intros;omega)
  rw [←sum_div,←Nat.cast_sum]
  rw [tail_bill] at hc
  exact (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (by norm_num)).trans
    (by norm_num)

lemma tail127 (h : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ ¬q ∣ Nat.factorial 127) :
    (∑ q ∈ S, part q) ≤ 0.0024518 := by
  rw [←sum_filter_add_sum_filter_not S (· < 16384)]
  have ha : (∑ q ∈ S.filter (· < 16384), part q) ≤ 0.000678875054 :=
    full127 fun q hq => by
      obtain ⟨hm,hl⟩ := mem_filter.mp hq
      obtain ⟨ho,hs,ht⟩ := h q hm
      exact ⟨ho,hs,hl,ht⟩
  let T := S.filter (¬ · < 16384)
  have hb := Redwood.large_fourth (S:=T)
    (fun q hq => ⟨(h q (mem_filter.mp hq).1).1,(h q (mem_filter.mp hq).1).2.1⟩)
    (fun q hq => Nat.le_of_not_lt (mem_filter.mp hq).2)
  have hc : ∑ q ∈ T, part q ≤ 4*(∑ q ∈ T, tailMoment q 2) := by
    rw [mul_sum]
    refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_right ?_ (tailMoment_nonneg _ _)
    simp only [charge]
    split <;> norm_num
  exact (add_le_add ha (hc.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))).trans (by norm_num)

end
end
section
/- Yvolume -/
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Caper (disp)
open Cinnamon (avg4)
open Redwood (corr subwide)
open scoped BigOperators Classical
noncomputable section
variable {n Q d : ℕ} [NeZero d] [NeZero Q]

lemma cut_three (b : (ZMod d)ˣ) (i j k l : Fin n) :
    window b i j k l + Caper.window b i j k l + Caper.window (-b) k l i j =
    3*baseWeight d (b.val+disp i j k l) := by
  have hq (m : ℕ) : disp (Q:=m) k l i j = -disp i j k l := by unfold disp; abel
  have h : ∀ x : ZMod 3,
      (x=0 ∧ x≠1 ∧ -x≠1) ∨ (x≠0 ∧ x=1 ∧ -x≠1) ∨ (x≠0 ∧ x≠1 ∧ -x=1) := by decide
  simp only [window,Caper.window,hq,Units.val_neg,←neg_add,Caper.weight_neg]
  rcases h (disp i j k l) with ⟨a,b',c⟩|⟨a,b',c⟩|⟨a,b',c⟩
  · rw [ite_eq_left a,ite_eq_right b',ite_eq_right c,add_zero,add_zero]
  · rw [ite_eq_right a,ite_eq_left b',ite_eq_right c,zero_add,add_zero]
  rw [ite_eq_right a,ite_eq_right b',ite_eq_left c,zero_add,zero_add]

lemma avg_three (n : ℕ) (b : (ZMod d)ˣ) :
    avg4 (window (n:=n) b) + avg4 (Caper.window (n:=n) b) + avg4 (Caper.window (n:=n) (-b)) =
      3*corr n b := by
  rw [←Caper.reflect_avg (Caper.window (n:=n) (-b))]
  simp only [avg4,corr,←expect_add_distrib,cut_three,←mul_expect]

theorem exact_volume [NeZero n] (h : Wide (3*d) n) :
    volume n d = 4*Redwood.energy (3*d) - 3*Redwood.energy d := by
  have he : (𝔼 b : (ZMod d)ˣ, avg4 (Caper.window (n:=n) (-b))) = Redwood.volume n d :=
    Fintype.expect_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have ha := expect_congr (s:=univ) (t:=univ) rfl (fun b _ => avg_three n (d:=d) b)
  rw [expect_add_distrib,expect_add_distrib,he,←mul_expect,
    Redwood.energy_formula (subwide h (dvd_mul_left d 3))] at ha
  change volume n d + Redwood.volume n d + Redwood.volume n d = 3*Redwood.energy d at ha
  linarith only [ha,Redwood.exact_volume h]

lemma sum_part (hd : Nat.Coprime 3 d) :
    ∑ q ∈ (3*d).divisors, part q = 4*Redwood.energy (3*d) - 3*Redwood.energy d := by
  have hd' : (3*d).divisors.filter (fun q => ¬3 ∣ q) = d.divisors := by
    ext q
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,_⟩,hc⟩
      exact ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr hc).symm.dvd_of_dvd_mul_left h,NeZero.ne _⟩
    · rintro ⟨h,_⟩
      exact ⟨⟨h.trans (dvd_mul_left d 3),NeZero.ne _⟩,
        fun hh => Nat.prime_three.coprime_iff_not_dvd.mp hd (hh.trans h)⟩
  have e (q : ℕ) : part q =
      4*tailMoment q 2 - (if ¬3 ∣ q then 3*tailMoment q 2 else 0) := by
    simp only [part,charge,←Nat.dvd_iff_mod_eq_zero]
    by_cases h : 3 ∣ q <;> simp [h]
    ring
  simp only [e,sum_sub_distrib,←sum_filter,hd',←mul_sum,Redwood.energy]

theorem series [NeZero n] (h : Wide (3*d) n) :
    volume n d = ∑ q ∈ (3*d).divisors, part q := by
  rw [exact_volume h,sum_part (Nat.coprime_of_squarefree_mul h.sq)]

theorem monotone [NeZero n] (h : Wide (3*Q) n) (hz : d ∣ Q) :
    volume n d ≤ volume n Q := by
  have hd := Nat.mul_dvd_mul_left 3 hz
  rw [series h,series (subwide h hd)]
  exact sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd (NeZero.ne _) hd)
    fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (tailMoment_nonneg q 2)

theorem shifted [NeZero n] (h : Wide (3*Q) n) (hd : Redwood.All127 d) (hz : d ∣ Q) :
    volume n Q - volume n d ≤ 0.0024518 := by
  have hh := Nat.mul_dvd_mul_left 3 hz
  rw [series h,series (subwide h hh),←sum_sdiff_eq_sub (Nat.divisors_subset_of_dvd (NeZero.ne _) hh)]
  apply tail127
  intro q hq
  obtain ⟨hu,hv⟩ := mem_sdiff.mp hq
  have hr := Nat.dvd_of_mem_divisors hu
  have hs := subwide h hr
  refine ⟨hs.odd,hs.sq,fun hf => hv (Nat.mem_divisors.mpr ⟨?_,NeZero.ne _⟩)⟩
  by_cases h3 : 3 ∣ q
  · obtain ⟨r,hr'⟩ := h3
    subst q
    exact Nat.mul_dvd_mul_left 3 (Redwood.divisor h hd (NeZero.ne _)
      (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hr) ((dvd_mul_left r 3).trans hf))
  exact (Redwood.divisor h hd (NeZero.ne _)
    ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hr) hf).trans
      (dvd_mul_left _ _)

end
end
section
/- Ystar -/
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Cinnamon (avg4 time)
open Mint (Legal R105 expn)
open Mint.Violet (four yes score)
open Caper (clockKey valid35 disp lower star_total reflect_avg Shape)
open scoped BigOperators Classical
noncomputable section
variable {n d : ℕ} [NeZero d]

def gain : ℝ := 82944/96775

lemma gain_pos : 0 < gain := by norm_num [gain]

def cell (z : R105) (i j k l : Fin n) :=
  (four z (time 12 i) (time 12 j) (time 12 k) (time 12 l) : ℝ)

lemma cell_table : ∀ (b : ZMod 35) (r : R105), yes (clockKey b) r =
    if r.val % 3 = 0 ∧ (b+(r.val : ZMod 35)).val.Coprime 35 then 1 else 0 := by
  decide +kernel

lemma on_table (b : ZMod 35) (r : R105) :
    (if lower (by decide : 3 ∣ 105) r = 0 then
      3*baseWeight 35 (b+lower (by decide : 35 ∣ 105) r) else 0) =
    (105/24:ℝ)*yes (clockKey b) r := by
  have he {d : ℕ} (h : d ∣ 105) : lower h r = (↑r.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    exact map_natCast _ _
  have hu (z : ZMod 35) : IsUnit z ↔ z.val.Coprime 35 := by
    rw [←ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
  simp only [he,cell_table,baseWeight,hu,show Nat.totient 35 = 24 by decide,
    ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num <;> tauto

lemma window35 (b : (ZMod 35)ˣ) (i j k l : Fin n) :
    window b i j k l = (105/24:ℝ)*cell (clockKey b.val) i j k l := by
  have lo {d : ℕ} (h : d ∣ 105) :
      lower h (disp i j k l) = disp i j k l := by
    simp only [lower,disp,spark,map_add,map_sub,map_pow,map_ofNat]
  have he := on_table b.val (disp i j k l)
  simp only [lo] at he
  rw [window,he]
  simp only [disp,Caper.small_spark,cell,four]

def diff (he : 35 ∣ d) (b : (ZMod d)ˣ) (i j k l : Fin n) :=
  window b i j k l - window (ZMod.unitsMap he b) i j k l
def frame (he : 35 ∣ d) (b : (ZMod d)ˣ) (i : Fin n) :=
  score (clockKey (ZMod.unitsMap he b).val) (time 12 i)

lemma window_left (b : (ZMod d)ˣ) (i j k l : Fin n) :
    window b j i k l = window b i j k l := by
  simp only [window,disp,add_comm (spark j) (spark i)]
  rfl

lemma window_right (b : (ZMod d)ˣ) (i j k l : Fin n) :
    window b i j l k = window b i j k l := by
  simp only [window,disp,sub_right_comm _ (spark l) (spark k)]
  rfl

lemma charge_window (g : Fin n → ℝ) (b : (ZMod d)ˣ) :
    Caper.charge g (window b) = 𝔼 i, g i * Caper.star (window b) i := by
  have h (D : Shape n) (he : ∀ i j k l, D j i k l = D i j k l) :
      avg4 (fun i j k l => g j*D i j k l) = avg4 (fun i j k l => g i*D i j k l) := by
    unfold avg4
    rw [expect_comm]
    exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
      expect_congr rfl fun l _ => congrArg (g i * ·) (he i j k l)
  have a := h (window b) (window_left b)
  have c := h (fun i j k l => window b k l i j) (fun i j k l => window_right b k l i j)
  have u := reflect_avg (fun i j k l => g k * window b i j k l)
  have v := reflect_avg (fun i j k l => g l * window b i j k l)
  unfold avg4 at a c u v
  simp only [Caper.charge,avg4,Caper.star,add_mul,mul_add,expect_add_distrib,mul_expect,
    mul_left_comm (g _ ) (2:ℝ)]
  simp only [←mul_expect] at a c u v
  simp only [←mul_expect]
  linarith only [a,c,u,v]

lemma charge_diff (he : 35 ∣ d) (g : Fin n → ℝ) (b : (ZMod d)ˣ) :
    Caper.charge g (diff he b) = 𝔼 i, g i *
      (Caper.star (window b) i - Caper.star (window (ZMod.unitsMap he b)) i) := by
  have ht : Caper.charge g (diff he b) =
      Caper.charge g (window b) - Caper.charge g (window (ZMod.unitsMap he b)) := by
    simp only [Caper.charge,avg4,diff,mul_sub,expect_sub_distrib]
  rw [ht,charge_window,charge_window]
  simp only [mul_sub,expect_sub_distrib]

variable [NeZero n]

lemma cell_mean (hn : 12 ∣ n) (z : R105) (i : Fin n) :
    Caper.star (cell z) i = 2*Mint.Violet.counts z (time 12 i) / 12^3 := by
  let F (j k l : Fin 12) := ((four z (time 12 i) j k l:ℝ)+four z k l (time 12 i) j)
  change 2*(𝔼 j : Fin n, 𝔼 k : Fin n, 𝔼 l : Fin n, F (time 12 j) (time 12 k) (time 12 l)) = _
  have he (j k) := Cinnamon.time_mean hn (F j k)
  have ht (j) := Cinnamon.time_mean hn (fun k => 𝔼 l, F j k l)
  simp only [he,ht]
  rw [Cinnamon.time_mean hn (fun j => 𝔼 k, 𝔼 l, F j k l)]
  simp only [F,Mint.Violet.counts,expect_eq_sum_div_card,card_univ,Fintype.card_fin,Nat.cast_ofNat,←sum_div]
  ring

theorem star35 (hn : 12 ∣ n) (b : (ZMod 35)ˣ) (i : Fin n) :
    gain*Caper.star (window b) i = score (clockKey b.val) (time 12 i) + 4 := by
  have hs : Caper.star (window b) i = 105/24 * Caper.star (cell (clockKey b.val)) i := by
    simp only [Caper.star,window35,←mul_add,←mul_expect]
    ring
  rw [hs,cell_mean hn,score,gain]
  ring

def total (n : ℕ) (b : (ZMod d)ˣ) := gain * avg4 (window (n:=n) b)
def firstMarginal (b : (ZMod d)ˣ) (i : Fin n) :=
  gain * Caper.star (window b) i - 4*total n b
def excess (he : 35 ∣ d) (b : (ZMod d)ˣ) (i : Fin n) :=
  firstMarginal b i - frame he b i

lemma first_zero (b : (ZMod d)ˣ) :
    (𝔼 i : Fin n, firstMarginal b i) = 0 := by
  simp only [firstMarginal,total,expect_sub_distrib,expect_const univ_nonempty,
    ←mul_expect,star_total]
  ring

lemma clock_zero (hn : 12 ∣ n) {z : R105} (hz : Legal z) :
    (𝔼 i : Fin n, score z (time 12 i)) = 0 := by
  obtain ⟨e,a,ha⟩ := Mint.Violet.score_exists hz.1 hz.2.1 hz.2.2
  rw [Cinnamon.time_mean hn (score z)]
  refine (Fintype.expect_equiv (Equiv.subRight a) _ (Mint.Violet.core e) ha).trans ?_
  simp only [Mint.Violet.core,expect_eq_sum_div_card,←sum_div,←Int.cast_sum,Mint.Violet.stem_zero,
    Int.cast_zero,zero_div]

theorem total35 (hn : 12 ∣ n) (b : (ZMod 35)ˣ) : total n b = 1 := by
  have h := first_zero (n:=n) b
  simp only [firstMarginal,star35 hn,expect_sub_distrib,expect_add_distrib,
    expect_const univ_nonempty,clock_zero hn (valid35 b)] at h
  linarith only [h]

omit [NeZero d] in
lemma frame_zero (hn : 12 ∣ n) (he : 35 ∣ d) (b : (ZMod d)ˣ) :
    (𝔼 i : Fin n, frame he b i) = 0 :=
  clock_zero hn (valid35 _)

omit [NeZero d] in
lemma frame_sq (hn : 12 ∣ n) (he : 35 ∣ d) (b : (ZMod d)ˣ) :
    (𝔼 i : Fin n, frame he b i ^ 2) = 2726592 / (12 * 2765^2) := by
  have hz := valid35 (ZMod.unitsMap he b)
  obtain ⟨e,a,ha⟩ := Mint.Violet.score_exists hz.1 hz.2.1 hz.2.2
  simp only [frame,ha]
  rw [Cinnamon.time_mean hn (fun i => Mint.Violet.core e (i-a)^2)]
  rw [Fintype.expect_equiv (Equiv.subRight a) (fun i => Mint.Violet.core e (i-a)^2) (fun i => Mint.Violet.core e i^2) (fun _ => rfl)]
  simp only [Mint.Violet.core,expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_pow,←sum_div,←Int.cast_pow,←Int.cast_sum,Mint.Violet.square_stem]
  norm_num

lemma scaled_floor (h : Wide (3*d) n) (he : 35 ∣ d) (hn : 12 ∣ n) :
    1 ≤ gain * volume n d := by
  have ht : gain * volume n 35 = 1 := by
    rw [volume,mul_expect]
    exact (expect_congr rfl (fun b _ => total35 hn b)).trans (expect_const univ_nonempty _)
  exact ht.ge.trans (mul_le_mul_of_nonneg_left (monotone h he) gain_pos.le)

end
end
section
/- Ysheet -/
open Finset Real Aster Juniper
open GBLin GBLin.Alias GBLin.AliasPack Arcade
open Caper (disp)
open Cinnamon (avg4)
open Briar (Point)
open Redwood (modulus units natural_eq layer layer_mean diluted charge_mean apart ValidPrice down drift extras extras_eq)
open scoped BigOperators Classical
noncomputable section
variable {p n Q d m : ℕ} [NeZero Q] [NeZero d] [NeZero m] (w : Plot)

lemma split_window (hd : d ∣ Q) (hm : m ∣ Q) (hc : d.Coprime m) (he : Q = d*m)
    (b : (ZMod Q)ˣ) (i j k l : Fin n) :
    window b i j k l = window (ZMod.unitsMap hd b) i j k l *
      baseWeight m ((ZMod.unitsMap hm b).val+disp i j k l) := by
  subst Q
  simp only [window,WheelCRT.baseWeight_mul hc,down]
  split <;> ring

theorem sheet (hd : d ∣ Q) (hm : modulus w ∣ Q)
    (hc : d.Coprime (modulus w)) (he : Q = d*modulus w) (b : (ZMod Q)ˣ) :
    window (n:=n) b = layer w (window (ZMod.unitsMap hd b)) (drift w n)
      (natural w (units w (ZMod.unitsMap hm b))) := by
  funext i j k l
  rw [split_window hd hm hc he,layer,Redwood.drift,natural_eq]

def newWindow (n : ℕ) (a : (ZMod d)ˣ) (t : w.Space) :=
  layer w (window a) (drift w n) (diluted w t)

def error (n : ℕ) (a : (ZMod d)ˣ) (t : w.Space) :=
  Redwood.charge w (window a) (drift w n) t

variable (hd : d ∣ Q) (hm : modulus w ∣ Q) (hc : d.Coprime (modulus w))
variable (he : Q = d*modulus w)

lemma new_mass (n : ℕ) (d : ℕ) [NeZero d] :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, avg4 (newWindow w n a t)) = volume n d := by
  simp only [newWindow,layer_mean,volume]

include hd hm hc he in
lemma natural_mass (n : ℕ) :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, avg4 (layer w (window a) (drift w n) (natural w t))) =
      volume n Q := by
  rw [←apart w hd hm hc]
  exact expect_congr rfl fun b _ => congrArg avg4 (sheet w hd hm hc he b).symm

include hd hm hc he in
theorem mean_error (n : ℕ) :
    (𝔼 a : (ZMod d)ˣ, 𝔼 t, error w n a t) = volume n Q - center w*volume n d := by
  simp only [error,charge_mean,expect_sub_distrib,←mul_expect,natural_mass w hd hm hc he]
  rfl

variable {B ε z : ℝ}
theorem price (hd : d ∣ Q) (hm : modulus w ∣ Q)
    (hc : d.Coprime (modulus w)) (he : Q = d*modulus w)
    (F : (ZMod d)ˣ → w.Space → ℝ)
    (hf : ∀ a t, ValidPrice (newWindow w n a t) (F a t))
    (hb : (𝔼 a, 𝔼 t, F a t)+2.440955*(volume n Q - center w*volume n d) ≤ z) :
    PriceAt n Q z := by
  let X (a : (ZMod d)ˣ) (t : w.Space) := F a t+2.440955*error w n a t
  refine ⟨fun b => X (ZMod.unitsMap hd b) (units w (ZMod.unitsMap hm b)),?_,?_⟩
  · rw [apart w hd hm hc X]
    simpa only [X,expect_add_distrib,←mul_expect,mean_error w hd hm hc he] using hb
  intro b
  let a := ZMod.unitsMap hd b
  let t := units w (ZMod.unitsMap hm b)
  rw [sheet w hd hm hc he]
  exact Clip.compare w _ _ t (window_nn _) (hf a t)

def Reserve (w : Plot) (n d : ℕ) [NeZero d] (B ε : ℝ) :=
  ∃ F : (ZMod d)ˣ → w.Space → ℝ,
    (∀ a t, ValidPrice (newWindow w n a t) (F a t)) ∧
    (𝔼 a, 𝔼 t, F a t) ≤ B*volume n d + ε

theorem to_price (hz : d ∣ Q) (hs : Squarefree Q)
    (hv : 1 ≤ Clip.normFactor*volume n d) (hu : volume n Q - volume n d ≤ 0.0024518)
    (hc : 1-0.00134 ≤ center (extras Q d)) (h : Reserve (extras Q d) n d 0.868437 ε) :
    PriceAt n Q (0.874999*volume n Q+ε) := by
  obtain ⟨F,hf,hb⟩ := h
  have he := extras_eq hz hs
  have hx : d.Coprime (modulus (extras Q d)) :=
    Nat.coprime_of_squarefree_mul (he ▸ hs : Squarefree (d*modulus (extras Q d)))
  have hm : modulus (extras Q d) ∣ Q := (dvd_mul_left _ d).trans (dvd_of_eq he.symm)
  exact price _ hz hm hx he F hf (Clip.bound hv hb hu hc)

end
end
section
/- Yfinish -/
open Finset Real Aster Juniper
open Blue Kiln Blue.Lathe Arcade Filter
open Redwood (core core_std core_full All127 standard divides extras has_35 extras_high min_level)
open scoped BigOperators Classical
noncomputable section
variable {n Q d : ℕ} [NeZero d] [NeZero Q] {A ε : ℝ}

def Bound (d : ℕ) [NeZero d] (B : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℕ in atTop, ∀ (Q : ℕ) [NeZero Q], Shell (rack q) Q →
    Reserve (extras Q d) q.factorial d B ε

lemma Bound.ready (h : Bound d 0.868437) (hs : standard d) (hd : All127 d) :
    Criterion 0.874999 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop 12,h ε hε] with q hq hn ht
  intro Q _ s
  have hw := Weave.wide s
  have hz := divides hs hq s
  have hi := shifted hw hd hz
  have hl := scaled_floor (Redwood.subwide hw (Nat.mul_dvd_mul_left 3 hz)) (has_35 hd)
    (Nat.dvd_factorial (by decide : 0 < 12) hn)
  exact to_price hz s.sq hl hi (min_level _ (extras_high hw hd hz)) (ht Q s)

theorem Bound.frozen (h : Bound core 0.868437) :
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
) :=
  (h.ready core_std core_full).plan.mix.frozen (by norm_num) (by norm_num)

end
end
end Linnik2.Violet

namespace Linnik2.Locust.Violet
section
/- Yread LocustWindow -/
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

def wideWindow (x : ZMod Q) : Point n :=
  fun i j k l => if disp (Q:=3) i j k l = 0 then 3*baseWeight Q (x+disp i j k l) else 0

lemma same (a : (ZMod Q)ˣ) : wideWindow (n:=n) a.val = window a := rfl

lemma lands_window (hd : d ∣ Q) (i j k l : Fin n) :
    Lands hd (fun x => wideWindow x i j k l) (fun y => wideWindow y i j k l) := by
  have h := (weighted hd).shift (disp i j k l)
  rw [down_disp] at h
  unfold wideWindow
  by_cases hc : disp (Q:=3) i j k l = 0
  · simp only [hc,ite_true]
    exact h.mul 3
  simp only [ite_eq_right hc]
  exact Lands.project hd (fun _ => 0)

def read (A : Point n) : Coherent where
  val _ _ x := Redwood.cost (wideWindow x) A
  map h := by
    unfold Redwood.cost Cinnamon.avg4
    apply averaged
    intro i
    apply averaged
    intro j
    apply averaged
    intro k
    apply averaged
    intro l
    exact (lands_window h i j k l).mul (A i j k l)

lemma over_a (h : b ∣ d) (A : Point n) (a : (ZMod d)ˣ) :
    (read A).drop h a.val = Redwood.cost (window a) A -
      Redwood.cost (window (ZMod.unitsMap h a)) A := rfl

end
end
section
/- LocustJoin -/
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

lemma joint_window (hd : d ∣ Q) (hr : r ∣ Q)
    (hc : d.Coprime r) (he : Q = d*r) (x : ZMod Q) (i j k l : Fin n) :
    wideWindow x i j k l = wideWindow (down hd x) i j k l *
      baseWeight r (down hr x + disp i j k l) := by
  subst Q
  have h := WheelCRT.baseWeight_mul hc (x + disp i j k l)
  change baseWeight _ _ = baseWeight d (down hd (x+disp i j k l)) *
    baseWeight r (down hr (x+disp i j k l)) at h
  rw [map_add,map_add,down_disp,down_disp] at h
  simp only [wideWindow,h]
  split <;> ring

lemma unpack_window (hc : d.Coprime (modulus w)) (a : ZMod d) (u : Juniper.Keys w)
    (i j k l : Fin n) :
    wideWindow (unpack w hc a u) i j k l =
      wideWindow a i j k l * full w (Redwood.drift w n i j k l) u := by
  rw [joint_window (left d (modulus w)) (right d (modulus w)) hc rfl,unpack,
    (joined _ _ _).1,(joined _ _ _).2,add_comm _ (disp i j k l),Redwood.split_weight,map_add]
  simp only [RingEquiv.apply_symm_apply,Pi.add_apply,Redwood.full,Redwood.drift]

end
end
section
/- LocustTransfer -/
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

lemma pointwise (hc : d.Coprime (modulus w)) (a : (ZMod d)ˣ) (t : w.Space) :
    newWindow w n a t = fun i j k l =>
      project w (fun x => wideWindow (unpack w hc a.val x) i j k l) t := by
  funext i j k l
  simp only [unpack_window, project_mul, same]
  rfl

end
end
section
/- LocustCompare -/
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

def bill (hb : b ∣ d) (A : Point n) (a : (ZMod d)ˣ) (t : w.Space) :=
  Redwood.cost (newWindow w n a t) A - Redwood.cost (window (ZMod.unitsMap hb a)) A

lemma project_drop (hc : d.Coprime (modulus w)) (hb : b ∣ d)
    (A : Point n) (a : (ZMod d)ˣ) (t : w.Space) :
    project w (fun x => (read A).drop (hb.trans (left d (modulus w))) (unpack w hc a.val x)) t =
      bill w hb A a t := by
  unfold Coherent.drop
  simp only [old_point w hb hc a.val,read]
  rw [subtract w (fun x => Redwood.cost (wideWindow (unpack w hc a.val x)) A),
    project_cost w (fun x => wideWindow (unpack w hc a.val x)),bill,pointwise w hc]
  rfl

end
end
section
/- LocustSavings -/
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)

lemma reduces (hc : d.Coprime (modulus w)) (hb : b ∣ d) (A : Point n) :
    (𝔼 a, 𝔼 t, bill w hb A a t^2) ≤
      𝔼 z, baseWeight d (down (left d (modulus w)) z) *
        (read A).drop (hb.trans (left d (modulus w))) z^2 := by
  rw [←average_mix w hc (fun z => (read A).drop (hb.trans (left d (modulus w))) z^2)]
  refine expect_le_expect fun a _ => ?_
  simp_rw [←project_drop w hc hb A a]
  exact Redwood.contraction ..

theorem reduction (hd : d ∣ Q) (hb : b ∣ d) (hs : Squarefree Q)
    (R : J → ℕ) [∀ j, NeZero (R j)]
    (hR : ∀ j, b * R j ∣ d) (hc : ∀ j, b.Coprime (R j))
    (hp : Pairwise fun i j => (R i).Coprime (R j)) (A : Point n) :
    (𝔼 a, 𝔼 t, bill (Redwood.extras Q d) hb A a t^2) ≤
      Kiln.cost d * ((read A).residual (hb.trans hd) - ∑ j, (read A).removed b (R j)) := by
  suffices ∀ (v : Plot), Q = d*modulus v →
      (𝔼 a, 𝔼 t, bill v hb A a t^2) ≤
        Kiln.cost d * ((read A).residual (hb.trans hd) - ∑ j, (read A).removed b (R j)) from
      this _ (Redwood.extras_eq hd hs)
  intro v he
  subst Q
  exact (reduces v (Nat.coprime_of_squarefree_mul hs) hb A).trans
    ((read A).restrict hd hb R (fun i => (hR i).trans hd) hc hp)

end
end
section
/- Yband LocustStripe -/
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}

def flagged (A : Point n) : Point n := fun i j k l =>
  if disp (Q:=3) i j k l = 0 then A i j k l * 3 else 0

lemma read_eq (A : Point n) (x : ZMod Q) :
    (read A).val Q x =
    𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, flagged A i j k l * baseWeight Q (x+disp i j k l) := by
  simp only [read,Redwood.cost,Cinnamon.avg4,wideWindow,flagged,ite_mul,mul_ite,zero_mul,
    mul_zero,mul_assoc]

lemma band_point (A : Point n) (h : b ∣ Q) (x : ZMod Q) :
    (((read A).drop h x:ℝ):ℂ) =
      𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, (flagged A i j k l:ℂ) * (residual h (x+disp i j k l):ℂ) := by
  have he (i j k l : Fin n) : residual h (x+disp i j k l) =
      baseWeight Q (x+disp i j k l) - baseWeight b (down h x + disp i j k l) := by
    unfold Arcade.residual
    rw [map_add,down_disp]
  simp only [Coherent.drop,read_eq,he,Complex.ofReal_sub,Arcade.real_mean,Complex.ofReal_mul,
    mul_sub,expect_sub_distrib]

end
end
section
/- LocustExpansion -/
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}

lemma band_rep (h : b ∣ Q) (hs : Squarefree Q) (A : Point n) (x : ZMod Q) :
    (((read A).drop h x:ℝ):ℂ) =
      compose Q (Q.divisors \ b.divisors) (band Q (flagged A)) x := by
  rw [band_point]
  have hd : Q.divisors \ b.divisors ⊆ Q.divisors := sdiff_subset
  simp only [residual_eq h hs,crop hd,mul_sum,expect_sum_comm]
  refine sum_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
  simp only [Arcade.tone,pow_zero,mul_one,slotChar_add (Nat.dvd_of_mem_divisors (hd hr)),
    band,mul_expect,expect_mul]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => by ring

theorem exact_sum (h : b ∣ Q) (hs : Squarefree Q) (A : Point n) :
    (read A).residual h = ∑ r ∈ Q.divisors \ b.divisors, energy (band Q (flagged A)) r := by
  have he := exact_energy (S:=Q.divisors \ b.divisors) hs sdiff_subset (band Q (flagged A))
  simp only [←band_rep h hs,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  exact he

end
end
section
lemma color_filter (x : ZMod 3) :
    (if x = 0 then (3:ℂ) else 0) =
      1 + ZMod.stdAddChar x + ZMod.stdAddChar ((2:ZMod 3)*x) := by
  rw [two_mul,show x+x = -x by fin_cases x <;> decide,add_inverse]
  by_cases he : x = 0
  · simp [he]
    norm_num
  rw [ite_eq_right he,cancel_color _ he]

end
section
/- LocustBand -/
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}

omit [NeZero r] in
lemma flag_point (hr : r ∣ Q) (a : ℕ) (A : Point n) (i j k l : Fin n) :
    (flagged A i j k l:ℂ) * slotChar r a (disp (Q:=Q) i j k l) =
      (A i j k l:ℂ) * slotChar r a (disp (Q:=3*Q) i j k l) +
      ((A i j k l:ℂ) * slotChar (3*r) (Butternut.lift r a 1) (disp (Q:=3*Q) i j k l)) +
      ((A i j k l:ℂ) * slotChar (3*r) (Butternut.lift r a 2) (disp (Q:=3*Q) i j k l)) := by
  have hg := Nat.mul_dvd_mul_left 3 hr
  have hv : (flagged A i j k l:ℂ) = (A i j k l:ℂ) *
      (if disp (Q:=3) i j k l = 0 then (3:ℂ) else 0) := by
    unfold flagged
    split <;> simp
  have hc := slot_cast (right 3 Q) hr a (disp (Q:=3*Q) i j k l)
  change slotChar r a (down (right 3 Q) (disp i j k l)) = _ at hc
  rw [down_disp] at hc
  have he (s : ℕ) : slotChar 3 s (disp (Q:=3*Q) i j k l) =
      ZMod.stdAddChar ((s:ZMod 3)*disp i j k l) := by
    rw [slotChar_std (left 3 Q),←down_disp (left 3 Q)]
  rw [hv,color_filter,hc,Butternut.split hg,Butternut.split hg,he,he,Nat.cast_one,
    one_mul,Nat.cast_ofNat]
  ring

omit [NeZero r] in
lemma flag_band (hr : r ∣ Q) (a : ℕ) (A : Point n) :
    band Q (flagged A) r a = band (3*Q) A r a +
      band (3*Q) A (3*r) (Butternut.lift r a 1) +
      band (3*Q) A (3*r) (Butternut.lift r a 2) := by
  simp only [band,flag_point hr,expect_add_distrib]

end
end
end Linnik2.Locust.Violet

namespace Linnik2.Locust.Violet
/- Ypiece -/
lemma phase_delta (x y z : ℝ) :
    ‖(x:ℂ) + y + z‖ ^ 2 = Butternut.Violet.delta x y z := by
  rw [←Complex.ofReal_add,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold Butternut.Violet.delta
  ring

end Linnik2.Locust.Violet

namespace Linnik2.Locust.Violet
open Finset Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped Classical BigOperators
noncomputable section
variable {Q d b r t n : ℕ} [NeZero Q] [NeZero d] [NeZero b] [NeZero r] [NeZero t]
variable {I J : Type} [Fintype I] [Fintype J]
variable {hd : d ∣ Q} {F : ZMod Q → ℝ} {G : ZMod d → ℝ}
open Briar (Point)
open Caper (disp)
open Linnik2.Violet (window newWindow)
open Aster Juniper
open Redwood (modulus project full diluted erase)
variable (w : Plot)
open scoped ComplexConjugate
variable {a : ℕ}
open Linden (letter dot size single double third)
variable (p q f g : Row n)
variable [NeZero n]

section
/- LocustRate -/
omit [NeZero r] in
theorem weigh_rate (hw : Wide (3*Q) n) (hr : r ∣ Q) (a : ℕ) :
    weigh (n:=n) (fun A => ‖band Q (flagged A) r a‖^2) = Butternut.Violet.factor n (3*Q) r a := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have h := Butternut.at_lift hw he a
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) := at_sym p q f g hq a
  simp only [weigh,probe0,probe1,probe2,probe3,flag_band hr,ez,ee,one_line,
    line_atom,h.left.first,h.mid.first,h.right.first,polar_zero,Butternut.Violet.factor,Butternut.Violet.flow]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,phase_delta]

end
section
/- LocustBalance -/
variable {S : Finset ℕ} {U V : Point n → ℝ}

omit [NeZero r] in
lemma weigh_energy (hw : Wide (3*Q) n) (hr : r ∣ Q) :
    weigh (n:=n) (fun A => energy (band Q (flagged A)) r) =
      Butternut.Violet.block n (3*Q) r := by
  unfold Arcade.energy Butternut.Violet.block
  simp only [div_eq_inv_mul,weigh_mul,weigh_sum,weigh_rate hw hr]

end
section
/- LocustFrequency -/
variable {S : Finset ℕ} {U V : Point n → ℝ}
variable (σ : Equiv.Perm (Fin n))

def channel (Q n : ℕ) [NeZero Q] (r a : ℕ) : Point n →ₗ[ℝ] ℂ where
  toFun A := band Q (flagged A) r a
  map_add' A B := by
    have he (i j k l : Fin n) : flagged (A+B) i j k l =
        flagged A i j k l + flagged B i j k l := by
      unfold flagged
      split <;> simp [add_mul]
    simp only [band,he,Complex.ofReal_add,add_mul,expect_add_distrib]
  map_smul' x A := by
    have he (i j k l : Fin n) : flagged (x • A) i j k l =
        x*flagged A i j k l := by
      unfold flagged
      split <;> simp [mul_assoc]
    simp only [band,he,Complex.ofReal_mul,Complex.real_smul,RingHom.id_apply,mul_assoc,
      ←mul_expect]

def piece (Q : ℕ) [NeZero Q] (r : ℕ) :=
  scaled σ (fun A => Arcade.energy (band Q (flagged A)) r)

omit [NeZero r] in
lemma piece_le (hw : Wide (3*Q) n) (hr : r ∣ Q) :
    piece σ Q r ≤ Butternut.Violet.block n (3*Q) r := by
  rw [piece,←weigh_energy hw hr]
  simp only [Arcade.energy,div_eq_inv_mul,scale_mul,scale_sum,weigh_mul,weigh_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => scaled_le σ (channel Q n r a))
    (by positivity)

end
section
/- LocustSplitCost -/
variable {S : Finset ℕ} {U V : Point n → ℝ}
variable (σ : Equiv.Perm (Fin n))
open Redwood (core)

omit [NeZero n] in
lemma scale_residual (hw : Wide (3*Q) n) (hb : b ∣ Q) :
    scaled σ (fun A => (read A).residual hb) =
      ∑ r ∈ Q.divisors \ b.divisors, piece σ Q r := by
  have hs := hw.sq.squarefree_of_dvd (right 3 Q)
  simp only [exact_sum hb hs,scale_sum,piece]

omit [NeZero n] in
theorem smooth_bound (hw : Wide (3*Q) n) (hd : d ∣ Q) (hb : b ∣ d)
    (R : J → ℕ) [∀ j, NeZero (R j)]
    (hR : ∀ j, b * R j ∣ d) (hc : ∀ j, b.Coprime (R j))
    (hp : Pairwise fun i j => (R i).Coprime (R j)) :
    (𝔼 a, 𝔼 t, scaled σ (fun A => bill (Redwood.extras Q d) hb A a t^2)) ≤
    Kiln.cost d * ((∑ r ∈ Q.divisors \ b.divisors, piece σ Q r) -
      ∑ j, scaled σ (fun A => (read A).removed b (R j))) := by
  have hs := hw.sq.squarefree_of_dvd (right 3 Q)
  have he := scale_mono σ (reduction hd hb hs R hR hc hp)
  simpa only [scale_mul,scale_sub,scale_avg,scale_sum,scale_residual σ hw] using he

end
end
end Linnik2.Locust.Violet

namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]

/- Yrun MerantiTriple -/
def valueAt (f : ℕ → ℕ → α) (r : ℕ) :=
  ((f 3 3 + (f 3 (3+r) + f 3 (3+r))) +
   (f (3+r) (3+r) + (f (3+r) (3+2*r) + f (3+r) (3+2*r))) +
   (f (3+2*r) (3+2*r) + (f (3+2*r) 3 + f (3+2*r) 3))) -
   (f 3 3 + f 3 3 + f 3 3)

def target (r h : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  valueAt (fun a b => exactCorr (3*r) h a b t) r

end
end Linnik2.Meranti.Violet

namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable {v : ℕ} {R : Finset I} {i : I → ℕ}
variable [NeZero w] [NeZero m]

/- MerantiQuick -/
def quick (w r h : ℕ) : Bar w (3*r) := valueAt (fastCorr (3*r) h) r

lemma holds_quick [NeZero r] (h : ℕ) :
    Holds (quick w r h) (target r h) :=
  let a := fun x y => fast_corr (w:=w) (m:=3*r) h x y
  let b := fun x y => (a x x).add ((a x y).add (a x y))
  (((b 3 (3+r)).add (b (3+r) (3+2*r))).add (b (3+2*r) 3)).sub
    (((a 3 3).add (a 3 3)).add (a 3 3))

theorem quick_eq [NeZero r] (h : ℕ) (hv : (quick w r h).valid) :
    (𝔼 t, target r h t) = ((quick w r h).value:ℂ) :=
  (holds_quick h).mean hv

end
end Linnik2.Meranti.Violet

namespace Linnik2.Meranti.Violet
open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {w m k r s x y z a b c : ℕ}
variable {I J : Type} [Fintype I] [Fintype J]
variable [NeZero m] {F G : ZMod m → ℂ}
variable (u : I → ZMod m) (d : I → ℤ)
variable [NeZero w]
variable {n : ℕ} {p q : Bar w m}
variable {α : Type} [Add α] [Sub α] [Mul α] [NatCast α]
variable {β : Type} [Add β] [Sub β] [Mul β] [NatCast β]
open Butternut (Beam twice pair act mass bin tri trans middle)
variable {l t : ℂ} {A B : Vec ℝ} {M H : Mat ℝ}
open Butternut (field point_one point_two point_three twice_size)
open Linden (single double size)
variable {e f : I → ℂ} {z₁ z₂ : ℂ}
variable (σ : Equiv.Perm I)
variable [NeZero n] {h : ℕ}

section
/- MerantiThread -/
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]

def thread (w r h : ℕ) := valueAt (common (3*r) h (orderRun (w:=w) (m:=3*r) h)) r
omit [NeZero w] in
lemma version [NeZero r] (h : ℕ) :
    thread w r h = quick w r h := by
  have e : orderRun (w:=w) (m:=3*r) h = leanRun h := by
    funext a
    rw [orderRun,snap_eq,exactRun_eq]
  rw [thread,e]
  rfl

end
section
/- Ytrace MerantiDuo -/
def Δ (n : ℕ) (e f g : Fin n → ℂ) :=
  (toll n e e + 2*toll n e f) + (toll n f f + 2*toll n f g) + (toll n g g + 2*toll n g e)

omit [NeZero n] in
lemma Δ_swap (e f g : Fin n → ℂ) : Δ n e f g = Δ n e g f := by
  unfold Δ
  rw [toll_swap e f,toll_swap f g,toll_swap g e]
  ring

omit [NeZero n] in
lemma Δ_same (e : Fin n → ℂ) : Δ n e e e = 9 * toll n e e := by unfold Δ; ring

lemma exact_target [NeZero r] (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n) (t : ZMod (3*r)) :
    target r h t = (normal h:ℂ)*Complex.ofReal (Δ n (wave n 3 t)
      (wave n (3+(r:ZMod (3*r))) t) (wave n (3+2*(r:ZMod (3*r))) t) - 3*toll n (wave n 3 t) (wave n 3 t)) := by
  simp only [target,valueAt,exact_pair hc hd,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  unfold Δ
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  unfold metric toll meanAt
  ring

end
section
/- MerantiPriced -/
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]

def rate (n Q : ℕ) [NeZero Q] (r a : ℕ) :=
  Δ n (letter n (3*Q) r a) (letter n (3*Q) (3*r) (Butternut.lift r a 1))
    (letter n (3*Q) (3*r) (Butternut.lift r a 2))

omit [NeZero n] in
lemma scaled_rate (hr : r ∣ Q) (a : ℕ) :
    scaled (finRotate n) (fun A => ‖band Q (Locust.Violet.flagged A) r a‖^2) = rate n Q r a := by
  have he := Nat.mul_dvd_mul_left 3 hr
  have hq := hr.trans (right 3 Q)
  have ee (p q f g : Row n) (s : ℕ) := at_sym p q f g he s
  have ez (p q f g : Row n) := at_sym p q f g hq a
  simp only [scaled,probe0,probe1,probe2,probe3,soft2,soft3,Locust.Violet.flag_band hr,ez,ee,one_line,
    line_atom,line_wash,polar_zero]
  simp only [polar_one]
  simp only [polar_two]
  simp only [polar_three,Locust.Violet.phase_delta]
  unfold rate Δ toll mainMix filterMix Butternut.Violet.delta
  simp only [pow_two,expect_add_distrib,←mul_expect]
  ring

end
section
/- MerantiLift -/
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]

omit [NeZero n] in
theorem priced (hr : r ∣ Q) :
    Locust.Violet.piece (finRotate n) Q r =
      (∑ a ∈ openNumerators r, rate n Q r a) / (r.totient:ℝ)^2 := by
  simp only [Locust.Violet.piece,Arcade.energy,div_eq_inv_mul,scale_mul,scale_sum,scaled_rate hr]

end
section
/- Ygross MerantiRotate -/
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]

def plain (n Q : ℕ) [NeZero Q] (r a : ℕ) :=
  toll n (letter n (3*Q) r a) (letter n (3*Q) r a)

def collect (n r : ℕ) [NeZero r] (t : ZMod (3*r)) :=
  Δ n (wave n 3 t) (wave n (3+(r:ZMod (3*r))) t) (wave n (3+2*(r:ZMod (3*r))) t) -
    3*toll n (wave n 3 t) (wave n 3 t)

omit [NeZero n] in
lemma rotate_rule [NeZero r] (hr : r ∣ Q) (t : ZMod (3*r)) :
    collect n r t =
    let a := (down (right 3 r) t).val
    if (down (left 3 r) t).val = 0 then 6*plain n Q r a else rate n Q r a - 3*plain n Q r a := by
  dsimp only [plain]
  have t0 := tap_rule (n:=n) hr t 0
  have t1 := tap_rule (n:=n) hr t 1
  have t2 := tap_rule (n:=n) hr t 2
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul,Nat.cast_ofNat] at t0 t1 t2
  rw [collect,t0,t1,t2,rate,spell hr,spell hr]
  have hg := ZMod.val_lt (down (left 3 r) t)
  generalize (down (left 3 r) t).val = j at *
  interval_cases j
  · simp only [ite_true,show 0 % 3=0 by rfl,duo_zero,Δ_same]
    ring
  · simp only [show 1 % 3 = 1 by rfl,show 2*1 % 3 = 2 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬1=0)]
  · simp only [show 2 % 3 = 2 by rfl,show 2*2 % 3 = 1 by rfl,show 0 % 3 = 0 by rfl,duo_zero,
      ite_eq_right (by decide : ¬2=0)]
    rw [Δ_swap]

end
section
/- MerantiShare -/
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]

def gross (n Q : ℕ) [NeZero Q] (r : ℕ) := ∑ a ∈ range r, rate n Q r a

omit [NeZero n] in
lemma share [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r) :
    (𝔼 t, collect n r t) = 2*gross n Q r/(3*r) := by
  simp only [rotate_rule hr]
  rw [on_product (left 3 r) (right 3 r) hp
    (fun v u => if v.val=0 then 6*plain n Q r u.val else rate n Q r u.val - 3*plain n Q r u.val)]
  rw [zavg (fun j => 𝔼 u : ZMod r, if j = 0 then 6*plain n Q r u.val else rate n Q r u.val - 3*plain n Q r u.val)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.succ_ne_zero,
    ↓reduceIte, expect_sub_distrib, ←mul_expect, Nat.cast_ofNat]
  rw [zavg (rate n Q r)]
  unfold gross
  ring

end
section
/- MerantiGross -/
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]

theorem gross_eq [NeZero r] (hr : r ∣ Q) (hp : Nat.Coprime 3 r)
    (hc : (2:ZMod (3*r))^h = 1) (hd : h ∣ n)
    (v : ℤ) (hv : (𝔼 t, target r h t) = (v:ℂ)) :
    gross n Q r = (3*r)*(v:ℝ)/(2*normal h) := by
  have e : (normal h:ℝ) * (𝔼 t, collect n r t) = (v:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_intCast,←hv]
    rw [show ((𝔼 t, collect n r t : ℝ):ℂ) =
      𝔼 t, (collect n r t:ℂ) from RCLike.ofReal_expect (K:=ℂ) _ _]
    rw [mul_expect]
    exact expect_congr rfl fun t _ => (exact_target hc hd t).symm
  rw [share hr hp] at e
  have hh := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  have hz : (normal h:ℝ) ≠ 0 := by unfold normal; positivity
  have hx : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [←e]
  field_simp

end
section
/- MerantiFibers -/
open Arcade GBLin GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Locust
open Linden (letter)
variable {Q : ℕ} [NeZero Q]

omit [NeZero n] in
lemma rate_reduce (hr : k*r ∣ Q) (a : ℕ) :
    rate n Q (k*r) (k*a) = rate n Q r a := by
  have hk := Nat.pos_of_dvd_of_pos ((left k r).trans hr) (NeZero.pos Q)
  have hj := (right k r).trans hr
  have ed : letter n (3*Q) (k*r) (k*a) = letter n (3*Q) r a := by
    ext i : 1
    simp only [letter,slotChar,Nat.cast_mul]
    rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]
  simp only [rate,spell hr,spell hj,ed]
  unfold duo
  rw [ed]

def prim (n Q : ℕ) [NeZero Q] (r : ℕ) := ∑ a ∈ openNumerators r, rate n Q r a

omit [NeZero n] in
lemma via_gcd (hr : r ∣ Q) (hk : k ∈ r.divisors) :
    prim n Q (r/k) = ∑ a ∈ range r with r.gcd a = k, rate n Q r a := by
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hk
  have hf := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hp)
  obtain ⟨s,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left s hf]
  refine sum_bij (fun a _ => k*a) ?_ ?_ ?_ (fun a _ => (rate_reduce hr a).symm)
  · simp only [openNumerators,mem_filter,mem_range,and_imp]
    intro a ha hc
    exact ⟨by gcongr,by rw [Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hf he
  · simp only [mem_filter,mem_range,and_imp]
    intro a ha he
    have hd : k ∣ a := by rw [←he]; exact Nat.gcd_dvd_right _ _
    obtain ⟨b,rfl⟩ := hd
    rw [Nat.gcd_mul_left,Nat.mul_eq_left hf.ne'] at he
    refine ⟨b,?_,rfl⟩
    exact mem_filter.mpr ⟨mem_range.mpr ((mul_lt_mul_iff_right₀ hf).mp ha),
      (show s.Coprime b from he).symm⟩

omit [NeZero n] in
theorem via_divisors (hr : r ∣ Q) :
    gross n Q r = ∑ k ∈ r.divisors, prim n Q k := by
  have hm (a : ℕ) (_ : a ∈ range r) : r.gcd a ∈ r.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,ne_zero_of_dvd_ne_zero (NeZero.ne Q) hr⟩
  rw [gross,←sum_fiberwise_of_maps_to hm,←Nat.sum_div_divisors r (prim n Q)]
  exact sum_congr rfl fun k hk => (via_gcd hr hk).symm

end
end
end Linnik2.Meranti.Violet

namespace Linnik2.Butternut.Myrtle.Violet
open Finset GBLin.Pressure
open scoped Classical BigOperators ComplexConjugate
noncomputable section
open Scaling (apply)
variable {α : Type} [Add α] [Sub α] [Neg α] [Mul α] [One α] [Scaling α]
variable {I : Type} [Fintype I]
variable {e f k : I → ℂ} {z w t : ℂ}
open Linden (dot size double third)
open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open Linden (letter orbit)
variable {Q n r a : ℕ} [NeZero Q] [NeZero n] {S : Finset ℕ}
open GBLin.AliasPack
variable {q h j d : ℕ}
open Meranti (Bar orderRun Holds walk char)

section
/- Ycoupon MyrtleTicket -/
def width (r : ℕ) := Nat.log2 (stride r ^ 8)+72
def full (r : ℕ) := Meranti.Violet.thread (width r) r (stride r)

lemma full_mean [NeZero r] (hv : (full r).valid) :
    (𝔼 t, Meranti.Violet.target r (stride r) t) = ((full r).value:ℂ) := by
  let : NeZero (width r) := ⟨by unfold width; omega⟩
  have e : full r = Meranti.Violet.quick (width r) r (stride r) := Meranti.Violet.version _
  rw [e] at hv ⊢
  exact Meranti.Violet.quick_eq _ hv

end
section
/- MyrtleTicketSum -/
lemma proof_sum (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : legit r) (hv : (full r).valid) :
    (∑ d ∈ r.divisors, Meranti.Violet.prim n Q d) * (scale r:ℝ) =
      ((3*r:ℕ):ℝ) * ((full r).value:ℝ) := by
  have ho := ((good_iff _).mp hr.1).2.1
  let : NeZero r := ⟨ho.pos.ne'⟩
  have hc : (2:ZMod (3*r))^(stride r) = 1 := by
    rw [←ord_group hr.1 hr.2,pow_orderOf_eq_one]
  have he : stride r ∣ n := by
    rw [←ord_group hr.1 hr.2]
    apply orderOf_dvd_of_pow_eq_one
    have h := w.cycle.of_dvd (Nat.mul_dvd_mul_left 3 hq)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [←Meranti.Violet.via_divisors hq,Meranti.Violet.gross_eq hq hr.2 hc he _ (full_mean hv)]
  rw [scale,Nat.cast_mul,Nat.cast_ofNat]
  have hs : 2*(Meranti.normal (stride r):ℝ) ≠ 0 := by
    have := stride_pos hr.1
    unfold Meranti.normal
    positivity
  rw [div_mul_cancel₀ _ hs,Nat.cast_mul,Nat.cast_ofNat]

end
section
/- MyrtleCondition -/
variable {L : ℕ → ℕ}

def matched (L : ℕ → ℕ) (r : ℕ) :=
  (full r).valid && (((3*r:ℕ):ℤ) * (full r).value == (tally scale L r:ℤ)) &&
    (GBLin.AliasPack.divs r).all (fun d => L d != 0)

def flag (L : ℕ → ℕ) (r : ℕ) :=
  if GBLin.AliasPack.good r && (r % 3 != 0) && (L r != 0) then
    if matched L r then 0 else 1
  else 0

def Certified (L : ℕ → ℕ) (s t : ℕ) : Prop := ∀ r, s ≤ r → r < t → flag L r = 0
lemma glue {s t u : ℕ} (a : Certified L s t) (b : Certified L t u) : Certified L s u :=
  fun r hr hr' => (lt_or_ge r t).elim (a r hr) (fun h => b r h hr')
lemma pass (s t : ℕ) (h : Avenue.run (fun i => flag L (s+i)) (t-s) = 0) :
    Certified L s t := by
  rw [Avenue.run_sum] at h
  intro x hx hy
  have hm : x-s ∈ range (t-s) := mem_range.mpr (by omega)
  have hb := (single_le_sum (f:=fun i => flag L (s+i)) (fun _ _ => Nat.zero_le _) hm).trans_eq h
  rw [Nat.add_sub_of_le hx] at hb
  exact Nat.eq_zero_of_le_zero hb

lemma matched_of (h : Certified L 0 16384) (hr : chosen L r) : matched L r = true := by
  have hn : r % 3 ≠ 0 := fun z => (Nat.prime_three.coprime_iff_not_dvd.mp hr.1.2)
    (Nat.dvd_of_mod_eq_zero z)
  have he := h r (Nat.zero_le r) ((good_iff _).mp hr.1.1).1
  rw [flag,ite_eq_left (by
    simp only [bne_iff_ne,Bool.and_eq_true]
    exact ⟨⟨hr.1.1,hn⟩,hr.2⟩)] at he
  split at he
  · assumption
  exact False.elim (Nat.one_ne_zero he)

end
section
/- MyrtleKnown -/
variable {L : ℕ → ℕ}

lemma all_valid (h : Certified L 0 16384) (hr : chosen L r) :
    ((full r).valid = true ∧ ((3*r:ℕ):ℤ) * (full r).value = (tally scale L r:ℤ)) ∧
      ∀ d ∈ r.divisors, L d ≠ 0 := by
  have he := matched_of h hr
  simp only [matched,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne] at he
  refine ⟨he.1,fun d hd => he.2 d ?_⟩
  rwa [←List.mem_toFinset,divs_eq hr.1.1]

lemma known (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : chosen L r) :
    Meranti.Violet.prim n Q r * (scale r:ℝ) = L r := by
  let P (t : ℕ) := chosen L t ∧ t ∣ Q
  refine restore (P:=P) (M:=scale) (K:=L) (F:=Meranti.Violet.prim n Q)
    ?_ (fun _ g => ((good_iff _).mp g.1.1.1).2.1.pos) (fun _ g => pos_scale g.1.1)
    (fun _ g _ hd => step_scale g.1.1 hd) ?_ ⟨hr,hq⟩
  · intro s hs d hd
    have hn := ((good_iff _).mp hs.1.1.1).2.1.pos.ne'
    exact ⟨⟨inherited hs.1.1 hd,(all_valid h hs.1).2 d (Nat.mem_divisors.mpr ⟨hd,hn⟩)⟩,hd.trans hs.2⟩
  intro s hs
  obtain ⟨hv,he⟩ := (all_valid h hs.1).1
  rw [proof_sum w hs.2 hs.1.1 hv,←tally_eq hs.1.1 scale L]
  exact_mod_cast he

lemma exact_piece (h : Certified L 0 16384) (w : Wide (3*Q) n) (hq : r ∣ Q) (hr : chosen L r) :
    Locust.Violet.piece (finRotate n) Q r * (scale r * tot r ^ 2:ℕ) = L r := by
  have ho := ((good_iff _).mp hr.1.1).2.1.pos
  have ht : 0 < (r.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr ho)
  rw [Meranti.Violet.priced hq,←tot_eq hr.1.1,Nat.cast_mul,Nat.cast_pow,
    mul_comm (scale r:ℝ),←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact known h w hq hr

end
end
end Linnik2.Butternut.Myrtle.Violet

namespace Linnik2.Butternut.Myrtle.Violet
noncomputable section

/- Ybook -/
def dispatchBookBlock (t : ℕ) : ℕ :=
  if t < 43 then
    if t < 21 then
    if t < 10 then
    if t < 5 then
    if t < 2 then
    if t < 1 then
    0xe8390e0370d8000d4000d0330c8310c02f0b82d0b02b0a8290a027000000982509023088210801f0781d0701b06819060170581505013048110400003c0e0340c02c0a0240002007018050100300801
  else 0x1d0731c8711c06f1b8001b46c1ac6a1a4001a067198651900018c621846017c5e1745c16c5a1640016057158550005414c521445013c4e1344c0004b12849120471184511043108411003f0f83d0f03b
  else if t < 3 then
    0xa92a0a7000a6000a52900028c00000a2284002800027c9e2749c0009b26899260972589525093248002449023c8e2348c22c8a2248821c862148420c82000812007f1f87d1f07b1e8791e0771d875
  else if t < 4 then
    0xcf3380033400000cc000cb000ca324c8000c7000c631400000c4000c3308c1300bf2f8bd000bc2ec002e800000b900000000b82dc002d8b52d0002cc002c8002c400000b0000af2b8ad000ac2acaa
  else 0x39c00398e500000000e438c0000000000e20000038400380df37800000dd0000037000000db000da00000000000000000000000000000000000000d9000d8000d7358d5000d434c00348d13400000000
  else if t < 7 then
    if t < 6 then
    0x3f8fd000000000000000000003f0fb000fa3e4f83dc00000003d800000000000000000000f5000003d000000003ccf2000f100000000f03bc00000003b800000003b4ec000eb000ea3a4003a000
  else 0x1140000000113000000000000000000004480000111000000011043d0e0010d0010c0010b429094200041c00000000000041800000004140000000001040000040c000000000102405003fc00
  else if t < 8 then
    0x123000004880000121000000000000000000004800047c0000000000000011e0011d0011c000000011b000000011a00000465180011745800000000000000000000000011500000
  else if t < 9 then
    0x13000000000000012f4b8000000000000000004b52c4ad2a4a400000000000000000000000012849c00000000000000000000000000000000000004980000000000004940049000
  else 0x1390013800000000000000000000000004dc0000000000000000000000000000000000000001364d4000000000000001340000000133000000013200000000000000000131
  else if t < 15 then
    if t < 12 then
    if t < 11 then
    0x1410000000000001400000000000000000013f00000000000000000000000004f800000000000000000000004f40000000000000013c000004ec00000000000000000000000013a
  else 0x52c000000000000000005280052400000000000000000000000000000000000000000052000000000000000000000000000051c005180000145001440000050c00000000000000142
  else if t < 13 then
    0x5440000000000000000000000000000000000000000000000054000000000000053c000000000000000000014e0000053400000000000000000000000014c0000000000
  else if t < 14 then
    0x15500000000000000000000001540000000000000000000000000000000000000000000000000000000000000000054c00000000000000000000000000000000000000000054800
  else 0x15a00000000000000000000564000000000000000000000000158000000000000000000000015700000000000000000000001560000000000
  else if t < 18 then
    if t < 16 then
    0x15b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if t < 17 then
    0x15e00000000000000000000000000000000000000000000000000000000015d0000000000000000000000000000000015c000000000000000
  else 0x165000000000000000590000000000000000000016358800001610000000000580000000000000000000000000000000000000000000000000015f0000000000
  else if t < 19 then
    0x5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059c00000000000000000000005980000000000000000000000
  else if t < 20 then
    0x5ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a8000000000000000000016900000
  else 0x0
  else if t < 32 then
    if t < 26 then
    if t < 23 then
    if t < 22 then
    0x5b8000000000000000000000000000000000016d00000000000016c
  else 0x16f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else if t < 24 then
    0x5c00000000000000000000000
  else if t < 25 then
    0x5c80000000000000000000000000000000000000000000000000171000000000000000000000000000000000000000000000000000000000000
  else 0x174000000000000000000000000000000000000000000000000005cc00000000000000000000000000000000000000000000000
  else if t < 29 then
    if t < 27 then
    0x0
  else if t < 28 then
    0x0
  else 0x1750000000000000000000000000000000000000000000000000000000000000000000000
  else if t < 30 then
    0x0
  else if t < 31 then
    0x0
  else 0x0
  else if t < 37 then
    if t < 34 then
    if t < 33 then
    0x176000000000000000000000000000000000000000000000000000000000000000000000000000
  else 0x177000000000000000
  else if t < 35 then
    0x0
  else if t < 36 then
    0x0
  else 0x0
  else if t < 40 then
    if t < 38 then
    0x0
  else if t < 39 then
    0x0
  else 0x0
  else if t < 41 then
    0x178000000000000000000000000000000000000000000000
  else if t < 42 then
    0x0
  else 0x0
  else if t < 64 then
    if t < 53 then
    if t < 48 then
    if t < 45 then
    if t < 44 then
    0x0
  else 0x0
  else if t < 46 then
    0x0
  else if t < 47 then
    0x0
  else 0x0
  else if t < 50 then
    if t < 49 then
    0x0
  else 0x0
  else if t < 51 then
    0x0
  else if t < 52 then
    0x0
  else 0x0
  else if t < 58 then
    if t < 55 then
    if t < 54 then
    0x0
  else 0x0
  else if t < 56 then
    0x0
  else if t < 57 then
    0x0
  else 0x0
  else if t < 61 then
    if t < 59 then
    0x0
  else if t < 60 then
    0x0
  else 0x0
  else if t < 62 then
    0x0
  else if t < 63 then
    0x0
  else 0x0
  else if t < 75 then
    if t < 69 then
    if t < 66 then
    if t < 65 then
    0x0
  else 0x0
  else if t < 67 then
    0x0
  else if t < 68 then
    0x0
  else 0x0
  else if t < 72 then
    if t < 70 then
    0x0
  else if t < 71 then
    0x0
  else 0x0
  else if t < 73 then
    0x0
  else if t < 74 then
    0x0
  else 0x0
  else if t < 80 then
    if t < 77 then
    if t < 76 then
    0x0
  else 0x0
  else if t < 78 then
    0x0
  else if t < 79 then
    0x0
  else 0x0
  else if t < 83 then
    if t < 81 then
    0x0
  else if t < 82 then
    0x0
  else 0x0
  else if t < 84 then
    0x0
  else if t < 85 then
    0x0
  else 0x0

def dispatchBook (t : ℕ) :=
  (dispatchBookBlock (t/64) >>> (10*(t % 64))) &&& 1023
def stampBookBlock (t : ℕ) : ℕ :=
  if t < 6 then
    if t < 3 then
    if t < 1 then
    0x5f9ff2c8f7bacaa6a8000000000000001fe8b9c50c475f2fb40000000000000000f8a0389efb3127e0000000000000017fe58be7fc037ee81900000000000000054781efbc29b4200000000000032b43dd539567f762f31200000000000fe2a778d2c28e8220a6f80000000000001ba345e440ac6837567000000000000022f86a504e8502cb2e00000000000dac945f262ad9772642c000000000004c73fa99bebc005a535c8000000000000004a282a7c8f2e992600000000000089e63638d6294f731a800000000000038ace6758cd3f794698600000000000000334f6271c16cdc7e20000000000005d036ce091aa9d18ab0000000000000112dd18336a6a85713400000000000000046e38f0286f87845ac00000000000008c878e9200e18a40000000000000005af908efd3295ff840000000000000000054a88a4da887b8d8000000000000000388c1912ef60b61f80000000000001b2a90bf438743c1400000000000000020fe2f98917f7c22f00000000000000050095e88f9dbba0d400000000000000004dcfdada5e77c000000000000000000e0e542314bdec800000000000000000280a576d198a30440000000000000000053ee55d13219690000000000000000003418eda8d8080000000000000000000002744c072ac00000000000000000000000000000000000000
  else if t < 2 then
    0xc383e6520f3bc79be000000000004a6e304788d77614e3394000000005ba8e1ca22db92cbd813f95800000002af2370e74220b5be5d887000000000003c638e25f1d8fc8caa800000000000843ea238b0f843e8f000aa0000000000000555809d25e2d510f6c00000000000002848bb9220afc97e641000000000af24d3ee4b0a24598dbf5800000000051b7b7b9685a5d8aa42e215000000001eba0b02f0ad3f8be0386a0000000000b6449d197ae3adced348ed0000000004e6affd5d2fda427175c05200000000000bbbfafeae93f83289237000000000004b218f701181f4f44748000000000000009e1ce9320798a54c100000000000007f204f8eb5b0c51265c0000000012d018167c65b4c226efe8000000000000011be59137e3d23983ee000000000001552073703c2f9153dcf000000000164eb2303b3aa9d2d7e593c0000000000233d21babc1a476f83f1c00000000000001294dd94da89ecd21ee000000001bfe297c29226d5651a1cc8000000000000016ae8b018ff1a570bc000000000000040301591578edcd64000000000000046f71e8914194fc0820000000000000092ff534ab4bcff17fb0000000000001078aebe9332d0f1b94000000000016f8da29f2b212504fe6bd0000000000807f32fb1931fb084882b8000000000382ca6d767b5081328620000000
  else 0x31a97c290177310c7eeea69e800000000057ca8a9031deb516c3b36f00000000001067e77dbbe30caaeeb1e0000000000008c30f46dad1de2b446740000000011d79153bc80cd8354ba5800000000004072576bfbfd86038ed3e000000007d0668b205cd2223816365e000000000000440ad6c8b8f9ec9bf6ee0000000000ad16d27d0f2f49f0cced47800000000071753c94dd7dec10e4dd78000000001836914143b1edc537541400000002142d0348f6cdab76e80356fc0000000fd37fe5b71e65602ffb3b10000000000000b55c302c4c11b1316b4000000003458d825b53cf12c5c1d9a4200000000000048eabc31ed8ea51175900000000000000676285159157bb600000000000022a33dce3e42fec0cae2bf8000000000077ec10cc5b4d93e10cb7a000000000004094e4a8e90f4ea2c200000000000000452ca3e049550c18b00000000030fb9c1c4fc54bd94bccc00800000000005301137c46bbfa70f3c900000000000070e8126d83ec5b7ba251a00000000013525ba6f17aebfc2794f00000000218d1b670ae7bd28055c8eca00000000005f01b4be8fc43eeb582c38000000000000463f3c8c4354d49b4000000000000005b76786adb94177c8c600000000000022935aa4aee10c62b140000000095dc731ac98e79d22d876f280000000001ff110ccb0e03094e7667c00000
  else if t < 4 then
    0x7af3313d57e466a7c7f8cc00000000056422252ed660dadd59ebdfc00000015dabe97efc6a659ada4129e000000001a5838c85dbd182857668c5000000000003627efbd0ec9682a63d38000000025bcb3cba48bff93c19698800000000000065e23b9df0d6e6521d66000000000a3e1aa9fdead66e6b4dda5000000000021d0a9f095a3973c6042000000009475243b63dfadb51eec424800000000000043908a81875fbc491d52000000208bb3014ce5ca71661fa417e0000000f366f8a5e232be4ca92518fd200000000016cb1a13dbbff224eaf0bc0000003536c2baa040355c5db12e58000000000093f718e64349e02e287f230000000b9a5bb02a429991038ce42c16000000000000ec105399dbd030ccb3400000026e7604dc927b3768587278ce00000000045942318ec7ae1460ecb9000000000004dc270bc52dadfe29033000000003e9dcfb685aa7cb698a28a7400000001e41f9cf51e044badbc2d8b2a800000000000000cf7fc9e3b2651c1fa00000000000cee67fb9527b84714f76000000000b29d2c35acfb135778c944000000000000cc29c37ca9f7ced3c8620000000038d925ebe7e99ea3d0682d8000000000072e3b1559ec9715dec600000000000ea9353b79ad1a95b76d0cc0000000e9ab8722c4fff9e197da422000000000177f068e5500db70f3989bb000000
  else if t < 5 then
    0x251f2e63b245fc5ee7f947bc000000002cae473a56e2c118db1ee21d00000000ab0f9964171592aa1de53aa00000000000003a9844b5fcd383f6bdc000000000efe22b7dc4aa27bbc2d1e800000475ecdfc2e90a2ad208317cbcc00000000a237c0eadace525b44b1ead8000000060af666040c9372621fc4f54000000000054e1c218a02d6dadabf00000003b9e481460ea46f4a9fd5b1d41000001b9c6d801e86b4be56380b590b800000000003df654cd0f180ae8da0000000000000098bf4f8c67cd349bdfc800000305b66adef1863e8899a6b7390000000000039bb08ce9d8eea2326a7c20000000001d3c145d0ef1cbbb260735000005034593e31b833a6372537d8a40000024eaa2e44d7ee1c30c611fc27b0000011ed0025e65a04e874dc94f04000000000005c2786fab4166d3c111290000000000000015d7b0aee8a173e6b000000000000012840426e2c6e8d435c00000002dc2e67190f47b37095e90000000000000014ce213443c75ac368f900000034aedb603b205e55d1621ff38a000000006d48fa8647a08aa26062dc50000000068e79e10c5a08ac8d6104f200000000004151c5d990b4b8f036c60000000000090504b28ae9935d22e694b0000000000419c465b354ecc9fe46b40000008b392a15c885b5e930e783ae00000004397911d16f7a7043fffbecc8800000
  else 0x1d0b234720962a61c2d7900000000000006b330061aff3d48c51f40000000000bf8022ec008379795800000000000007524033f062c0cc1c18000000000000eae7a8e8eb83a8c72e240000000000001bee37b3af7b7bce32cc0000000492d206bee90a0252fb589e000000001b03e5eb26bb29520008dc76c0000000001e01a6ee51564cfd68000000000000000072c987bea88568a364c000000000389e7930f44e4bef460b262000000000381be256b34ff369688c000000000000ce3241f360ba7de13323800000000e9c40c254328147621537db00000005cafbc03435ca706d88d6b600000000000088ed14929fdf2f9133f6f00000000000030a8f1f2904ec9979800000000096d799286c98924abfb3aac0000000001277cc4885c1801790557860000001de0838d6f68bf48ad8df7dd00000000a70ea54287503b9ad8f886ea80000000861252bd8958a6c2417d2000000000013701931d0350e8154fd5f180000009b739c58236e480e3eeb9275000000000000154342ad27fc6a72d568000000000187766cf8b74541352b4bc0000000000df8a79e439616c7298d19e00000016441130edee0898f464f9c00000000000009a296bdeddf2bda977d800000001d24bbed7c6437fdf7d29cc4000000000024cabf5dca8ce9dfd5d68000000000000f0e936007411b35ffb0000000
  else if t < 9 then
    if t < 7 then
    0x1f4d171816987170a0ffd8000000000449d5e31ff3e80b8d34a92c0000000000040d8865268428c9baf40000000000852948db836ee9cd5eeccc200000000a16e5e37c67e014b74b80c800000001da7504c2ef9a5ae6e3c50900000000011d9e7d7944d9a5f7d10f7c6000000f6549021fb00bd34b800c9bc3000000001e3a8990d045dbb540e8f8000000000033233011fa6522b3a86ab140000000a83f8e92d0e8ccd5eb7728000000000002d5302f74fa9b738cf9f0000000000045a4088fd2355a9842fb9000000000002d26ba057168572a842740000000000ad3d5d101fa3da21ab0c7c00000004ad2c1537e23b189a927a8e00000000000091ca789ac6627b85b970000001786ee678f82b6ea0e3810836000000000001ef310a508fd514ef6a820000000024d600c30f08c4597110891000000029215905da2d6a4febc49a0d8800000165dd9776752dd9780f5d1d2000000000001a9dd84e38e7b24fad7e000000004e0f128cd6dd9bfd6336db35b000000001a1331f16c96f46b41748e08000000000267ec302f13475d6b42e400000000054f53a04b334dd69dd62788000000000013696594ed98036bf2fb000000000000da3678ff9d466c46e6800000000eb3173a01d06ffc4a5aa690000000006b33826e06d8a2282df2b532a00000002ed94a7088a41f270098ef5000000
  else if t < 8 then
    0x8648d7e0a788286369aa4680000000003c452dee99111711ac4ed000000000db9ce6ff588dc0e0b420adb4000000029823f430db21990e58c767000000000237980f45960e1a04ef16200000000000004973a6be11e0624b98000000000006493e8045493249a69ec96000000030b42535b54c90b97386ce6000000089526d04a7e90609b0f47a46600000000002b50c97462dee03457548000000000001710a23c35813b5396a8c000000bfdf13033bf09c46caca3c672000000005ea9b12060af33e339b15000000002f7366462c15601d01bf5f6e9000000008c4242eb51a29b63cd9ca8c00000000007f780ccf78adb17a338bc00000000019692854d5fe5a8e9283e1000000000003fd1e0cf1e52cbd25f0fc000000004a770eee973959ad30020514000000113a653dfaf1ecc66a6011e0000000000218e2f4f0312bc72bfa85ea8000000079da960f37402c9bc293e3c80000004112dc637dbf97884147e9cea000000003182968a6a2833b620e8000000000078c53cc90fc3c3b4d1dfedd000000000022ffe03d82398d3b921890000000000002e53eaf9f4b6e18c6592000000052fbdf5b9bed319c7c661abf80000000000089d4a200258ff94f010000000088f3dec623bb45fffdc39773ec00000029bef049719236a6354d01da80000000aa07805c2f3b5f2724a877f000000
  else 0xb56a51c5b7804d3612abc700000000a93c30cc581e38e563e156740000000002d573d2989e47233fac3600000000028b381a4ac8cba89310a450000000000015f39890137e67c3ee04000000000833a44049ac86058259bbe40000000000ae3cad27b7b4d916b93a4a00000027a715342d8ba78ee2b6b81e1000000000000459fbc26f1bed9e1e81000000000c04406f804801f08b9a140000000000918c3102fc6a4f81de8800000000000097bf669229acba6c5057dd0000000002bbaff1549be277d8477980000000000070f8ef78a36856589b1400000000000006833a2eb6266f7600000000001cbe3ddba83caffb3e3c2ee4c0000000000007200a56018a66b81cc000000004287be15aea918a76986bfb8000000000019277e4de840888cd12000000000003496c7f030dad6458af025000000004dc6185c174edc3f5e6d4d28000000000001992f9bd5dd43a4c71cc0000000036ee9f27ac605d94f2388960000000000668cb1b284589cf94d9c0000000000000c8e51df38a6abe2c894000000001a748f8be61814c2deba758000000000000053c8b0c37b68ae4bdc0000000002600c21448d15594f4ff49c00000003e70c7c58c8434da739905f28000000001e9fd23d1333fcebe71a2a40000000214e9cb022af4cfdcf71d20220000000f2ec71f12d7b2d166ad2ac5000000
  else if t < 10 then
    0x1d0c72c345e48496450e8000000000d5b5335247ced63f2fe1c0000000000223a28d29157d3f95306200000000004fa32da91d9c18da492c50000000000b13a92d369448256239a000000000000c2d36e8fbd4f5d7bbb9c0000000000099a52a63b1180c2a966d20000000001532c8113881ec87f8b52f0000000000a14b054130e905cb20c88000000000008095c102e8a42917d1402800000000012d7043878da855bef10000000000019e4326d7ed74e2924f2d07000000001c8201701699fd0a9ea530000000001e4037429ae4a01b62c2a3f600000000000354dbe1004198e77b35000000000000008dcf64c37bb92968fe0000000000001cba6bf61b6bd004f2000000000005e1a268200d0384e250710000000000001d85e5ccf77d2c8cf12a600000000577a7b2d99107cfc9347c300000000001a0cc6ee2b1bf16ebb16d800000000050c82d6229fe9d4c85ac04000000000021564929c76ba011f22000000000000539483f7223709016b460000000000015a24d8d26d26f1db3ee9000000001c84c38b2ec54692c3c42e8c0000000000005b842f7d549e9c1178000000000007c57375935f0dd9766f95400000000116d3f5d3acf35d6baf05000000000002649ee0f5e82d81ab8a218000000001d916e11d8a9dc0dffa67a80000000001f5ec73b4d539ce47bd665000000
  else if t < 11 then
    0xc082e6ca0cb65796fac800000000030dff50875a002a4d28000000000000000e827c006e8943b349600000000001f8811c82c901879445d589000000000d09f3300bdd4cdb4b0bb8000000000015874878c50ccd2d70e93000000000061eb8fcfcaec7d5e1d2c3a00000000003d05e1493c06ae763a5cd0000000000009ae4c68d37a169da392880000000001385b66dbe9c21484fb2400000000007ed97ac3ec5cba534df4c00000000000643f01f15224ca0828700000000000011cd9c12a139e3f1b22d000000000027e75f9013e52f2076f94800000000004926b9e1d5712ce8279e000000000000336788d4097c558ba31c000000000000404ac86f3091e9f410e6000000000034f0c914bac7a00a3c2fa00000000178bf71a78e6a89ad7cff0e200000000001196bd6064b4d90c13f6400000000136cc9d0a60d98281ba31480000000002ef3cda3bb3858194dc0800000000000002a82f07d2c8ac7e4edc00000000012470bad99575fca8b326ff00000000079deab77b56cdd51e0bb000000000000b1e3c139a34d08b76d2400000000014f1f382a173e8ec818ee5a200000000e1bfa923b709e4ab651d4d7000000000255e821b9ca39987b61ae80000000000598d8d93b67d8318e24500000000000d07fc203f650a502d9954000000000003b89260dc212d87a2f74000000
  else 0xabb4ebe1a3b48db77000000000000001fd0617438716bc3a39000000000000817012ffdbf0d346bc580000000000000e905ee571c092130b76000000000077d8606362e800d34965000000000000f5364015973c4e2cf30000000000001e05af4b37ee8ad31b060000000000007565a04299b6492a09ed0000000002049b5ec5549f9ca1edf0b00000000000006805fadca3b652f6800000000000002c5327c733543d542d000000000000c3e47479cea627d60696c20000000000990e9a1c61e3b836da7400000000000271459dc10d6873a8245000000000000531637c30c4994d8b6040000000000c47374aed3413a72a16e00000000000037d10c6f510894a2607ce00000000002c38c7d38a05db3e757e800000000001c2b6073d270a1805ea8000000000001b79f1ffd28c6435fc45200000000001b698419ce3f675d51500000000000002226b30a7ddd991114c100000000000891d09da9dab0812936000000000000eef704859a6c1c43a226600000000001aee08fafed7957a63400000000

def stampBook (t : ℕ) :=
  (stampBookBlock (t/32) >>> (125*(t % 32))) &&& 42535295865117307932921825928971026431

def rateBook (r : ℕ) := stampBook (dispatchBook (r/3))
def sumBook : ℕ := 11069947455928

end
end Linnik2.Butternut.Myrtle.Violet
