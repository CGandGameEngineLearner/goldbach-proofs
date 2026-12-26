import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U69
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger070 for the common LinnikFiveUnconditional environment.

/- HawthornParts -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]
variable {a b d s t k : ℕ}
variable [NeZero d] [NeZero s]

lemma outer_dvd (d q : ℕ) : outer d q ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q d)

lemma inner_dvd (d q : ℕ) : q ∣ d * outer d q := by
  calc
    q = q.gcd d * outer d q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)).symm
    _ ∣ _ := mul_dvd_mul (Nat.gcd_dvd_right q d) (dvd_refl _)

omit [NeZero d] in
lemma outer_free (hs : Squarefree q) (hq : 0 < q) : d.Coprime (outer d q) := by
  have hq' := Nat.gcd_dvd_left q d
  have hd' := Nat.gcd_dvd_right q d
  have h₁ : (q.gcd d).Coprime (outer d q) :=
    Nat.coprime_of_squarefree_mul (show Squarefree (q.gcd d * outer d q) by
      rwa [outer,Nat.mul_div_cancel' hq'])
  have h₂ : (d / q.gcd d).Coprime (outer d q) :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d hq)).symm
  simpa only [Nat.mul_div_cancel' hd'] using h₁.mul_left h₂

omit [NeZero d] [NeZero Q] in
lemma piece (hd : d ∣ Q) (hq : q ∣ Q) (hs : Squarefree Q) (ho : Odd Q) :
    d*outer d q ∣ Q :=
  (outer_free (hs.squarefree_of_dvd hq) (ho.of_dvd_nat hq).pos).mul_dvd_of_dvd_of_dvd hd
    ((outer_dvd d q).trans hq)

def part (d : ℕ) (S : Finset ℕ) (s : ℕ) := S.filter fun q => outer d q = s

omit [NeZero d] [NeZero Q] [NeZero s] in
lemma subs (hd : d ∣ Q) (hq : S ⊆ Q.divisors) (hs : Squarefree Q) (ho : Odd Q)
    (h : s ∈ S.image (outer d)) :
    d.Coprime s ∧ d*s ∣ Q ∧ part d S s ⊆ (d*s).divisors ∧
      ∀ r ∈ part d S s, s ∣ r := by
  have hp : 0 < d*s := by
    obtain ⟨q,hq',rfl⟩ := mem_image.mp h
    exact (ho.of_dvd_nat (piece hd (Nat.dvd_of_mem_divisors (hq hq')) hs ho)).pos
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨q,hq',rfl⟩ := mem_image.mp h
    have he := Nat.dvd_of_mem_divisors (hq hq')
    exact outer_free (hs.squarefree_of_dvd he) (ho.of_dvd_nat he).pos
  · obtain ⟨q,hq',rfl⟩ := mem_image.mp h
    exact piece hd (Nat.dvd_of_mem_divisors (hq hq')) hs ho
  · intro r hr
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hr).2 ▸ inner_dvd d r, hp.ne'⟩
  intro r hr
  exact (mem_filter.mp hr).2 ▸ outer_dvd d r

end
end Linnik2.Hawthorn

end

/- HawthornGroup -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]
variable {a b d s t k : ℕ}
variable [NeZero d] [NeZero s]

open Real
lemma group_sum {M : Type} [AddCommMonoid M] (S : Finset ℕ) (d : ℕ) (F : ℕ → M) :
    ∑ s ∈ S.image (outer d), ∑ q ∈ part d S s, F q = ∑ q ∈ S, F q :=
  sum_fiberwise_of_maps_to (g:=outer d) (fun _ hq => mem_image_of_mem _ hq) F

omit [NeZero d] [NeZero n] in
lemma group_hit (hd : d ∣ Q) (hq : S ⊆ Q.divisors) (u : ℕ → ℕ → ℂ)
    (f : Fin n → (ZMod d)ˣ → ℂ) (m : Bool) :
    hit hd f S u m = ∑ s ∈ S.image (outer d), hit hd f (part d S s) u m := by
  have hp (s : ℕ) : part d S s ⊆ Q.divisors := (filter_subset _ _).trans hq
  have hh (x : ZMod Q) : ∑ s ∈ S.image (outer d), compose Q (part d S s) u x =
      compose Q S u x := by
    simp only [crop (hp _),crop hq,group_sum]
  simp only [hit,←expect_sum_comm,←mul_sum,hh]

theorem grouped (w : Wide Q n) (hd : d ∣ Q) (hq : S ⊆ Q.divisors) (u : ℕ → ℕ → ℂ)
    (f : Fin n → (ZMod d)ˣ → ℂ) (m : Bool) :
    ‖hit hd f S u m‖^2 ≤ (∑ s ∈ S.image (outer d), Chestnut.mass s) *
      (budget f * ∑ q ∈ S, Arcade.energy u q) := by
  let P (s : ℕ) := budget f * ∑ q ∈ part d S s, Arcade.energy u q
  have pn (s : ℕ) : 0 ≤ P s := mul_nonneg (budget_nn f)
    (sum_nonneg fun _ _ => price_nn _ _)
  have hs (s : ℕ) (hh : s ∈ S.image (outer d)) :
      ‖hit hd f (part d S s) u m‖ ≤ √(Chestnut.mass s) * √(P s) := by
    obtain ⟨hc,hu,hr,he⟩ := subs hd hq w.sq w.odd hh
    exact single w hc hr he u hd hu f m
  rw [group_hit hd hq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum hs)) 2) ?_
  have he := sum_mul_sq_le_sq_mul_sq (S.image (outer d)) (fun s => √(Chestnut.mass s))
    (fun s => √(P s))
  simp only [sq_sqrt (Chestnut.nn _),sq_sqrt (pn _)] at he
  simpa only [P,←mul_sum,group_sum] using he

end
end Linnik2.Hawthorn

end

/- HawthornCube -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]
variable {a b d s t k : ℕ}
variable [NeZero d] [NeZero s]

def Cube (u : ℕ → ℕ → ℂ) (S : Finset ℕ) :=
  ∀ q ∈ S, ∀ a ∈ openNumerators q, ‖u q a‖ ≤ 2 * ‖oddOrbitLimit q a‖^3

lemma cube_energy {u : ℕ → ℕ → ℂ} (h : Cube u S) (hq : q ∈ S) :
    Arcade.energy u q ≤ 4 * tailMoment q 3 := by
  rw [Arcade.energy,tailMoment,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [prim,mul_sum]
  refine sum_le_sum fun a ha => (pow_le_pow_left₀ (norm_nonneg _) (h q hq a ha) 2).trans_eq ?_
  ring

lemma cube_sum {u : ℕ → ℕ → ℂ} (h : Cube u S) (hs : ∀ q ∈ S, Odd q ∧ Squarefree q)
    (ht : ∀ q ∈ S, 16384 ≤ q) :
    ∑ q ∈ S, Arcade.energy u q ≤ 4 * 0.0009145 / 4.735 := by
  have ht' := Chestnut.sum_g hs ht
  have he := sum_le_sum (s:=S) (fun _ hq => cube_energy h hq)
  have hl := sum_le_sum (s:=S) (fun q _ => tailMoment_mono q (by decide : 2 ≤ 3))
  simp only [sum_add_distrib,←mul_sum] at he ht'
  linarith only [ht',he,hl]

omit [NeZero n] [NeZero Q] [NeZero d] in
lemma outside (w : Wide Q n) (hq : S ⊆ Q.divisors) (ht : ∀ q ∈ S, 16384 ≤ outer d q) :
    (∑ s ∈ S.image (outer d), Chestnut.mass s) ≤ 0.003597 := by
  refine Sumac.far ?_ ?_
  · intro s hh
    obtain ⟨q,h,rfl⟩ := mem_image.mp hh
    have he := (outer_dvd d q).trans (Nat.dvd_of_mem_divisors (hq h))
    exact ⟨w.odd.of_dvd_nat he, w.sq.squarefree_of_dvd he⟩
  intro s hh
  obtain ⟨q,h,rfl⟩ := mem_image.mp hh
  exact ht q h

end
end Linnik2.Hawthorn

end

/- HawthornHigh -/
section
namespace Linnik2.Hawthorn
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r : ℕ} {S : Finset ℕ}
variable [NeZero Q] [NeZero n]
variable {a b d s t k : ℕ}
variable [NeZero d] [NeZero s]

theorem high (w : Wide Q n) (hd : d ∣ Q) (hq : S ⊆ Q.divisors)
    (ht : ∀ q ∈ S, 16384 ≤ outer d q) {u : ℕ → ℕ → ℂ} (hu : Cube u S)
    (f : Fin n → (ZMod d)ˣ → ℂ) (m : Bool) :
    ‖hit hd f S u m‖^2 ≤ 0.003597 * (budget f * (4 * 0.0009145 / 4.735)) := by
  have hh (q : ℕ) (h : q ∈ S) := Nat.dvd_of_mem_divisors (hq h)
  have hs (q : ℕ) (h : q ∈ S) : Odd q ∧ Squarefree q :=
    ⟨w.odd.of_dvd_nat (hh q h), w.sq.squarefree_of_dvd (hh q h)⟩
  refine (grouped w hd hq u f m).trans
    (mul_le_mul (outside w hq ht) (mul_le_mul_of_nonneg_left
      (cube_sum hu hs (fun q h => (ht q h).trans
        (Nat.le_of_dvd (hs q h).1.pos (outer_dvd d q)))) (budget_nn _))
      (mul_nonneg (budget_nn _) (sum_nonneg fun _ _ => price_nn _ _)) (by norm_num))

theorem high105 (w : Wide Q n) (hd : 105 ∣ Q) (hq : S ⊆ Q.divisors)
    (ht : ∀ q ∈ S, 16384 ≤ outer 105 q) {u : ℕ → ℕ → ℂ} (hu : Cube u S)
    (f : Fin n → (ZMod 105)ˣ → ℂ) (hf : (𝔼 i, 𝔼 b, ‖f i b‖^2) ≤ 1) (m : Bool) :
    4 * (16/15) * (1728/1715) * ‖hit hd f S u m‖ ≤ 0.0106 := by
  have hc := high w hd hq ht hu f m
  have hh : Nat.totient 105 = 48 := by decide
  rw [budget,hh] at hc
  norm_num1 at hc
  have ht' : ‖hit hd f S u m‖ ≤ 0.0024656 := by
    nlinarith only [hc,hf]
  linarith only [ht']

end
end Linnik2.Hawthorn

end

/- CinnamonCore -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

def weighted (p g r : ℕ) (b : Bool) : ℤ :=
  sum4 fun i j k l => ((flag b i j k l * joint p g r i j k l:ℕ):ℤ) * demand b i j k l

def simple (p g r : ℕ) (b : Bool) :=
  sum4 fun i j k l => flag b i j k l * joint p g r i j k l

end
end Linnik2.Cinnamon

end

/- CinnamonChart -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

abbrev Chart (r : ℕ) := Fin 12 × Fin r
def val (g : ℕ) (i : Chart r) := exp g (i.1.val % g) i.2
def agree (p g : ℕ) (i j k l : Chart r) : ℕ :=
  if (val g i + val g j) % p = (val g k + val g l) % p then 1 else 0

def chartSum {A : Type} [AddCommMonoid A] (r : ℕ)
    (F : Chart r → Chart r → Chart r → Chart r → A) :=
  ∑ i, ∑ j, ∑ k, ∑ l, F i j k l

lemma shuffle {A : Type} [AddCommMonoid A] (r : ℕ)
    (F : Chart r → Chart r → Chart r → Chart r → A) :
    chartSum r F = sum4 fun i j k l =>
      ∑ a, ∑ b, ∑ c, ∑ d, F (i,a) (j,b) (k,c) (l,d) := by
  simp only [chartSum,sum4,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have swap {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (G : I → J → K → A) :
      (∑ a, ∑ b, ∑ c, G a b c) = ∑ c, ∑ a, ∑ b, G a b c := by
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
  rw [swap]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext; arg 2; ext; rw [sum_comm]
  rw [swap]

lemma joint_eq (p g r : ℕ) (i j k l : Fin 12) :
    joint p g r i j k l =
      ∑ a, ∑ b, ∑ c, ∑ d, agree p g (r:=r) (i,a) (j,b) (k,c) (l,d) := rfl

lemma simple_eq (p g r : ℕ) (b : Bool) :
    simple p g r b = chartSum r fun i j k l =>
      flag b i.1 j.1 k.1 l.1 * agree p g i j k l := by
  simp only [shuffle,simple,joint_eq,mul_sum]

lemma weighted_eq (p g r : ℕ) (b : Bool) :
    weighted p g r b = chartSum r fun i j k l =>
      ((flag b i.1 j.1 k.1 l.1 * agree p g i j k l:ℕ):ℤ) *
        demand b i.1 j.1 k.1 l.1 := by
  simp only [shuffle,weighted,joint_eq,mul_sum, Nat.cast_sum,sum_mul]

end
end Linnik2.Cinnamon

end

/- CinnamonTime -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

variable [NeZero r] [NeZero n]

def time (m : ℕ) [NeZero m] (i : Fin n) : Fin m := ⟨i.val % m,Nat.mod_lt _ (NeZero.pos _)⟩

lemma time_mean {m : ℕ} [NeZero m] (h : m ∣ n) (f : Fin m → ℝ) :
    (𝔼 i : Fin n, f (time m i)) = 𝔼 i, f i := by
  obtain ⟨k,hk⟩ := h
  rw [mul_comm] at hk
  subst n
  let : NeZero k := ⟨left_ne_zero_of_mul (NeZero.ne (k*m))⟩
  have he (x : Fin k × Fin m) : time m (finProdFinEquiv x) = x.2 := by
    apply Fin.ext
    change (x.2.val+m*x.1.val) % m = x.2.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.2.isLt]
  refine Eq.trans ((Fintype.expect_equiv finProdFinEquiv
    (fun x : Fin k × Fin m => f x.2) (fun i => f (time m i))
    (fun x => congrArg f (he x).symm)).symm) ?_
  simp only [←univ_product_univ,expect_product,expect_const univ_nonempty]

def site (g : ℕ) (i : Fin (12*r)) : Chart r :=
  (time 12 i,⟨(i.val/g) % r,Nat.mod_lt _ (NeZero.pos _)⟩)

def Valid (p g r : ℕ) [NeZero r] :=
  2^(12*r) ≡ 1 [MOD p] ∧
  (∀ i : Fin (12*r), 2^(i.val+1) ≡ val g (site g i) [MOD p]) ∧
  (∀ i j : Fin (12*r), site g i = site g j → i = j)

def matchAt (g r : ℕ) [NeZero r] (i : Fin n) : Chart r :=
  site g (time (12*r) i)

lemma chart_mean (h : Valid p g r) (hn : 12*r ∣ n) (f : Chart r → ℝ) :
    (𝔼 i : Fin n, f (matchAt g r i)) = 𝔼 i, f i := by
  have hb : Function.Bijective (site (r:=r) g) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ => h.2.2 _ _,by simp [Chart]⟩
  refine (time_mean hn (fun i => f (site g i))).trans ?_
  exact Fintype.expect_equiv (Equiv.ofBijective _ hb) _ _ (fun _ => rfl)

omit [NeZero n] in
lemma first (g r : ℕ) [NeZero r] (i : Fin n) :
    (matchAt g r i).1 = time 12 i := by
  ext
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right 12 r)

omit [NeZero n] in
lemma second (h : Valid p g r) (i : Fin n) :
    2^(i.val+1) ≡ val g (matchAt g r i) [MOD p] := by
  refine Nat.ModEq.trans ?_ (h.2.1 (time (12*r) i))
  change 2^(i.val+1) ≡ 2^(i.val % (12*r)+1) [MOD p]
  have e := h.1.pow (i.val/(12*r))
  rw [one_pow,←pow_mul] at e
  conv_lhs => rw [←Nat.mod_add_div i.val (12*r)]
  rw [pow_succ,pow_add,pow_succ]
  exact ((e.mul_left _).mul_right 2).trans (by rw [mul_one])

end
end Linnik2.Cinnamon

end

/- CinnamonAverage -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

variable [NeZero n] [NeZero r]
def avg4 {I : Type} [Fintype I] (F : I → I → I → I → ℝ) :=
  𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, F i j k l

lemma reduce4 {I J : Type} [Fintype I] [Fintype J] {π : I → J}
    (he : ∀ f : J → ℝ, (𝔼 i, f (π i)) = 𝔼 j, f j)
    (F : J → J → J → J → ℝ) :
    avg4 (fun i j k l => F (π i) (π j) (π k) (π l)) = avg4 F := by
  unfold avg4
  have h₁ (i j k : J) := he (F i j k)
  have h₂ (i j : J) := he (fun k => 𝔼 l, F i j k l)
  have h₃ (i : J) := he (fun j => 𝔼 k, 𝔼 l, F i j k l)
  simp only [h₁,h₂,h₃]
  exact he (fun i => 𝔼 j, 𝔼 k, 𝔼 l, F i j k l)

omit [NeZero r] in
lemma avg_eq (F : Chart r → Chart r → Chart r → Chart r → ℝ) :
    avg4 F = chartSum r F / (12*(r:ℝ))^4 := by
  simp only [avg4,chartSum,expect_eq_sum_div_card,←sum_div,card_univ,
    Chart,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  simp only [div_eq_mul_inv]
  ring

def baseTerm (b : Bool) (i j k l : Fin n) :=
  (flag b (time 12 i) (time 12 j) (time 12 k) (time 12 l):ℝ) *
    (demand b (time 12 i) (time 12 j) (time 12 k) (time 12 l):ℝ)

def onPrime (p : ℕ) (i j k l : Fin n) : ℕ :=
  if 2^(i.val+1) + 2^(j.val+1) ≡ 2^(k.val+1) + 2^(l.val+1) [MOD p] then 1 else 0

omit [NeZero n] in
lemma onPrime_eq (h : Valid p g r) (i j k l : Fin n) :
    onPrime p i j k l = agree p g (matchAt g r i) (matchAt g r j)
      (matchAt g r k) (matchAt g r l) := by
  have h₁ := (second h i).add (second h j)
  have h₂ := (second h k).add (second h l)
  unfold onPrime agree
  refine if_congr ?_ rfl rfl
  unfold Nat.ModEq at h₁ h₂ ⊢
  rw [h₁,h₂]

end
end Linnik2.Cinnamon

end

/- CinnamonSums -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

variable [NeZero n] [NeZero r]

lemma start_sum (b : Bool) (hn : 12 ∣ n) :
    avg4 (baseTerm (n:=n) b) = 245856 / 12^4 := by
  let G (i j k l : Fin 12) := (flag b i j k l:ℝ)*demand b i j k l
  refine (reduce4 (time_mean hn) G).trans ?_
  rw [←show (base b:ℝ) = 245856 by rw [original]; norm_num]
  simp only [G,avg4,expect_eq_sum_div_card,←sum_div,card_univ,Fintype.card_fin,
    base,sum4,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat]
  ring

lemma chart_weight (h : Valid p g r) (b : Bool) (hn : 12*r ∣ n) :
    avg4 (fun i j k l : Fin n => baseTerm b i j k l * onPrime p i j k l) =
      weighted p g r b / (12*(r:ℝ))^4 := by
  let G (i j k l : Chart r) := (flag b i.1 j.1 k.1 l.1:ℝ) *
    demand b i.1 j.1 k.1 l.1 * agree p g i j k l
  have he : (weighted p g r b:ℝ) = chartSum r G := by
    rw [weighted_eq]
    simp only [chartSum,G,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => ?_
    ring
  rw [he,←avg_eq,←reduce4 (chart_mean h hn) G]
  simp only [G,baseTerm,first,onPrime_eq h]

lemma chart_plain (h : Valid p g r) (b : Bool) (hn : 12*r ∣ n) :
    avg4 (fun i j k l : Fin n =>
      (flag b (time 12 i) (time 12 j) (time 12 k) (time 12 l):ℝ) * onPrime p i j k l) =
      simple p g r b / (12*(r:ℝ))^4 := by
  let G (i j k l : Chart r) := (flag b i.1 j.1 k.1 l.1:ℝ) * agree p g i j k l
  have he : (simple p g r b:ℝ) = chartSum r G := by
    rw [simple_eq]
    simp only [chartSum,G,Nat.cast_sum,Nat.cast_mul]
  rw [he,←avg_eq,←reduce4 (chart_mean h hn) G]
  simp only [G,first,onPrime_eq h]

end
end Linnik2.Cinnamon

end

/- CinnamonResult -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

variable [NeZero n] [NeZero r]

def row (b : Bool) (i j k l : Fin n) :=
  (flag b (time 12 i) (time 12 j) (time 12 k) (time 12 l) : ℝ)
def norm (b : Bool) (i j k l : Fin n) :=
  (demand b (time 12 i) (time 12 j) (time 12 k) (time 12 l):ℝ) / (735*0.27542)
def spike (p : ℕ) (i j k l : Fin n) :=
  ((p:ℝ)*onPrime p i j k l - 1) / ((p:ℝ)-1)^2
def respond (n p : ℕ) (b : Bool) := 12^4/4410 *
  avg4 (fun i j k l : Fin n => row b i j k l * norm b i j k l * spike p i j k l)
def meanFee (n p : ℕ) (b : Bool) := 12^4/4410 *
  avg4 (fun i j k l : Fin n => row b i j k l * spike p i j k l)

lemma start_ordinary (b : Bool) (hn : 12 ∣ n) :
    avg4 (row (n:=n) b) = 4410 / 12^4 := by
  refine (reduce4 (time_mean hn) (fun i j k l => (flag b i j k l:ℝ))).trans ?_
  have hh : (∑ i, ∑ j, ∑ k, ∑ l, (flag b i j k l:ℝ)) = 4410 := by
    simp only [←Nat.cast_sum]
    have he : (∑ i, ∑ j, ∑ k, ∑ l, flag b i j k l) = 4410 := by
      change ∑ i, plus b i = _
      simp only [plus_exact,plus_total]
    rw [he]
    norm_num
  simp only [avg4,expect_eq_sum_div_card,←sum_div,card_univ,Fintype.card_fin,
    Nat.cast_ofNat,hh]
  norm_num

lemma result (h : Valid p g r) (b : Bool) (hn : 12*r ∣ n) :
    respond n p b = ((p:ℝ)*weighted p g r b / (12*(r:ℝ))^4 - 245856/12^4) *
      (12^4/4410) / (735*0.27542) / ((p:ℝ)-1)^2 := by
  have he (i j k l : Fin n) : row b i j k l * norm b i j k l * spike p i j k l =
      ((p:ℝ)*(baseTerm b i j k l * onPrime p i j k l) - baseTerm b i j k l) *
        ((735*0.27542:ℝ)⁻¹ * (((p:ℝ)-1)^2)⁻¹) := by
    simp only [row,norm,spike,baseTerm,div_eq_mul_inv]
    ring
  have ha := chart_weight h b hn
  have hb := start_sum b ((dvd_mul_right 12 r).trans hn)
  unfold avg4 at ha hb
  simp only [respond,avg4,he,←expect_mul,expect_sub_distrib,←mul_expect,ha,hb]
  ring

lemma result_mean (h : Valid p g r) (b : Bool) (hn : 12*r ∣ n) :
    meanFee n p b = ((p:ℝ)*simple p g r b / (12*(r:ℝ))^4 - 4410/12^4) *
      (12^4/4410) / ((p:ℝ)-1)^2 := by
  have he (i j k l : Fin n) : row b i j k l * spike p i j k l =
      ((p:ℝ)*(row b i j k l * onPrime p i j k l) - row b i j k l) *
        (((p:ℝ)-1)^2)⁻¹ := by
    simp only [spike,div_eq_mul_inv]
    ring
  have ha : avg4 (fun i j k l : Fin n => row b i j k l * onPrime p i j k l) =
      simple p g r b / (12*(r:ℝ))^4 := chart_plain h b hn
  have hb := start_ordinary b ((dvd_mul_right 12 r).trans hn)
  unfold avg4 at ha hb
  simp only [meanFee,avg4,he,←expect_mul,expect_sub_distrib,←mul_expect,ha,hb]
  ring

end
end Linnik2.Cinnamon

end

/- CinnamonRead -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

lemma scaled_eq (b : Bool) (i j k l : Fin 12) :
    (scaled b i j k l:ℤ) = 68719476736 + demand b i j k l := by
  apply Int.toNat_of_nonneg
  unfold demand
  linarith only [(height b i).1,(height b j).1,(height b k).1,(height b l).1]

lemma base_flag (b : Bool) (i j k l : Fin 12) (v : ℕ) :
    ((if flag b i j k l = 0 then 0 else v * scaled b i j k l:ℕ):ℤ) =
      ((flag b i j k l*v:ℕ):ℤ) * 68719476736 +
      ((flag b i j k l*v:ℕ):ℤ) * demand b i j k l := by
  have h : flag b i j k l = 0 ∨ flag b i j k l = 1 := by
    simp only [flag]
    split <;> simp
  rcases h with h|h
  · simp [h]
  simp only [h,one_ne_zero,ite_false,Nat.cast_mul,scaled_eq,one_mul,mul_add]

lemma read_eq (p g r : ℕ) (b : Bool) :
    (read (joint p g r) b : ℤ) = (simple p g r b:ℤ) * 68719476736 + weighted p g r b := by
  simp only [read,simple,weighted,sum4,Nat.cast_sum,base_flag,sum_mul,sum_add_distrib]

lemma sample {data : ℕ} (hg : 0 < g) (hp : Proven p g r data) :
    joint p g r = probe g data := by
  funext i j k l
  exact hp ⟨i.val % g,Nat.mod_lt _ hg⟩ ⟨j.val % g,Nat.mod_lt _ hg⟩
    ⟨k.val % g,Nat.mod_lt _ hg⟩ ⟨l.val % g,Nat.mod_lt _ hg⟩

end
end Linnik2.Cinnamon

end

/- CinnamonDecode -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

lemma width {F : Fin 12 → Fin 12 → Fin 12 → Fin 12 → ℕ}
    (b : Bool) :
    -1168 * ((sum4 F : ℕ):ℤ) ≤ sum4 (fun i j k l => (F i j k l:ℤ)*demand b i j k l) ∧
    sum4 (fun i j k l => (F i j k l:ℤ)*demand b i j k l) ≤ 1296 * ((sum4 F : ℕ):ℤ) := by
  simp only [sum4,Nat.cast_sum,mul_sum]
  constructor
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
      sum_le_sum fun l _ => ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold demand
    linarith only [(height b i).1,(height b j).1,(height b k).1,(height b l).1]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
    sum_le_sum fun l _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold demand
  linarith only [(height b i).2,(height b j).2,(height b k).2,(height b l).2]

lemma decode (p g r : ℕ) (b : Bool) {x : ℤ} {y : ℕ}
    (h : (read (joint p g r) b:ℤ) = y * 68719476736 + x)
    (hx : -2000000000 ≤ x ∧ x ≤ 2000000000) (hy : y ≤ 1000000) :
    weighted p g r b = x ∧ simple p g r b = y := by
  have he : -1168*(simple p g r b:ℤ) ≤ weighted p g r b ∧
      weighted p g r b ≤ 1296*(simple p g r b:ℤ) :=
    width (F:=fun i j k l => flag b i j k l*joint p g r i j k l) b
  rw [read_eq] at h
  omega

end
end Linnik2.Cinnamon

end

/- Cinnamon11 -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

end
end Linnik2.Cinnamon

end

/- Cinnamon13 -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

end
end Linnik2.Cinnamon

end

/- Cinnamon17 -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

end
end Linnik2.Cinnamon

end

/- Cinnamon19 -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

end
end Linnik2.Cinnamon

end

/- Cinnamon31 -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

end
end Linnik2.Cinnamon

end

/- CinnamonSmall -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

lemma good11 : Valid 11 2 5 := by
  unfold Valid
  decide +kernel

lemma check11 (b : Bool) : weighted 11 2 5 b = (if b then 12833920 else 12833920) ∧
    simple 11 2 5 b = (if b then 229600 else 229600) := by
  apply decode
  · rw [sample (by decide) lawful11,value11]
    cases b <;> norm_num
  · cases b <;> norm_num
  cases b <;> norm_num

lemma good13 : Valid 13 12 1 := by
  unfold Valid
  decide +kernel

lemma check13 (b : Bool) : weighted 13 12 1 b = (if b then 9488 else 8080) ∧
    simple 13 12 1 b = (if b then 322 else 324) := by
  apply decode
  · rw [value13]
    cases b <;> norm_num
  · cases b <;> norm_num
  cases b <;> norm_num

lemma good17 : Valid 17 4 2 := by
  unfold Valid
  decide +kernel

lemma check17 (b : Bool) : weighted 17 4 2 b = (if b then -113344 else -113344) ∧
    simple 17 4 2 b = (if b then 3360 else 3360) := by
  apply decode
  · rw [sample (by decide) lawful17,value17]
    cases b <;> norm_num
  · cases b <;> norm_num
  cases b <;> norm_num

lemma good19 : Valid 19 6 3 := by
  unfold Valid
  decide +kernel

lemma check19 (b : Bool) : weighted 19 6 3 b = (if b then 963168 else 957360) ∧
    simple 19 6 3 b = (if b then 17850 else 17850) := by
  apply decode
  · rw [sample (by decide) lawful19,value19]
    cases b <;> norm_num
  · cases b <;> norm_num
  cases b <;> norm_num

lemma good31 : Valid 31 1 5 := by
  unfold Valid
  decide +kernel

lemma check31 (b : Bool) : weighted 31 1 5 b = (if b then 11063520 else 11063520) ∧
    simple 31 1 5 b = (if b then 198450 else 198450) := by
  apply decode
  · rw [sample (by decide) lawful31,value31]
    cases b <;> norm_num
  · cases b <;> norm_num
  cases b <;> norm_num

end
end Linnik2.Cinnamon

end

/- Cinnamon43 -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

end
end Linnik2.Cinnamon

end

/- Cinnamon73 -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

end
end Linnik2.Cinnamon

end

/- Cinnamon127 -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

end
end Linnik2.Cinnamon

end

/- CinnamonLarger -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

lemma good43 : Valid 43 2 7 := by
  unfold Valid
  decide +kernel

lemma check43 (b : Bool) : weighted 43 2 7 b = (if b then 8053248 else 8053248) ∧
    simple 43 2 7 b = (if b then 147000 else 147000) := by
  apply decode
  · rw [sample (by decide) lawful43,value43]
    cases b <;> norm_num
  · cases b <;> norm_num
  cases b <;> norm_num

lemma good73 : Valid 73 3 3 := by
  unfold Valid
  decide +kernel

lemma check73 (b : Bool) : weighted 73 3 3 b = (if b then 485520 else 485520) ∧
    simple 73 3 3 b = (if b then 9639 else 9639) := by
  apply decode
  · rw [sample (by decide) lawful73,value73]
    cases b <;> norm_num
  · cases b <;> norm_num
  cases b <;> norm_num

lemma good127 : Valid 127 1 7 := by
  unfold Valid
  decide +kernel

lemma check127 (b : Bool) : weighted 127 1 7 b = (if b then 22372896 else 22372896) ∧
    simple 127 1 7 b = (if b then 401310 else 401310) := by
  apply decode
  · rw [sample (by decide) lawful127,value127]
    cases b <;> norm_num
  · cases b <;> norm_num
  cases b <;> norm_num

end
end Linnik2.Cinnamon

end

/- CinnamonTotal -/
section
namespace Linnik2.Cinnamon
open Finset Mint
open scoped BigOperators Classical
noncomputable section
variable {p g r n : ℕ}

variable [NeZero n]

lemma listed (f : ℕ → ℝ) :
    ∑ p ∈ pack, f p = f 11 + f 13 + f 17 + f 19 + f 31 + f 43 + f 73 + f 127 := by
  norm_num [pack]
  ring

theorem respond_all (b : Bool) (hn : 2520 ∣ n) :
    ∑ p ∈ pack, respond n p b =
      if b then -3187407991278167 / 1312563662576034120
      else -1126826246639389 / 437521220858678040 := by
  rw [listed]
  rw [result good11 b ((by decide : 12*5 ∣ 2520).trans hn),(check11 b).1]
  rw [result good13 b ((by decide : 12*1 ∣ 2520).trans hn),(check13 b).1]
  rw [result good17 b ((by decide : 12*2 ∣ 2520).trans hn),(check17 b).1]
  rw [result good19 b ((by decide : 12*3 ∣ 2520).trans hn),(check19 b).1]
  rw [result good31 b ((by decide : 12*5 ∣ 2520).trans hn),(check31 b).1]
  rw [result good43 b ((by decide : 12*7 ∣ 2520).trans hn),(check43 b).1]
  rw [result good73 b ((by decide : 12*3 ∣ 2520).trans hn),(check73 b).1]
  rw [result good127 b ((by decide : 12*7 ∣ 2520).trans hn),(check127 b).1]
  cases b <;> norm_num

theorem meanFee_all (b : Bool) (hn : 2520 ∣ n) :
    ∑ p ∈ pack, meanFee n p b =
      if b then -483470913503 / 926274106800000
      else -445547118503 / 926274106800000 := by
  rw [listed]
  rw [result_mean good11 b ((by decide : 12*5 ∣ 2520).trans hn),(check11 b).2]
  rw [result_mean good13 b ((by decide : 12*1 ∣ 2520).trans hn),(check13 b).2]
  rw [result_mean good17 b ((by decide : 12*2 ∣ 2520).trans hn),(check17 b).2]
  rw [result_mean good19 b ((by decide : 12*3 ∣ 2520).trans hn),(check19 b).2]
  rw [result_mean good31 b ((by decide : 12*5 ∣ 2520).trans hn),(check31 b).2]
  rw [result_mean good43 b ((by decide : 12*7 ∣ 2520).trans hn),(check43 b).2]
  rw [result_mean good73 b ((by decide : 12*3 ∣ 2520).trans hn),(check73 b).2]
  rw [result_mean good127 b ((by decide : 12*7 ∣ 2520).trans hn),(check127 b).2]
  cases b <;> norm_num

theorem signs (b : Bool) (hn : 2520 ∣ n) :
    (∑ p ∈ pack, respond n p b) ≤ -0.002428 ∧
      -0.000522 ≤ ∑ p ∈ pack, meanFee n p b := by
  rw [respond_all b hn,meanFee_all b hn]
  cases b <;> norm_num

end
end Linnik2.Cinnamon

end

/- CaperData -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

def remnant (s : ℕ) := s ≠ 1 ∧ s ∉ Cinnamon.pack

end
end Linnik2.Caper

end

/- CaperRound -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

abbrev target : ℝ := 100000000000000
lemma rounding {x : ℝ} (a d : ℕ) (hd : 0 < d) (h : x*d ≤ a) :
    x * target ≤ ((a * 100000000000000 / d + 1 : ℕ):ℝ) := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
  rw [mul_right_comm x]
  refine (mul_le_mul_of_nonneg_right h (by norm_num [target] : (0:ℝ) ≤ target)).trans ?_
  unfold target
  have he : a * 100000000000000 < (a * 100000000000000 / d + 1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  exact_mod_cast he.le

lemma toll (hg : good q = true) : tailMoment q 3 * target ≤ direct q := by
  have hh := ord_positive hg
  have ht : 0 < tot q := (tot_eq hg) ▸ Nat.totient_pos.mpr ((good_iff q).mp hg).2.1.pos
  have ho := ((good_iff q).mp hg).2.1
  unfold direct
  split
  next hl =>
    refine rounding _ _ (by positivity) ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,tailMoment,tot_eq hg,←mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
    exact (prim_scaled hg hl (j:=3) (by decide) (by decide)).le
  refine rounding _ _ (by positivity) ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,tailMoment,tot_eq hg,←mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (prim_bound ho (ord_eq hg) 2) (by positivity)).trans_eq ?_
  field_simp

lemma toll_mass (hg : good q = true) :
    Chestnut.mass q * target ≤
      ((q * 100000000000000 / (tot q ^ 2 * ord q) + 1:ℕ):ℝ) := by
  have hh := ord_positive hg
  have ht : 0 < tot q := (tot_eq hg) ▸ Nat.totient_pos.mpr ((good_iff q).mp hg).2.1.pos
  refine rounding _ _ (by positivity) ?_
  rw [Nat.cast_mul,Nat.cast_pow,Chestnut.mass,tailWeight,tailOrder,ord_eq hg,tot_eq hg]
  field_simp
  exact le_rfl

end
end Linnik2.Caper

end

/- CaperOffer -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {b : Bool}
def phaseMass (b : Bool) : ℝ := if b then 0.00720295 else 0.01388406
def phaseFee (b : Bool) : ℝ := if b then 0.000190419 else 0.000066667

lemma rate_upper (b : Bool) :
    (∑ q ∈ Sumac.pack, (rate b q:ℝ)) ≤ phaseMass b * target := by
  rw [←Nat.cast_sum,Sumac.pack,←Sumac.test_eq]
  cases b
  · exact (Nat.cast_le.mpr main0).trans (by norm_num [target,phaseMass])
  exact (Nat.cast_le.mpr main1).trans (by norm_num [target,phaseMass])

lemma offer_upper (b : Bool) :
    (∑ q ∈ Sumac.pack, (offer b q:ℝ)) ≤ phaseFee b * target := by
  rw [←Nat.cast_sum,Sumac.pack,←Sumac.test_eq]
  cases b
  · exact (Nat.cast_le.mpr pay0).trans (by norm_num [target,phaseFee])
  exact (Nat.cast_le.mpr pay1).trans (by norm_num [target,phaseFee])

lemma restrict_mass (hs : S ⊆ Sumac.pack)
    (ht : ∀ q ∈ S, want b q ∧ q.Coprime 105) :
    ∑ q ∈ S, Chestnut.mass q ≤ phaseMass b := by
  have he (q : ℕ) (h : q ∈ S) : Chestnut.mass q * target ≤ rate b q := by
    have hg : q.gcd 105 = 1 := (ht q h).2
    rw [rate,ite_eq_left (by simp [(ht q h).1,hg])]
    exact toll_mass (Sumac.criterion (hs h))
  apply le_of_mul_le_mul_right _ (by norm_num [target] : (0:ℝ) < target)
  rw [sum_mul]
  exact (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Nat.cast_nonneg _)).trans (rate_upper _))

end
end Linnik2.Caper

end

/- CaperFee -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {b : Bool} {u : ℕ → ℕ → ℂ}

def Allowed (u : ℕ → ℕ → ℂ) (S : Finset ℕ) :=
  ∀ q ∈ S, ∀ a ∈ openNumerators q, ‖u q a‖ ≤ amp q * ‖oddOrbitLimit q a‖^3

lemma Allowed.cube (h : Allowed u S) : Hawthorn.Cube u S := by
  intro q hq a ha
  refine (h q hq a ha).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold amp
  split <;> norm_num

lemma scale_energy (h : Allowed u S) (hq : q ∈ S) :
    Arcade.energy u q ≤ (amp q:ℝ)^2*tailMoment q 3 := by
  rw [Arcade.energy,tailMoment,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [prim,mul_sum]
  refine sum_le_sum fun a ha => (pow_le_pow_left₀ (norm_nonneg _) (h q hq a ha) 2).trans_eq ?_
  ring

lemma restrict_fee (hs : S ⊆ Sumac.pack) (h : Allowed u S)
    (ht : ∀ q ∈ S, want b (outer 105 q)) :
    ∑ q ∈ S, Arcade.energy u q ≤ phaseFee b := by
  have he (q : ℕ) (hq : q ∈ S) : Arcade.energy u q * target ≤ offer b q := by
    rw [offer,ite_eq_left (ht _ hq),Nat.cast_mul,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right (scale_energy h hq)
      (by norm_num [target] : (0:ℝ) ≤ target)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (toll (Sumac.criterion (hs hq))) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (by norm_num [target] : (0:ℝ) < target)
  rw [sum_mul]
  exact (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Nat.cast_nonneg _)).trans (offer_upper _))

lemma mem (hq : Odd q ∧ Squarefree q) (ht : q < 16384) : q ∈ Sumac.pack := by
  rw [Sumac.pack,head_eq]
  exact mem_filter.mpr ⟨mem_range.mpr ht,(good_iff _).mpr ⟨ht,hq⟩⟩

lemma big (hw : want false s) : s ≤ 156 := by
  by_contra! h
  simp [want,h] at hw

lemma small_group (hp : 0 < q) (hw : want false (outer 105 q)) : q < 16384 := by
  have hh := Nat.mul_le_mul_left 105 (big hw)
  have hd := Hawthorn.inner_dvd 105 q
  have h₁ := Nat.pos_of_dvd_of_pos (Hawthorn.outer_dvd 105 q) hp
  have hu := Nat.le_of_dvd (by positivity : 0 < 105*outer 105 q) hd
  omega

end
end Linnik2.Caper

end

/- CaperGroup -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {b : Bool} {u : ℕ → ℕ → ℂ}

def saved (b : Bool) := phaseMass b + if b then 0.003597 else 0
def paid (b : Bool) := phaseFee b + if b then 4 * 0.0009145 / 4.735 else 0

lemma images (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, want b (outer 105 q)) :
    ∀ s ∈ S.image (outer 105), (Odd s ∧ Squarefree s) ∧ want b s ∧ s.Coprime 105 := by
  intro s hs
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
  have hd := Hawthorn.outer_dvd 105 q
  exact ⟨⟨(h _ hq).1.of_dvd_nat hd,(h _ hq).2.squarefree_of_dvd hd⟩,ht _ hq,
    (Hawthorn.outer_free (h _ hq).2 (h _ hq).1.pos).symm⟩

lemma reuse (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, want b (outer 105 q)) :
    ∑ s ∈ S.image (outer 105), Chestnut.mass s ≤ saved b := by
  let U := S.image (outer 105)
  have hh := images h ht
  rw [saved,←sum_filter_add_sum_filter_not U (fun s => s < 16384)]
  refine add_le_add (restrict_mass (fun s hs => mem (hh _ (mem_filter.mp hs).1).1
    (mem_filter.mp hs).2) (fun s hs => (hh _ (mem_filter.mp hs).1).2)) ?_
  cases b
  · refine le_of_eq (sum_eq_zero ?_)
    intro s hs
    have hl := big (hh _ (mem_filter.mp hs).1).2.1
    have ht' := (mem_filter.mp hs).2
    omega
  exact Sumac.far (fun s hs => (hh _ (mem_filter.mp hs).1).1)
    (fun s hs => not_lt.mp (mem_filter.mp hs).2)

lemma billed (h : ∀ q ∈ S, Odd q ∧ Squarefree q) (ht : ∀ q ∈ S, want b (outer 105 q))
    (hu : Allowed u S) :
    ∑ q ∈ S, Arcade.energy u q ≤ paid b := by
  rw [paid,←sum_filter_add_sum_filter_not S (fun q => q < 16384)]
  refine add_le_add (restrict_fee (fun q hq => mem (h _ (mem_filter.mp hq).1)
    (mem_filter.mp hq).2) (fun q hq => hu _ (mem_filter.mp hq).1)
    (fun q hq => ht _ (mem_filter.mp hq).1)) ?_
  cases b
  · refine le_of_eq (sum_eq_zero ?_)
    intro q hq
    obtain ⟨hq,he⟩ := mem_filter.mp hq
    exact (he (small_group (h _ hq).1.pos (ht _ hq))).elim
  exact Hawthorn.cube_sum (fun q hq => hu.cube _ (mem_filter.mp hq).1)
    (fun q hq => h _ (mem_filter.mp hq).1) (fun q hq => not_lt.mp (mem_filter.mp hq).2)

end
end Linnik2.Caper

end

/- CaperCost -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {b : Bool} {u : ℕ → ℕ → ℂ}
variable [NeZero Q] [NeZero n]

def factor : ℝ := 4*(16/15)*(1728/1715)
def quote (b : Bool) : ℝ := if b then 0.020505 else 0.006118

lemma rounding_fee (b : Bool) {x : ℝ} (hx : x^2 ≤ saved b * (105/48 * paid b)) :
    factor*x ≤ quote b := by
  have ht : (factor*x)^2 ≤ (quote b)^2 := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hx (sq_nonneg factor)).trans ?_
    cases b <;> norm_num [factor,saved,paid,phaseFee,phaseMass,quote]
  have hn : 0 ≤ quote b := by cases b <;> norm_num [quote]
  nlinarith only [ht,hn]

lemma hit_cost (w : Wide Q n) (hd : 105 ∣ Q) (hq : S ⊆ Q.divisors)
    (ht : ∀ q ∈ S, want b (outer 105 q)) (hu : Allowed u S)
    (f : Fin n → (ZMod 105)ˣ → ℂ) (hf : (𝔼 i, 𝔼 b, ‖f i b‖^2) ≤ 1) (m : Bool) :
    factor * ‖Hawthorn.hit hd f S u m‖ ≤ quote b := by
  have h : ∀ q ∈ S, Odd q ∧ Squarefree q := fun q hq' =>
    ⟨w.odd.of_dvd_nat (Nat.dvd_of_mem_divisors (hq hq')),
      w.sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (hq hq'))⟩
  have hb : Hawthorn.budget f ≤ 105/48 := by
    rw [Hawthorn.budget,show Nat.totient 105 = 48 by decide]
    norm_num1
    linarith only [hf]
  have hn : 0 ≤ ∑ q ∈ S, Arcade.energy u q :=
    sum_nonneg fun _ _ => Hawthorn.price_nn _ _
  refine rounding_fee b ((Hawthorn.grouped w hd hq u f m).trans
    (mul_le_mul (reuse h ht) (mul_le_mul hb (billed h ht hu) hn (by norm_num))
    (mul_nonneg (Hawthorn.budget_nn f) hn) ?_))
  exact (sum_nonneg fun _ _ => Chestnut.nn _).trans (reuse h ht)

end
end Linnik2.Caper

end

/- CaperResidual -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {u : ℕ → ℕ → ℂ}
variable [NeZero Q] [NeZero n]

lemma partition (hq : S ⊆ Q.divisors) (f : ℕ → Prop) [DecidablePred f] (x : ZMod Q) :
    compose Q S u x = compose Q (S.filter f) u x +
      compose Q (S.filter (fun q => ¬f q)) u x := by
  rw [crop hq,crop ((filter_subset _ _).trans hq),crop ((filter_subset _ _).trans hq),
    sum_filter_add_sum_filter_not]

omit [NeZero n] in
lemma cut (hd : 105 ∣ Q) (hq : S ⊆ Q.divisors)
    (f : Fin n → (ZMod 105)ˣ → ℂ) (m : Bool) (p : ℕ → Prop) [DecidablePred p] :
    Hawthorn.hit hd f S u m = Hawthorn.hit hd f (S.filter p) u m +
      Hawthorn.hit hd f (S.filter fun q => ¬p q) u m := by
  simp only [Hawthorn.hit,partition hq p,mul_add,expect_add_distrib]

theorem residual (w : Wide Q n) (hd : 105 ∣ Q) (hq : S ⊆ Q.divisors)
    (ht : ∀ q ∈ S, remnant (outer 105 q)) (hu : Allowed u S)
    (f : Fin n → (ZMod 105)ˣ → ℂ) (hf : (𝔼 i, 𝔼 b, ‖f i b‖^2) ≤ 1) (m : Bool) :
    factor * ‖Hawthorn.hit hd f S u m‖ ≤ 0.026623 := by
  let p := fun q => 156 < outer 105 q
  let : DecidablePred p := fun q => Nat.decLt _ _
  have h₁ : ∀ q ∈ S.filter p, want true (outer 105 q) := by
    intro q hq
    obtain ⟨h₀,hq⟩ := mem_filter.mp hq
    change 156 < outer 105 q at hq
    simp [want,(ht q h₀).1,(ht q h₀).2,hq]
  have h₂ : ∀ q ∈ S.filter (fun q => ¬p q), want false (outer 105 q) := by
    intro q hq
    obtain ⟨h₀,hq⟩ := mem_filter.mp hq
    change ¬156 < outer 105 q at hq
    simp [want,(ht q h₀).1,(ht q h₀).2,hq]
  rw [cut hd hq f m p]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num [factor] :
    0 ≤ factor)).trans ?_
  rw [mul_add]
  exact (add_le_add
    (hit_cost (u:=u) w hd ((filter_subset p S).trans hq) h₁
      (fun q hq => hu _ (mem_filter.mp hq).1) f hf m)
    (hit_cost (u:=u) w hd ((filter_subset (fun q => ¬p q) S).trans hq) h₂
      (fun q hq => hu _ (mem_filter.mp hq).1) f hf m)).trans (by norm_num [quote])

end
end Linnik2.Caper

end

/- CaperWave -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {a d j k : ℕ}
def sign (q : ℕ) : ℂ := if 3 ∣ q then -2 else 1
def twist (j k q a : ℕ) := sign q * tone j k q a
lemma twist_cost {j k : ℕ} (ht : j+k = 3) (S : Finset ℕ) : Allowed (twist j k) S := by
  intro q _ a _
  simp only [twist,tone,norm_mul,norm_pow,Complex.norm_conj,←pow_add,ht]
  unfold sign amp
  split <;> norm_num

variable [NeZero Q] [NeZero n] (w : Wide Q n)
include w
lemma push (S : Finset ℕ) (j k : ℕ) (x : ZMod Q) :
    (𝔼 i : Fin n, compose Q S (twist j k) (x+spark i)) =
    compose Q S (twist (j+1) k) x := by
  rw [compose_twist]
  refine congrFun (compose_congr S ?_) _
  intro r hr a _
  have hd := Nat.dvd_of_mem_divisors hr
  change twist j k r a * weight spark r a = twist (j+1) k r a
  rw [weight,spark_mean hd (w.odd.of_dvd_nat hd) (w.cycle.of_dvd hd),twist,twist,tone,tone,pow_succ]
  ring

lemma pull (S : Finset ℕ) (j k : ℕ) (x : ZMod Q) :
    (𝔼 i : Fin n, compose Q S (twist j k) (x-spark i)) =
    compose Q S (twist j (k+1)) x := by
  have e := compose_twist S (twist j k) (-(spark (Q:=Q) (n:=n))) x
  simp only [Pi.neg_apply,←sub_eq_add_neg] at e
  rw [e]
  refine congrFun (compose_congr S ?_) _
  intro r hr a _
  have hd := Nat.dvd_of_mem_divisors hr
  simp only [Pi.mul_apply,twist]
  rw [weight_neg spark hd,weight,
    spark_mean hd (w.odd.of_dvd_nat hd) (w.cycle.of_dvd hd),tone,tone,pow_succ]
  ring

end
end Linnik2.Caper

end

/- CaperSpectrum -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {d m : ℕ} [NeZero Q] [NeZero d]

omit [NeZero Q] in
lemma clean3 (hd : 3*d ∣ Q) (hs : Squarefree Q) (hr : r ∈ (3*d).divisors) :
    r ∈ d.divisors ↔ ¬ 3 ∣ r := by
  have hc := Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd hd)
  rw [Nat.mem_divisors,and_iff_left (NeZero.ne _)]
  refine ⟨fun h h3 => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
    (dvd_refl _) (h3.trans h) hc,fun h => ?_⟩
  exact (Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr h)).dvd_of_dvd_mul_left
    (Nat.dvd_of_mem_divisors hr)

lemma spectrum (hd : 3*d ∣ Q) (hs : Squarefree Q) (x : ZMod Q) :
    compose Q (3*d).divisors (twist 0 0) x =
      3*compose Q d.divisors (tone 0 0) x - 2*compose Q (3*d).divisors (tone 0 0) x := by
  have h₁ : d.divisors ⊆ (3*d).divisors :=
    Nat.divisors_subset_of_dvd (NeZero.ne _) (dvd_mul_left _ _)
  have h₂ : (3*d).divisors ⊆ Q.divisors := Nat.divisors_subset_of_dvd (NeZero.ne Q) hd
  have he : (3*d).divisors.filter (· ∈ d.divisors) = d.divisors := by
    ext r
    exact mem_filter.trans (and_iff_right_of_imp (fun h => h₁ h))
  rw [crop h₂,crop (h₁.trans h₂),crop h₂,←he,sum_filter]
  simp only [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun r hr => ?_
  by_cases h : 3 ∣ r
  · simp only [ite_eq_right (mt (clean3 hd hs hr).mp (not_not.mpr h)),
      mul_zero,zero_sub,←sum_neg_distrib,twist,sign,h,ite_true]
    exact sum_congr rfl fun a _ => by ring
  rw [ite_eq_left ((clean3 hd hs hr).mpr h),mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun a _ => by rw [twist,sign,ite_eq_right h]; ring

def lower (hd : d ∣ Q) (x : ZMod Q) := ZMod.castHom hd (ZMod d) x
def select (hd : 3*d ∣ Q) (x : ZMod Q) : ℝ :=
  if lower ((dvd_mul_right 3 d).trans hd) x = 0 then
    3*baseWeight d (lower ((dvd_mul_left d 3).trans hd) x) else 0

end
end Linnik2.Caper

end

/- CaperSelect -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {d e m p : ℕ} [NeZero Q] [NeZero d] [NeZero e] [NeZero m] [NeZero p]

omit [NeZero d] [NeZero e] in
lemma lower_twice (hd : d ∣ Q) (he : e ∣ d) (x : ZMod Q) :
    lower he (lower hd x) = lower (he.trans hd) x := by
  rw [←ZMod.natCast_zmod_val x]
  simp only [lower,map_natCast]

lemma lower_weight (hd : d ∣ Q) (hm : m ∣ Q) (hc : d.Coprime m) (x : ZMod Q) :
    baseWeight (d*m) (lower (hc.mul_dvd_of_dvd_of_dvd hd hm) x) =
      baseWeight d (lower hd x) * baseWeight m (lower hm x) := by
  rw [WheelCRT.baseWeight_mul hc]
  change baseWeight d (lower _ (lower _ x)) * baseWeight m (lower _ (lower _ x)) = _
  rw [lower_twice,lower_twice]

lemma selected (hd : 3*d ∣ Q) (hs : Squarefree Q) (x : ZMod Q) :
    compose Q (3*d).divisors (twist 0 0) x = (select hd x:ℂ) := by
  have hc := Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd hd)
  have ht : 3 ∣ Q := (dvd_mul_right 3 d).trans hd
  have he : d ∣ Q := (dvd_mul_left d 3).trans hd
  rw [spectrum hd hs,crop_base he (hs.squarefree_of_dvd he),
    crop_base hd (hs.squarefree_of_dvd hd)]
  change 3*(baseWeight d (lower he x):ℂ) - 2*(baseWeight (3*d) (lower hd x):ℂ) = _
  rw [lower_weight ht he hc,select]
  have hz (z : ZMod 3) : baseWeight 3 z = if z = 0 then 0 else 3/2 := by
    simp only [baseWeight,isUnit_iff_ne_zero,show Nat.totient 3 = 2 by decide]
    split_ifs <;> norm_num
    tauto
  rw [hz]
  split <;> push_cast <;> ring

lemma select_extend (hd : 3*d ∣ Q) (he : 3*(d*p) ∣ Q) (hc : d.Coprime p) (x : ZMod Q) :
    select he x = select hd x * baseWeight p
      (lower ((dvd_mul_left p d).trans ((dvd_mul_left (d*p) 3).trans he)) x) := by
  have hj := (dvd_mul_left d 3).trans hd
  have hk := (dvd_mul_left p d).trans ((dvd_mul_left (d*p) 3).trans he)
  simp only [select,lower_weight hj hk hc,ite_mul,zero_mul,mul_assoc]

end
end Linnik2.Caper

end

/- CaperShell -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable {d e p : ℕ}

lemma divide (hr : Squarefree r) : r ∣ 105*s ↔ outer 105 r ∣ s := by
  have hc := Hawthorn.outer_free (d:=105) hr (Nat.pos_of_ne_zero hr.ne_zero)
  exact ⟨fun h => hc.symm.dvd_of_dvd_mul_left ((Hawthorn.outer_dvd 105 r).trans h),
    fun h => (Hawthorn.inner_dvd 105 r).trans (mul_dvd_mul (dvd_refl _) h)⟩

lemma centre_dvd (hr : Squarefree r) : r ∣ 105 ↔ outer 105 r = 1 := by
  simpa only [mul_one,Nat.dvd_one] using divide (s:=1) hr

def ringSet (Q s : ℕ) := Q.divisors.filter fun r => outer 105 r = s

lemma centre (hd : 105 ∣ Q) (hs : Squarefree Q) : ringSet Q 1 = Nat.divisors 105 := by
  ext r
  rw [ringSet,mem_filter]
  have hb : Nat.divisors 105 ⊆ Q.divisors := Nat.divisors_subset_of_dvd hs.ne_zero hd
  by_cases h : r ∈ Q.divisors
  · rw [and_iff_right h,Nat.mem_divisors,and_iff_left (by decide),
      centre_dvd (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors h))]
  exact ⟨fun hh => (h hh.1).elim,fun hh => (h (hb hh)).elim⟩

lemma disj (Q : ℕ) (h : d ≠ e) : Disjoint (ringSet Q d) (ringSet Q e) :=
  disjoint_left.mpr fun _ hd he => h ((mem_filter.mp hd).2.symm.trans (mem_filter.mp he).2)

lemma both (hp : Nat.Prime p) (hd : 3*(35*p) ∣ Q) (hs : Squarefree Q) :
    ringSet Q 1 ∪ ringSet Q p = (3*(35*p)).divisors := by
  rw [←mul_assoc] at hd ⊢
  have hb : (105*p).divisors ⊆ Q.divisors := Nat.divisors_subset_of_dvd hs.ne_zero hd
  ext r
  simp only [ringSet,mem_union,mem_filter,←and_or_left]
  by_cases h : r ∈ Q.divisors
  · have ho : 105*p ≠ 0 := mul_ne_zero (by decide) hp.ne_zero
    change _ ↔ r ∈ (105*p).divisors
    rw [and_iff_right h,Nat.mem_divisors,and_iff_left ho,
      divide (hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors h)),(Nat.dvd_prime hp)]
  have hx : r ∉ (105*p).divisors := fun hr => h (hb hr)
  change _ ↔ r ∈ (105*p).divisors
  simp [h,hx]

end
end Linnik2.Caper

end

/- CaperPack -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack)
variable {p : ℕ}
def leftover (Q : ℕ) := Q.divisors.filter fun r => outer 105 r ∉ insert 1 pack
lemma leftover_sub (Q : ℕ) : leftover Q ⊆ Q.divisors := filter_subset _ _
lemma leftover_ok (h : q ∈ leftover Q) : remnant (outer 105 q) := by
  simpa only [mem_insert,not_or,remnant] using (mem_filter.mp h).2

lemma ring_sub (Q s : ℕ) : ringSet Q s ⊆ Q.divisors := filter_subset _ _
lemma untouched : 1 ∉ pack := by decide
lemma pack_prime (hp : p ∈ pack) : p.Prime ∧ (105:ℕ).Coprime p := by
  have he : ∀ p ∈ pack, Nat.Prime p ∧ (105:ℕ).Coprime p := by decide +kernel
  exact he p hp

lemma grouping {M : Type} [AddCommMonoid M] (Q : ℕ) (f : ℕ → M) :
    ∑ r ∈ Q.divisors, f r =
      ((∑ r ∈ ringSet Q 1, f r) + ∑ p ∈ pack, ∑ r ∈ ringSet Q p, f r) +
      ∑ r ∈ leftover Q, f r := by
  let R := insert 1 pack
  let A := Q.divisors.filter (fun r => outer 105 r ∈ R)
  have he (p : ℕ) (h : p ∈ R) :
      A.filter (fun r => outer 105 r = p) = ringSet Q p := by
    ext r
    simp only [A,mem_filter,ringSet]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.symm ▸ h⟩,t.2⟩⟩
  have hh (r : ℕ) (hr : r ∈ A) : outer 105 r ∈ R := (mem_filter.mp hr).2
  rw [←sum_filter_add_sum_filter_not Q.divisors (fun r => outer 105 r ∈ R)]
  refine congrArg (· + _) ?_
  refine (sum_fiberwise_of_maps_to hh f).symm.trans ?_
  refine (sum_congr (s₂:=R) rfl (g:=fun p => ∑ r ∈ ringSet Q p, f r)
    (fun p h => by rw [he p h])).trans ?_
  exact sum_insert untouched

end
end Linnik2.Caper

end

/- CaperExpand -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack)
variable {p : ℕ} [NeZero Q]

def panel (q : ℕ) (x : ZMod Q) := compose Q (ringSet Q q) (twist 0 0) x

lemma decomposition (x : ZMod Q) :
    compose Q Q.divisors (twist 0 0) x =
      (panel 1 x + ∑ p ∈ pack, panel p x) + compose Q (leftover Q) (twist 0 0) x := by
  simp only [panel,crop (Subset.refl _),crop (ring_sub _ _),crop (leftover_sub _)]
  exact grouping Q _

lemma at_one (hs : Squarefree Q) (hd : 3*35 ∣ Q) (x : ZMod Q) :
    panel 1 x = (select hd x:ℂ) := by
  rw [panel,centre hd hs]
  exact selected hd hs x

lemma at_more (hs : Squarefree Q) (hp : Nat.Prime p) [NeZero p]
    (he : 3*(35*p) ∣ Q) (x : ZMod Q) :
    panel 1 x + panel p x = (select he x:ℂ) := by
  rw [←selected he hs,crop (Nat.divisors_subset_of_dvd hs.ne_zero he),
    ←both hp he hs,sum_union (disj Q hp.ne_one.symm),panel,panel,crop (ring_sub Q 1),
    crop (ring_sub Q p)]

lemma at_prime (hs : Squarefree Q) (hd : 3*35 ∣ Q) (hp : p ∈ pack) [NeZero p]
    (he : p ∣ Q) (x : ZMod Q) :
    panel p x = (select hd x:ℂ) * ((baseWeight p (lower he x):ℂ)-1) := by
  have hc := (pack_prime hp).2
  have hv : 3*(35*p) ∣ Q := by
    rw [←mul_assoc]
    exact hc.mul_dvd_of_dvd_of_dvd hd he
  have hj : Nat.Coprime 35 p := hc.of_dvd_left (by decide)
  have hh := at_more hs (pack_prime hp).1 hv x
  rw [at_one hs hd,select_extend hd hv hj,Complex.ofReal_mul] at hh
  rw [mul_sub,mul_one,eq_sub_iff_add_eq,add_comm]
  exact hh

end
end Linnik2.Caper

end

/- CaperSpread -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable [NeZero Q] [NeZero n]

def disp (i j k l : Fin n) : ZMod Q := spark i + spark j - spark k - spark l

def spread (x : ZMod Q) (f : Fin n → ℂ) (U : ZMod Q → ℂ) :=
  𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, (f i+f j+f k+f l) * U (x+disp i j k l)

def first (x : ZMod Q) (f : Fin n → ℂ) (U : ZMod Q → ℂ) :=
  𝔼 i, f i * 𝔼 j : Fin n, 𝔼 k : Fin n, 𝔼 l : Fin n, U (x+spark i+spark j-spark k-spark l)
def last (x : ZMod Q) (f : Fin n → ℂ) (U : ZMod Q → ℂ) :=
  𝔼 i, f i * 𝔼 j : Fin n, 𝔼 k : Fin n, 𝔼 l : Fin n, U (x-spark i+spark j+spark k-spark l)

omit [NeZero n] [NeZero Q] in
lemma two (x : ZMod Q) (f : Fin n → ℂ) (U : ZMod Q → ℂ) :
    spread x f U = first x f U + first x f U + last x f U + last x f U := by
  simp only [spread,first,last,disp,add_mul,expect_add_distrib,mul_expect]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_) ?_
  · simp only [add_sub_assoc,add_assoc]
  · rw [expect_comm]
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
    simp only [add_comm (spark (Q:=Q) j) (spark i),add_sub_assoc,add_assoc]
  · conv_lhs => arg 2; ext; rw [expect_comm]
    rw [expect_comm]
    exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
      expect_congr rfl fun l _ => by congr 2; abel
  conv_lhs => arg 2; ext; arg 2; ext; rw [expect_comm]
  conv_lhs => arg 2; ext; rw [expect_comm]
  rw [expect_comm]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
    expect_congr rfl fun l _ => by congr 2; abel

end
end Linnik2.Caper

end

/- CaperProjection -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

variable [NeZero Q] [NeZero n]

def rawScore (hd : 105 ∣ Q) (f : Fin n → (ZMod 105)ˣ → ℂ) (U : ZMod Q → ℂ) :=
  𝔼 b : (ZMod Q)ˣ, spread b.val (fun i => f i (ZMod.unitsMap hd b)) U

lemma positive (w : Wide Q n) (hd : 105 ∣ Q) (f : Fin n → (ZMod 105)ˣ → ℂ) (S : Finset ℕ) :
    (𝔼 b : (ZMod Q)ˣ, first b.val (fun i => f i (ZMod.unitsMap hd b))
        (compose Q S (twist 0 0))) =
      Hawthorn.hit hd f S (twist 1 2) false := by
  simp only [first,pull w,push w,Hawthorn.hit,blaze,Bool.false_eq_true,ite_false]
  rw [expect_comm]

lemma negative (w : Wide Q n) (hd : 105 ∣ Q) (f : Fin n → (ZMod 105)ˣ → ℂ) (S : Finset ℕ) :
    (𝔼 b : (ZMod Q)ˣ, last b.val (fun i => f i (ZMod.unitsMap hd b))
        (compose Q S (twist 0 0))) =
      Hawthorn.hit hd f S (twist 2 1) true := by
  simp only [last,pull w,push w,Hawthorn.hit,blaze,ite_true,←sub_eq_add_neg]
  rw [expect_comm]

def gain : ℝ := (16/15)*(1728/1715)
def projection (hd : 105 ∣ Q) (f : Fin n → (ZMod 105)ˣ → ℂ) (U : ZMod Q → ℂ) :=
  gain * (rawScore hd f U).re

theorem bound (w : Wide Q n) (hd : 105 ∣ Q)
    (f : Fin n → (ZMod 105)ˣ → ℂ) (hf : (𝔼 i, 𝔼 b, ‖f i b‖^2) ≤ 1) :
    |projection hd f (compose Q (leftover Q) (twist 0 0))| ≤ 0.026623 := by
  let S := leftover Q
  let A := Hawthorn.hit hd f S (twist 1 2) false
  let B := Hawthorn.hit hd f S (twist 2 1) true
  have hA : factor * ‖A‖ ≤ 0.026623 :=
    residual w hd (leftover_sub Q) (fun _ => leftover_ok)
      (twist_cost (by decide : 1+2=3) _) f hf false
  have hB : factor * ‖B‖ ≤ 0.026623 :=
    residual w hd (leftover_sub Q) (fun _ => leftover_ok)
      (twist_cost (by decide : 2+1=3) _) f hf true
  have hp : 0 ≤ gain := by norm_num [gain]
  rw [projection,abs_mul,abs_of_nonneg hp]
  simp only [rawScore,two,expect_add_distrib,positive w,negative w]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hp).trans ?_
  change gain * ‖A+A+B+B‖ ≤ _
  have hs : ‖A+A+B+B‖ ≤ ‖A‖+‖A‖+‖B‖+‖B‖ :=
    (norm_add_le ..).trans (add_le_add_left ((norm_add_le ..).trans
      (add_le_add_left (norm_add_le ..) _)) _)
  refine (mul_le_mul_of_nonneg_left hs hp).trans ?_
  unfold factor at hA hB
  unfold gain
  linarith only [hA,hB]

end
end Linnik2.Caper

end

/- CaperSpike -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]

lemma spike_iff (p : ℕ) (i j k l : Fin n) :
    onPrime p i j k l = if disp (Q:=p) i j k l = 0 then 1 else 0 := by
  simp only [onPrime,disp,spark,←sub_add_eq_sub_sub,sub_eq_zero,
    ←ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]

lemma rotate (hp : Odd p) (ht : 2^n ≡ 1 [MOD p]) (r i j k l : Fin n) :
    spike p (r+i) (r+j) (r+k) (r+l) = spike p i j k l := by
  have hx : IsUnit (2:ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr hp)
  have he (x : ZMod p) : (2:ZMod p)^r.val*x = 0 ↔ x=0 := (hx.pow _).mul_right_eq_zero
  simp only [spike,spike_iff,disp,Hawthorn.translate ht,←mul_add,←mul_sub,he]
  rfl

lemma reversed (p : ℕ) (i j k l : Fin n) :
    spike p k l i j = spike p i j k l := by
  simp only [spike,onPrime,Nat.ModEq.comm (a:=2^(k.val+1)+2^(l.val+1))]

variable [NeZero p]

lemma unit_average (hp : Nat.Prime p) (x : ZMod p) :
    (𝔼 b : (ZMod p)ˣ, baseWeight p (b.val+x)-1) =
      ((p:ℝ)*(if x=0 then 1 else 0) - 1) / ((p:ℝ)-1)^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hx : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  let c := (p:ℝ)/((p:ℝ)-1)
  have he (b : (ZMod p)ˣ) :
      baseWeight p (b.val+x) = c - if b.val = -x then c else 0 := by
    simp only [baseWeight,isUnit_iff_ne_zero,ne_eq,add_eq_zero_iff_eq_neg,
      Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one,c]
    by_cases h : b.val = -x <;> simp [h]
  simp only [he,expect_sub_distrib,expect_const univ_nonempty]
  by_cases h : x=0
  · subst x
    simp only [neg_zero,Units.ne_zero,ite_false,expect_const univ_nonempty,ite_true]
    unfold c
    field_simp
    ring
  let a : (ZMod p)ˣ := Units.mk0 (-x) (neg_ne_zero.mpr h)
  have hi (b : (ZMod p)ˣ) : b.val = -x ↔ b = a := by change b.val = a.val ↔ b = a; exact Units.ext_iff.symm
  rw [Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
  simp only [hi,sum_ite_eq',mem_univ,ite_true,Nat.cast_sub hp.one_lt.le,Nat.cast_one,ite_eq_right h]
  unfold c
  field_simp
  ring

lemma unit_shift (hp : Nat.Prime p) (i j k l : Fin n) :
    (𝔼 b : (ZMod p)ˣ, (baseWeight p (b.val+disp i j k l):ℂ)-1) =
      (spike p i j k l:ℂ) := by
  have he := unit_average hp (disp (Q:=p) i j k l)
  simp only [spike,spike_iff,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,←he,
    Complex.ofReal_expect,Complex.ofReal_sub,Complex.ofReal_one]

end
end Linnik2.Caper

end

/- CaperStub -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)

def stub (x : R105) : ℕ := if x.val % 3=0 ∧ x.val.Coprime 35 then 1 else 0
def key (x : R105) := if x.val % 3=2 then x+35 else -x+35

lemma legal (b : (ZMod 105)ˣ) : Legal (key b.val) := by
  have h : ∀ x : R105, x.val.Coprime 105 → (key x).val % 3=1 ∧
      (key x).val % 5 ≠ 0 ∧ (key x).val % 7 ≠ 0 := by decide +kernel
  exact h b.val ((ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]; exact b.isUnit))

lemma stub_turn : ∀ x : R105, stub (-x) = stub x := by decide +kernel

lemma stub_add (z d : R105) (hz : Legal z) : stub (z-35+d) = yes z d := by
  have hh : ∀ x : R105, stub (x-35) =
      if x.val % 3=2 ∧ x.val % 5 ≠ 0 ∧ x.val % 7 ≠ 0 then 1 else 0 := by decide +kernel
  have he : (z+d).val % 3=2 ↔ d.val % 3=1 := by
    rw [ZMod.val_add,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 105),Nat.add_mod,hz.1]
    omega
  rw [show z-35+d = z+d-35 by abel,hh,yes]
  simp only [he]

lemma stub_key (b : (ZMod 105)ˣ) (d : R105) :
    stub (b.val+d) = if b.val.val % 3=2 then yes (key b.val) d else yes (key b.val) (-d) := by
  rw [←stub_add _ _ (legal b),←stub_add _ _ (legal b)]
  simp only [key]
  split
  · rw [add_sub_cancel_right]
  rw [add_sub_cancel_right,←neg_add,stub_turn]

lemma select_stub (hd : 3*35 ∣ Q) (x : ZMod Q) :
    select hd x = (105/24:ℝ) * stub (lower hd x) := by
  let y := lower hd x
  rw [select,←lower_twice hd (show 3 ∣ 3*35 by decide),
    ←lower_twice hd (show 35 ∣ 3*35 by decide)]
  change (if lower _ y = 0 then 3*baseWeight 35 (lower _ y) else 0) = 105/24 * (stub y:ℝ)
  have he {d : ℕ} (h : d ∣ 105) : lower h y = (↑y.val : ZMod d) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    exact map_natCast _ _
  simp only [he,baseWeight,ZMod.isUnit_iff_coprime,show Nat.totient 35 = 24 by decide,
    stub,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num <;> tauto

lemma small_spark (i : Fin n) :
    spark (Q:=105) i = expn (time 12 i) := by
  simp only [spark,expn,Mint.lift,time,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,
    Hawthorn.periodic (by decide : 2^12 ≡ 1 [MOD 105])]

omit [NeZero Q] in
lemma lower_add_disp (he : p ∣ Q) (b : (ZMod Q)ˣ) (i j k l : Fin n) :
    lower he (b.val + disp i j k l) = (ZMod.unitsMap he b).val + disp i j k l := by
  simp only [lower,disp,spark,map_add,map_sub,map_pow,map_ofNat]
  rfl

end
end Linnik2.Caper

end

/- CaperPair -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)

abbrev Small := (ZMod 105)ˣ
abbrev Form (n : ℕ) := Fin n → Small → ℝ
def delta (b : Small) (i j k l : Fin n) := (stub (b.val+disp i j k l):ℝ)
def marks (f : Form n) (b : Small) (i j k l : Fin n) := f i b+f j b+f k b+f l b
def cost (f : Form n) (p : ℕ) (b : Small) := 12^4/4410 *
  avg4 (fun i j k l => delta b i j k l * marks f b i j k l * spike p i j k l)
def extend (f : Form n) (i : Fin n) (b : Small) := (f i b:ℂ)

variable [NeZero p]

lemma point (hs : Squarefree Q) (hd : 3*35 ∣ Q) (hp : p ∈ pack) (he : p ∣ Q)
    (b : (ZMod Q)ˣ) (i j k l : Fin n) :
    panel p (b.val + disp i j k l) =
      (↑((105/24:ℝ)*delta (ZMod.unitsMap hd b) i j k l):ℂ) *
      ((baseWeight p ((ZMod.unitsMap he b).val+disp i j k l):ℂ)-1) := by
  rw [at_prime hs hd hp he,select_stub,lower_add_disp,lower_add_disp]
  rfl

def joined (f : Form n) (p : ℕ) [NeZero p] (v : Small × (ZMod p)ˣ) :=
  𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, (marks f v.1 i j k l:ℂ) *
    ((↑((105/24:ℝ)*delta v.1 i j k l):ℂ) * ((baseWeight p (v.2.val+disp i j k l):ℂ)-1))

lemma paired (hs : Squarefree Q) (hd : 3*35 ∣ Q) (hp : p ∈ pack) (he : p ∣ Q)
    (f : Form n) :
    rawScore hd (extend f) (panel p) = 𝔼 v, joined f p v := by
  rw [←sum_fibres _ (branch_onto hd he (pack_prime hp).2) (joined f p)]
  simp only [rawScore,spread,extend,point hs hd hp he,joined,marks,
    branch,MonoidHom.prod_apply,Complex.ofReal_add]

lemma average_joined (hp : Nat.Prime p) (f : Form n) (b : Small) :
    gain * (𝔼 a, joined f p (b,a)).re = cost f p b := by
  unfold joined
  rw [expect_comm]
  conv_lhs => arg 2; arg 1; arg 2; ext; rw [expect_comm]
  conv_lhs => arg 2; arg 1; arg 2; ext; arg 2; ext; rw [expect_comm]
  conv_lhs => arg 2; arg 1; arg 2; ext; arg 2; ext; arg 2; ext; rw [expect_comm]
  simp only [Complex.re_expect,cost,avg4]
  simp only [mul_expect]
  exact expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
    expect_congr rfl fun l _ => by
      rw [←mul_expect,←Complex.re_expect,←mul_expect,←mul_expect,expect_sub_distrib,
        expect_const univ_nonempty,unit_shift hp i j k l,←Complex.ofReal_mul,
        ←Complex.ofReal_mul,Complex.ofReal_re]
      unfold gain
      ring

omit [NeZero p] in
theorem project_prime (hs : Squarefree Q) (hd : 3*35 ∣ Q) (hp : p ∈ pack) (he : p ∣ Q)
    (f : Form n) :
    projection hd (extend f) (panel p) = 𝔼 b, cost f p b := by
  let : NeZero p := ⟨(pack_prime hp).1.ne_zero⟩
  rw [projection,paired hs hd hp he,←univ_product_univ,expect_product,Complex.re_expect,
    mul_expect]
  exact expect_congr rfl fun b _ => average_joined (pack_prime hp).1 f b

end
end Linnik2.Caper

end

/- CaperFamily -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)

def family (H : ℝ → ℝ) (i : Fin n) (b : Small) := H (score (key b.val) (time 12 i))
def cell (z : R105) (i j k l : Fin n) :=
  (four z (time 12 i) (time 12 j) (time 12 k) (time 12 l) : ℝ)
def result (p : ℕ) (g : Fin n → ℝ) (v : Fin n → Fin n → Fin n → Fin n → ℝ) :=
  12^4/4410 * avg4 (fun i j k l => v i j k l * (g i+g j+g k+g l) * spike p i j k l)

lemma reflect_avg (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    avg4 (fun i j k l => F k l i j) = avg4 F := by
  let G (a b : Fin n × Fin n) := F a.1 a.2 b.1 b.2
  have h : (𝔼 b, 𝔼 a, G a b) = 𝔼 a, 𝔼 b, G a b := by rw [expect_comm]
  simp only [←univ_product_univ,expect_product,G] at h
  exact h

lemma reflect_result (p : ℕ) (g : Fin n → ℝ) (v : Fin n → Fin n → Fin n → Fin n → ℝ) :
    result p g (fun i j k l => v k l i j) = result p g v := by
  unfold result
  congr 1
  rw [←reflect_avg (fun i j k l => v i j k l * (g i+g j+g k+g l) * spike p i j k l)]
  congr 1
  funext i j k l
  rw [reversed]
  ring

lemma delta_show (b : Small) (i j k l : Fin n) :
    delta b i j k l =
      if b.val.val % 3=2 then cell (key b.val) i j k l else cell (key b.val) k l i j := by
  have he : -disp (Q:=105) i j k l = disp k l i j := by unfold disp; abel
  rw [delta,stub_key,he]
  simp only [Nat.cast_ite,cell,four,disp,small_spark]

lemma as_result (p : ℕ) (b : Small) (f : Form n) :
    cost f p b = result p (fun i => f i b) (cell (key b.val)) := by
  change result p (fun i => f i b) (delta b) = _
  by_cases h : b.val.val % 3=2
  · rw [show delta (n:=n) b = cell (key b.val) by funext i j k l; rw [delta_show,ite_eq_left h] ]
  rw [show delta (n:=n) b = (fun i j k l => cell (key b.val) k l i j) by
    funext i j k l; rw [delta_show,ite_eq_right h],reflect_result]

end
end Linnik2.Caper

end

/- CaperOrbit -/
section
namespace Linnik2.Caper
open Finset GBLin GBLin.Alias GBLin.AliasPack Arcade GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
open scoped BigOperators Classical ComplexConjugate
noncomputable section
variable {q Q n r s : ℕ} {S : Finset ℕ}
open Hawthorn (outer)

open Cinnamon (pack time avg4 spike onPrime)
variable {p : ℕ} [NeZero Q]
open Mint (Legal R105 four expn yes score)

lemma result_add [NeZero n] (hp : Odd p) (ht : 2^n ≡ 1 [MOD p]) (r : Fin n) (g : Fin n → ℝ)
    (v : Fin n → Fin n → Fin n → Fin n → ℝ) :
    result p g v =
    result p (fun i => g (r+i)) (fun i j k l => v (r+i) (r+j) (r+k) (r+l)) := by
  have he (f : Fin n → ℝ) : (𝔼 i, f (r+i)) = 𝔼 i, f i :=
    Fintype.expect_equiv (Equiv.addLeft r) _ _ fun _ => rfl
  have ha := Cinnamon.reduce4 he
    (fun i j k l => v i j k l * (g i+g j+g k+g l) * spike p i j k l)
  simp only [rotate hp ht] at ha
  exact congrArg (12^4/4410 * ·) ha.symm

lemma clock_add (hn : 12 ∣ n) (r i : Fin n) :
    time 12 (r+i) = time 12 i + time 12 r := by
  ext
  simp only [time,Fin.add_def,Nat.mod_mod_of_dvd _ hn,←Nat.add_mod,add_comm i.val]

variable [NeZero n]

def record (n p : ℕ) (H : ℝ → ℝ) (e : Bool) :=
  result p (fun i : Fin n => H (Mint.core e (time 12 i))) (Cinnamon.row e)

lemma shifted (hp : Odd p) (ht : 2^n ≡ 1 [MOD p]) (hn : 12 ∣ n)
    (H : ℝ → ℝ) (b : Small) (e : Bool) (a : Fin 12)
    (ha : key b.val = Mint.mul a * Mint.start e) :
    cost (n:=n) (family H) p b = record n p H e := by
  let r : Fin n := ⟨a.val,a.isLt.trans_le (Nat.le_of_dvd (NeZero.pos _) hn)⟩
  have hr : time 12 r = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  rw [as_result,result_add hp ht r]
  simp only [family,ha,clock_add hn,hr,Mint.score_orbit,cell,Mint.turn,Mint.lifted]
  cases h : Mint.flip a
  · simp only [Bool.false_eq_true,ite_false]
    rfl
  simp only [ite_true]
  exact reflect_result p _ (Cinnamon.row e)

omit [NeZero n] in
lemma pressure (e : Bool) :
    record n p (fun x => x / 0.27542) e = Cinnamon.respond n p e := by
  unfold record result Cinnamon.respond
  congr 1
  congr 1
  funext i j k l
  simp only [Cinnamon.norm,Cinnamon.demand,Mint.core,Int.cast_add]
  ring

omit [NeZero n] in
lemma neutral (e : Bool) :
    record n p (fun _ => 1 / 4) e = Cinnamon.meanFee n p e := by
  norm_num [record,result,Cinnamon.meanFee]

end
end Linnik2.Caper

end
