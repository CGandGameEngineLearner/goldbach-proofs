import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U65
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger066 for the common LinnikFiveUnconditional environment.

/- OakMass -/
section
namespace Linnik2.Skew.Band.Sedge.Oak
open Finset Real Filter Willow
open scoped Topology BigOperators
noncomputable section
variable {i j n k : ℕ}
open scoped Classical
variable {T v u C D ε δ : ℝ} {p m t d : ℕ}

theorem supply : ∀ᶠ T : ℝ in atTop, ∀ j < 124,
    coins (enhanced j) T - 0.00000001*T ≤ ∑ n ∈ cleaned j T, mu n := by
  obtain ⟨C,hC⟩ := harmonic_exists
  obtain ⟨D,hD⟩ := distribution_exists
  filter_upwards [eventually_ge_atTop (4000*C),eventually_ge_atTop (2000*D),
    eventually_ge_atTop (1000000000000000000*D),
    eventually_ge_atTop (1000000000*(1001*debit C D + 4*C))] with T h₁ h₂ h₃ h₄
  have h : Ready C D T := ⟨hC,hD,by linarith,by linarith⟩
  intro j hj
  have hv := edge_size hj
  have he : 0.0005 ≤ edge j := by linarith only [hv.1]
  have hb := h.jam (by unfold small;linarith only [h₃])
    (show edge j ≤ 1 by linarith only [hv.2])
  have hw := core_size h.H h.pos he
  unfold pad at hw
  linarith only [h.pos,h₄,Ready.more h hj, hb, hw, (pots_bounds h.H h.pos he).2, cleanup j h.pos]

def Confirmed : Prop := ((List.range' 80 44).map (fun j => present j 6)).sum = 23723188

theorem merge (e f g : ℕ → ℕ) (h₁ : ∀ j < 80, e j = f j)
    (h₂ : ∀ j ≥ 80, e j = g j)
    (segment0 : ((List.range' 0 16).map f).sum = 15702198)
    (segment1 : ((List.range' 16 16).map f).sum = 15119820)
    (segment2 : ((List.range' 32 16).map f).sum = 14485095)
    (segment3 : ((List.range' 48 16).map f).sum = 13700874)
    (segment4 : ((List.range' 64 16).map f).sum = 12719813)
    (h : ((List.range' 80 44).map g).sum = 23723188) :
    ((List.range 124).map e).sum = 95450988 := by
  have he : (List.range' 0 80).map e = (List.range' 0 80).map f := by
    refine List.map_congr_left fun x hx => ?_
    exact h₁ x (by simpa using hx)
  have ht : (List.range' 80 44).map e = (List.range' 80 44).map g := by
    refine List.map_congr_left fun x hx => ?_
    exact h₂ x (by simp at hx; omega)
  rw [List.range_eq_range', ←List.range'_append_1 (s:=0) (m:=80) (n:=44),
    List.map_append,List.sum_append, Nat.zero_add,he,ht,h,
    ←List.range'_append_1 (s:=0) (m:=64) (n:=16),
    ←List.range'_append_1 (s:=0) (m:=48) (n:=16),
    ←List.range'_append_1 (s:=0) (m:=32) (n:=16),
    ←List.range'_append_1 (s:=0) (m:=16) (n:=16)]
  simp only [List.map_append,List.sum_append, Nat.zero_add, segment0, segment1, segment2,
    segment3, segment4]

theorem table (h : Confirmed) : ((List.range 124).map enhanced).sum = 95450988 :=
  merge enhanced gainAt (fun j => present j 6)
    (fun j hj => by rw [enhanced,ite_eq_left hj])
    (fun j hj => by rw [enhanced,ite_eq_right (not_lt.mpr hj)])
    segment0 segment1 segment2 segment3 segment4 h
lemma coins_spec (f : ℕ → ℕ) (hf : ((List.range 124).map f).sum = 95450988) (T : ℝ) : ∑ j ∈ range 124, coins (f j) T = 0.047725494*T := by
  have hh (n : ℕ) :
      (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]; simp
  have hn : ∑ i ∈ range 124, (f i:ℝ) = 95450988 := by
    exact_mod_cast ((hh 124).trans hf)
  unfold coins Willow.size
  rw [←sum_mul,←Finset.sum_div,hn]
  ring

lemma coins_total (hg : Confirmed) (T : ℝ) : ∑ j ∈ range 124, coins (enhanced j) T = 0.047725494*T := coins_spec enhanced (table hg) T

theorem supply_total (hg : Confirmed) : ∀ᶠ T : ℝ in atTop,
    0.483593*T ≤ mass (exp (Willow.size 435870*T)) +
      ∑ j ∈ range 124, ∑ n ∈ cleaned j T, mu n := by
  obtain ⟨C,H⟩ := harmonic_exists
  filter_upwards [supply,eventually_ge_atTop (1000000*C)] with T h hT
  have ht : 0 < T := by linarith only [H.pos,hT]
  have he := (abs_le.mp (H.err (one_le_exp_iff.mpr
    (mul_nonneg (Willow.size_nonneg 435870) ht.le)))).1
  rw [log_exp,show Willow.size 435870 = 0.43587 by norm_num [Willow.size] ] at he
  have hu := sum_le_sum (s:=range 124) (fun j hj => h j (mem_range.mp hj))
  rw [sum_sub_distrib,coins_total hg,sum_const,card_range,nsmul_eq_mul] at hu
  rw [show Willow.size 435870 = 0.43587 by norm_num [Willow.size] ]
  push_cast at hu
  linarith only [ht,hT,he,hu]
theorem pack_gain (hg : Confirmed) : ∀ᶠ X : ℕ in atTop,
    0.483593*log X ≤ ∑ q ∈ pack 124 X, mu q := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Willow.Mean.large,hl.eventually (supply_total hg)] with X H he
  have ht : 0 < log X := by linarith [H.log]
  rw [pack_sum le_rfl H mu]
  refine he.trans (add_le_add le_rfl (sum_le_sum fun j hj => ?_))
  exact sum_le_sum_of_subset_of_nonneg (cover (mem_range.mp hj) ht)
    (fun q _ _ => mu_nonneg q)
end
end Linnik2.Skew.Band.Sedge.Oak

end

/- OakFees -/
section
namespace Linnik2.Finch.Walnut.Quote
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {K₀ : ℝ}
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)

def Rate (K : ℝ) : Prop := ∀ {w B : ℕ}, 0 < B → ∀ (ℓ : (ZMod w)ˣ) [NeZero w],
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ F : ZMod X → ℝ,
    (𝔼 i, (earnings ℓ (P X) (Cubes.Full.Willow.Haz.charge B X) (rootCost B X) F i - shortfall ℓ F i)) ≤ K

open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

lemma compare_fee [NeZero X] (ℓ : (ZMod w)ˣ) (W F : ZMod X → ℝ)
    (hc : |𝔼 x, color ℓ x * (Willow.Haz.charge B X x - W x) * F x| ≤ C)
    (hr : |𝔼 x, (color ℓ x * rootCost B X x - color ℓ x * W x) * F x^2| ≤ D)
    (hj : (𝔼 x, (earnings ℓ (P X) (Willow.Haz.charge B X) (rootCost B X) F x - shortfall ℓ F x)) ≤
      K₀) :
    fee ℓ (P X) W F ≤ K₀ + (1.5*C+D) := by
  refine le_trans ?_ (add_le_add hj (add_le_add
    (mul_le_mul_of_nonneg_left (abs_le.mp hc).2 (by norm_num : (0:ℝ) ≤ 1.5)) (abs_le.mp hr).2))
  rw [fee,mul_expect,←expect_add_distrib,←expect_add_distrib]
  exact (expect_congr rfl fun _ _ => by unfold earnings;ring).le

end
end Linnik2.Finch.Walnut.Quote

end

/- OakTrain -/
section
namespace Linnik2.Finch.Walnut.Quote
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {K₀ : ℝ}
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)
open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

theorem trained (hK : Linnik2.Finch.Walnut.Quote.Rate K₀) [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ 1) →
    fee l (P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ K₀ + ε := by
  let L : ℝ := Fintype.card J
  let D : ℝ := w.totient
  let δ := ε/(1.5 * D + D*L^2 + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Willow.Haz.charge_test hd (by omega) ha hδ,Oxbow.multi_square cutoff_reach hd hk ha hδ,
    eventually_ge_atTop w] with n hc hr hn
  have hb := Nat.factorial_pos n
  filter_upwards [hc,hr,(dilation (wheel_pos hb)).eventually (hK hb l)] with N h₁ h₂ hj
  intro _ ht u hu
  have hx : w ∣ wheel n.factorial*N := (modulus_all hn w (mem_Icc.mpr ⟨NeZero.pos w,le_rfl⟩)).trans
    (Nat.mul_dvd_mul_left (wheel n.factorial) ht)
  have hv := stampList_bound l a hu
  have hlin := dye_push (a:=a) (u:=u) l hw hx (fun x => Willow.Haz.charge n.factorial (wheel n.factorial*N) x - omegaW n.factorial x) (h₁ ht _ hv)
  have hhq := h₂ _ hv
  simp only [Oxbow.residual,Half.normalized hb] at hhq
  have hq := dye_power (a:=a) (u:=u) l hw hx (rootCost n.factorial (wheel n.factorial*N)) (omegaW n.factorial) hhq
  refine (compare_fee (B:=n.factorial) (C:=D*δ) (D:=D*(L^2*δ))
    l (omegaW n.factorial) (rowSum d a u) hlin hq (hj _)).trans ?_
  refine add_le_add le_rfl ?_
  change 1.5 * (D*δ)+D*(L^2*δ) ≤ ε
  have h : (1.5 * D + D*L^2 + 1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

end
end Linnik2.Finch.Walnut.Quote

end

/- OakRow -/
section
namespace Linnik2.Finch.Walnut.Quote
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {K₀ : ℝ}
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Willow.Rect
open Cubes.Full.Willow (rootCost)
open Cubes.Full.Crown (color color_nn color_le P)
open Skew.Band.Mean (span span_grows)
open Half (rowSum dilation modulus_all stampList_bound dye_power dye_push dilute dilute_list)

theorem wide (hK : Linnik2.Finch.Walnut.Quote.Rate K₀) [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (R : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    fee l (P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ K₀ + ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 R)
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  let : NeZero m := ⟨(Nat.cast_pos.mp hm').ne'⟩
  filter_upwards [trained (a:=fun z : J × Fin m => a z.1) hK l hd hw hk
    (fun z => ha z.1) he] with n hn
  filter_upwards [hn] with N hN
  intro _ ht u hu
  have hv : ∀ z x, |dilute m u z x| ≤ 1 := by
    intro z x
    rw [dilute,abs_div,abs_of_pos hm',div_le_one hm']
    exact (hu _ _).trans ((le_max_right _ _).trans hm.le)
  have h := hN ht _ hv
  rw [dilute_list] at h
  exact h

theorem at_primes (hK : Linnik2.Finch.Walnut.Quote.Rate K₀) [NeZero w] (l : (ZMod w)ˣ) (hd : 0 < d) (hw : w ∣ wheel d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
    n.factorial ∣ N → ∀ u : J → Dom n N → ℝ, (∀ i x, |u i x| ≤ R) →
    fee l (Half.P (wheel n.factorial*N)) (omegaW n.factorial) (rowSum d a u) ≤ K₀ + ε := by
  filter_upwards [wide hK l hd hw hk ha R (half_pos he)] with n hn
  have hm := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm.eventually (fee_primes (R:=Fintype.card J*R) l (by positivity) (half_pos he)),
    hm.eventually ((span_grows hd).eventually_ge_atTop 1)] with N hN hp hg
  intro _ ht u hu
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  have hw' := hp (omegaW n.factorial) _ (row_bound (d:=d) a hu)
  linarith only [hw',hN ht u hu]

end
end Linnik2.Finch.Walnut.Quote

end

/- OakPanel -/
section
namespace Linnik2.Finch.Walnut.Quote
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {K₀ : ℝ}
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Crown (color color_nn color_le)
open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}

lemma panel_bound (hK : Linnik2.Finch.Walnut.Quote.Rate K₀) [NeZero w] (o : Run s (t+1) neutral η) (ℓ : (ZMod w)ˣ)
    (hw : w ∣ wheel d) (hd : 0 < d)
    (hk : 16384 < k) (ha : ∀ i j, 0 < a i j) (hR : 0 ≤ R) (he : 0 < ε) :
    ∀ᶠ x in o.models, ∀ g : x.Func, Panel d a R g →
      fee ℓ (P x.modulus) (liveWeight x) g ≤ K₀ + ε := by
  have hp := at_primes hK ℓ hd hw hk ha hR he
  have h : ∀ᶠ z in advances, ∀ u : J → z.Space → ℝ, (∀ i y, |u i y| ≤ R) →
      fee ℓ (P (wheel z.n.factorial*z.N)) (omegaW z.n.factorial (N:=z.N)) (rowSum d a u) ≤
        K₀ + ε := by
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, _
    filter_upwards [hp] with n hn
    filter_upwards [hn] with N hN
    exact fun _ ht => hN ht
  filter_upwards [o.lift h] with x hx g hg
  obtain ⟨u,hu,rfl⟩ := hg
  have hh : liveWeight x = omegaW x.level.factorial (N:=x.period) := funext wheelRaw_eq
  rw [hh]
  exact hx u hu

end
end Linnik2.Finch.Walnut.Quote

end

/- OakFamily -/
section
namespace Linnik2.Finch.Walnut.Quote
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Sieve.Shell Model
open scoped BigOperators Topology Classical
noncomputable section
variable {K₀ : ℝ}
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Cubes.Full.Crown (color color_nn color_le)
open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}

lemma family_bound (hK : Linnik2.Finch.Walnut.Quote.Rate K₀) [NeZero w] (ℓ : (ZMod w)ˣ) (hw : w ∣ wheel q.factorial)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 16384 < k)
    (hV : Family 𝒱 k V₀) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, fee ℓ (primeField x) (liveWeight x) (V₀ x) ≤ K₀ + ε := by
  obtain ⟨r,⟨b,_,R,hR,hh⟩,hr⟩ := (hV.and (eventually_ge_atTop q)).exists
  let δ := ε/(2*(w.totient*(2+2*R)*16+1))
  have hp := Nat.factorial_pos r
  have hR' := zero_le_one.trans hR
  have hδ : 0 < δ := by unfold δ; positivity
  have hd := panel_bound (a:=@label k b) hK o ℓ (hw.trans (wheel_chain hr)) hp hk
    label_positive hR' (half_pos he)
  filter_upwards [hh _ hδ,hd.filter_mono hv,o.combined_mass.filter_mono hv,
    (Fig.shell_mean o).filter_mono hv,
    (o.space_tends.eventually ((span_grows hp).eventually_ge_atTop 1)).filter_mono hv]
    with x hx hy hm hs hn
  let : NeZero (span r.factorial x.modulus) := ⟨(show 0 < span r.factorial x.modulus from hn).ne'⟩
  obtain ⟨g,hg,hdiff⟩ := hx
  have hw' : (𝔼 y : x.Space, (Half.P x.modulus y + liveWeight x y + Fig.shell x.modulus y)) ≤ 16 := by
    rw [expect_add_distrib]
    exact (add_le_add hm hs).trans (by norm_num)
  have hl := fee_slide (W:=Half.P x.modulus) ℓ (fun i => (Half.P_range i).1) (live_nn x) hR' (full_cube hg)
    hδ.le hdiff hw'
  refine hl.trans ((add_le_add (hy g (to_panel hg)) le_rfl).trans ?_)
  have h : 2*(w.totient*(2+2*R)*16+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith only [h,hδ]

end
end Linnik2.Finch.Walnut.Quote

end

/- OakSubset -/
section
namespace Linnik2.Finch.Walnut.Quote
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {K₀ : ℝ}
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)

lemma fee_set [NeZero w] (S : Finset (ZMod w)ˣ) {Y : ZMod X → ℝ}
    (he : 0 ≤ ε) (hf : ∀ ℓ : (ZMod w)ˣ, fee ℓ Y Ω F ≤ K₀ + ε)
    (hl : pair (Fig.shell X) (Fig.loss ∘ (F+1)) ≤ ε) :
    gain (arrayPaint S*Y) (arrayPaint S*Ω) F ≤ K₀*portionSize S + 2*ε := by
  have hp : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  have ht := sum_le_sum (s:=S) (fun ℓ _ => hf ℓ)
  rw [fee_sum,sum_const,nsmul_eq_mul,←residue_take S] at ht
  have hm : portionSize S ≤ 1 := (div_le_one hp).mpr
    (Nat.cast_le.mpr (by simpa only [ZMod.card_units_eq_totient] using card_le_univ S))
  have hu : pair (arrayPaint S*Fig.shell X) (Fig.loss ∘ (F+1)) ≤ ε := by
    refine le_trans (expect_le_expect fun i _ => ?_) hl
    rw [Pi.mul_apply,mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (Fig.shell_nn ..) (le_max_right ..))
      ((arrayPaint_values S i).elim (fun h => h.trans_le zero_le_one) Eq.le)
  rw [mul_assoc] at ht
  linarith only [hu,le_of_mul_le_mul_left ht hp,mul_le_mul_of_nonneg_right hm he]

end
end Linnik2.Finch.Walnut.Quote

end

/- OakSettle -/
section
namespace Linnik2.Finch.Pine.Quote
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {K₀ : ℝ}
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Walnut (Moments gain fee fee_set family_bound audit_mean)
variable (ρ : Law)
variable {Y z χ : ZMod X → ℝ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {ν : ℝ}
variable {x : Sample}

lemma settle_fee [NeZero w] [NeZero (span q.factorial x.modulus)]
    {u : x.Func} (he : 0 < ε) (he' : ε ≤ 1) (hd : √(δ*7) ≤ ε) (hm : q ≤ x.level)
    (hA : Area q.factorial w (primeField x) (liveWeight x) (fixedWeight q x) u (totalResidue x) δ ε)
    (h₁ : Listens w (primeField x) (liveWeight x) (totalResidue x) 1 ε)
    (h₂ : Listens w (primeField x) (liveWeight x) (totalResidue x) (motion ρ q.factorial u) ε)
    (h₃ : ∀ χ, Sheet q x χ → Moments (χ*liveWeight x) (χ*fixedWeight q x) u
      (motion ρ q.factorial u) ε)
    (h₄ : ∀ ℓ : (ZMod w)ˣ, fee ℓ (primeField x) (liveWeight x) (motion ρ q.factorial u) ≤ K₀ + ε)
    (h₅ : Pine.penalty ρ q.factorial u ≤ ε) (hν : 9*ε ≤ ν) :
    Enough w (fixedWeight q x) u (tariff ρ q.factorial x.modulus) K₀ ν := by
  refine partial_trace (tariff_level ρ ..) hA.hw hA.hn hA.inv hA.wpos ?_
  intro S
  have hs := arrayPaint_sheet (x:=x) hA.hw hA.hn S
  have hl := live_portion (x:=x) (hA.hw.trans (wheel_chain hm)) S
  have hi := inv_times hs.period hA.inv
  have hp := hA.cap S
  rw [←hl] at hp
  have hb : pair (arrayPaint S*liveWeight x) 1 ≤ 1 := by
    rw [hl]
    have ht : 0 < (w.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
    exact (div_le_one ht).mpr (Nat.cast_le.mpr
      (by simpa only [ZMod.card_units_eq_totient] using card_le_univ S))
  have hn (i) := mul_nonneg (array_nn S i) (hA.opos i)
  have hv := h₃ _ hs
  have hc := center_upper ρ hv hi hn (hA.close S) hd hb hp (h₁ S)
  exact (tariff_bound ρ hv hi (fun i => mul_nonneg (array_nn S i) (hA.wpos i)) hn
    (hA.close S) hd he' (hA.energy S) hc (h₂ S) (Walnut.Quote.fee_set S he.le h₄ h₅)).trans
    (add_le_add le_rfl hν)

end
end Linnik2.Finch.Pine.Quote

end

/- OakFinal -/
section
namespace Linnik2.Finch.Pine.Quote
open Finset Real Filter Hazel GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {K₀ : ℝ}
variable {m n w X k d N B q i j : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Skew.Band.Mean (span span_grows)
open Half Landing Inlet Mesa Cairn Pecan Marina
variable {s t b r : ℕ} {o : Run s (t+1) neutral η}
variable {𝒱 : Ultrafilter Sample} {V₀ U₁ : FieldAt}
variable [NeZero X] {S : Finset (ZMod w)ˣ}
open Laurel (act Sym)
open Walnut (Moments gain fee fee_set family_bound audit_mean)
variable (ρ : Law)
variable {Y z χ : ZMod X → ℝ}
variable {ι : Type} {ℱ : Filter ι} {A₁ : ι → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {ν : ℝ}
variable {x : Sample}

theorem exact_tariff (hK : Linnik2.Finch.Walnut.Quote.Rate K₀) [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hk' : 16384 < k+1) (hν : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w (fixedWeight q x) (A₁ j x) (tariff ρ q.factorial x.modulus) K₀ ν := by
  let ε := min (ν/9) 1
  have he : 0 < ε := lt_min (by positivity) zero_lt_one
  have he' : ε ≤ 1 := min_le_right _ _
  have hn : 9*ε ≤ ν := by linarith only [show ε ≤ ν/9 from min_le_left _ _]
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun t => √(t*7))
    (by fun_prop) (by simp) he
  have hR := o₀.total_rep hv (Nat.lt_succ_of_lt hk.2.1)
  filter_upwards [coat_size h hv,(h.offset hv).near _ hδ,
    (h.tends s).eventually (Half.trained ..),Pine.vanishing ρ h hv he] with j hj hc hj' hl
  have hf := of_trained hj' hv
  filter_upwards [hj,hl,masked_moments ρ hv (Nat.succ_pos k) hf he] with q hq hl' hm
  intro w _ hw
  have hp := family_motion ρ hf hv (Nat.factorial_pos q)
  have hh := eventually_all.mpr fun ℓ : (ZMod w)ˣ => Walnut.Quote.family_bound hK ℓ hw hv hk' hp he
  filter_upwards [area hv hw he hc hq,read_portion hv hR hw (stable_one hv) he,
    read_portion hv hR hw hp.stable he,hm,hh,hl',(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span (Nat.factorial_pos q)).filter_mono hv] with x hA h₁ h₂ h₃ h₄ h₅ h₆ h₇
  let : NeZero (span q.factorial x.modulus) := ⟨h₇.ne'⟩
  exact settle_fee ρ he he' hd h₆ hA h₁ h₂ h₃ h₄ h₅ hn

end
end Linnik2.Finch.Pine.Quote

end

/- OakMargin -/
section
namespace Linnik2.Finch.Hazel.Sharp
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

theorem gain_own (hOak : Oak.Confirmed) :
    ∀ᶠ X : ℕ in atTop, 0.483593 * log X ≤
      2*Cubes.Full.Willow.Rect.capital X - Cubes.Full.Willow.Rect.price X := by
  filter_upwards [Oak.pack_gain hOak] with X h
  unfold Cubes.Full.Willow.Rect.price Cubes.Full.Willow.Rect.capital
  simp only [Willow.Mean.worth,Willow.Mean.gram,mul_one,one_pow,two_mul,add_sub_cancel_right]
  exact h

def margin (a : ℝ) := 0.22456711 - 0.54 * drop a
def residue (j : ℕ) := 2245671100 - 540 * removed j
def cell (j : ℕ) := 9999*4999*residue j^2 / (1000000 * point (j+1) * (10000000-point (j+1)))
theorem bill : ((List.range 428).map cell).sum = 2952205499 := by decide +kernel

lemma margin_range (hx : 0.286 ≤ x) : 0.1 ≤ margin x ∧ 2*margin x ≤ 1/2 := by
  have hr : drop x ≤ 0.21187 :=
    max_le (by norm_num) ((min_le_left ..).trans (by linarith only [hx]))
  have hz : 0 ≤ drop x := le_max_left ..
  unfold margin
  constructor <;> linarith only [hr,hz]

lemma residue_eq (j : ℕ) : (residue j : ℝ) = 10000000000*margin (Apricot.grid j) := by
  have h := (margin_range (grid_start j)).1
  rw [residue,nat_max_diff,Nat.cast_mul,removed_eq]
  push_cast
  unfold margin at h ⊢
  rw [max_eq_right (by linarith only [h])]
  ring

lemma cell_fee (hj : j < 428) :
    (cell j:ℝ)/100000000000 ≤ factor (Apricot.grid j) (Apricot.grid (j+1)) * (margin (Apricot.grid j))^2 := by
  have hu : point (j+1) ≤ 10000000 := by unfold point;omega
  have ha := Nat.div_mul_le_self (9999*4999*residue j^2)
    (1000000*point (j+1)*(10000000-point (j+1)))
  have hr : (cell j:ℝ) * (1000000 * (point (j+1):ℝ) * ((10000000-point (j+1):ℕ):ℝ)) ≤
      9999*4999*(residue j:ℝ)^2 := by exact_mod_cast ha
  rw [Nat.cast_sub hu,residue_eq] at hr
  have h₁ := grid_start (j+1)
  have h₂ := grid_end hj
  have hp : 0 < Apricot.grid (j+1)*(1-Apricot.grid (j+1)) := mul_pos (by linarith) (by linarith)
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ hp]
  have eq : Apricot.grid (j+1) - Apricot.grid j = 0.0004999 := by unfold Apricot.grid point;push_cast;ring
  rw [eq]
  change _ * ((point _ : ℝ)/10000000 * (1 - (point _ : ℝ)/10000000)) ≤ _
  push_cast at hr
  linarith only [hr]

def due (j : ℕ) := factor (Apricot.grid j) (Apricot.grid (j+1)) * margin (Apricot.grid j)^2

lemma sum_fee_at (n : ℕ) (hn : n ≤ 428) (h : ((List.range n).map cell).sum = 2952205499) :
    0.02952205 ≤ ∑ j ∈ range n, due j := by
  have ht (j : ℕ) (hj : j ∈ range n) : (cell j:ℝ)/100000000000 ≤ due j :=
    cell_fee ((mem_range.mp hj).trans_le hn)
  refine le_trans ?_ (sum_le_sum ht)
  rw [←sum_div,←Nat.cast_sum,nat_table,h]
  norm_num

lemma sum_fee : 0.02952205 ≤ ∑ j ∈ range 428, due j :=
  sum_fee_at 428 le_rfl bill

end
end Linnik2.Finch.Hazel.Sharp

end

/- OakEstimator -/
section
namespace Linnik2.Finch.Hazel.Sharp
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Cubes.Full Cubes.Full.Willow
theorem value (hOak : Oak.Confirmed) :
    ∀ᶠ X : ℕ in atTop, ∀ {p q : ℕ} {x : ℝ}, p.Prime → q.Prime →
      0.286 ≤ x → x * log X < log p → 0.5*log X < log q →
      (margin x + 0.1264301 + 0.21 * refund X)*log X ≤
        0.75 * Skew.Band.Hazel.carrier 124 X ((p*q:ℕ):ℤ) := by
  obtain ⟨C,hC⟩ := harmonic_exists
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Skew.Band.Willow.Mean.large,gain_own hOak,ht.eventually_ge_atTop (10000000*(C+1))]
    with X H hg hx
  intro p q x hp hq hl hr hq'
  have hT : 0 < log X := by linarith only [H.log]
  have ha : Icc 1 (limit X) ⊆ Ico 1 q := fun _ hn =>
    mem_Ico.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans_lt (qtall H hq hq')⟩
  have hu := (tag_loss (j:=124) le_rfl hT ((pack_small H).trans ha) hp hq
    ((mul_le_mul_of_nonneg_right hl hT.le).trans_lt hr)).trans
    (mul_le_mul_of_nonneg_left (bucket_high le_rfl H hC hx hp hl hr) (by norm_num))
  rw [price_eq] at hg
  change Haz.capital X - Skew.Band.Hazel.carrier 124 X ((p*q:ℕ):ℤ) ≤ _ at hu
  unfold margin
  linarith only [hu,hg,(net hT).1,(net hT).2.2,hT]

end
end Linnik2.Finch.Hazel.Sharp

end

/- OakTangent -/
section
namespace Linnik2.Finch.Hazel.Sharp
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)

lemma tangent (ha : 0.286 ≤ a) (hT : 0 ≤ T) (h₁ : 0 ≤ x)
    (h₂ : x ≤ 0.1264301*T) (hu : 0 ≤ u)
    (hv : (margin a + 0.1264301 + 0.21*u)*T ≤ 0.75*v) (z : ℝ) :
    (margin a ^ 2+0.04*u) * T ^ 2 ≤ (0.59*0 - 0.75*v - x*z)^2 + x*(T/2)*Fig.loss (z+1) := by
  have h : (margin a+0.21*u) * T ≤ 0.75*v-x := by linarith only [hv,h₂]
  have hl : 0 ≤ Fig.loss (z+1) := le_max_right ..
  have hg : -(z+1) ≤ Fig.loss (z+1) := le_max_left ..
  obtain ⟨h₃,h₄⟩ := margin_range ha
  have he := mul_le_mul_of_nonneg_left
    (show (margin a+0.21*u)*T ≤ 0.75*v+x*z+x*Fig.loss (z+1) by
      linarith only [h,mul_le_mul_of_nonneg_left hg h₁]) (mul_nonneg (show 0 ≤ margin a by linarith) hT)
  have ht := mul_le_mul_of_nonneg_right h₄ (mul_nonneg (mul_nonneg h₁ hT) hl)
  have hh := mul_le_mul_of_nonneg_right (show 0.04 ≤ 0.42*margin a by linarith only [h₃])
    (mul_nonneg hu (sq_nonneg T))
  linarith only [he,ht,hh,sq_nonneg (0.75*v+x*z-margin a*T)]

end
end Linnik2.Finch.Hazel.Sharp

end

/- OakBatch -/
section
namespace Linnik2.Finch.Hazel.Sharp
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)
variable {F : ZMod X → ℝ}

def credit (j : ℕ) (u : ℝ) := factor (Apricot.grid j) (Apricot.grid (j+1)) * (margin (Apricot.grid j)^2+0.04*u)

lemma credit_le (hj : j < 428) (hu : 0 ≤ u) :
    due j+0.00007*u ≤ credit j u := by
  have h₁ := grid_start (j+1)
  have h₂ := grid_end hj
  have hp : 0 < Apricot.grid (j+1)*(1-Apricot.grid (j+1)) := mul_pos (by linarith) (by linarith)
  have h₀ : 0.00007 ≤ factor (Apricot.grid j) (Apricot.grid (j+1)) * 0.04 := by
    rw [factor,div_mul_eq_mul_div,le_div_iff₀ hp]
    have eq : Apricot.grid (j+1) - Apricot.grid j = 0.0004999 := by unfold Apricot.grid point;push_cast;ring
    rw [eq]
    linarith only [sq_nonneg (Apricot.grid (j+1)-0.5)]
  rw [due,credit,mul_add,←mul_assoc _ 0.04]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₀ hu)

lemma credit_total (hu : 0 ≤ u) :
    0.02952205+0.0231*u ≤ ∑ j ∈ range 428, credit j u := by
  have he := sum_le_sum (s:=range 428) fun j hj => credit_le (mem_range.mp hj) hu
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at he
  linarith only [he,sum_fee,hu]

theorem defect_batch (hOak : Oak.Confirmed) (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] (hj : j < 428) :
    ∀ᶠ X : ℕ in atTop, ∀ F : ZMod X → ℝ,
    credit j (refund X) * (X*log X) ≤ ∑ i ∈ batch X ℓ (Apricot.grid j) (Apricot.grid (j+1)), defect B ℓ F i := by
  have ha := grid_start j
  have hl := grid_incr (Nat.lt_succ_self j)
  have hb := grid_end (j:=j+1) hj
  filter_upwards [batch_count (by linarith only [ha]) hl hb ℓ,base_lower hB,base_upper hB,
    short_fit hB,large_factor w,value hOak,refund_nn] with X hc h₁ h₂ h₃ h₄ h₅ h₆ F
  have ht := log_natCast_nonneg X
  have he := (show 0 ≤ 0.1264299*log X by positivity).trans h₁
  refine hc _ (add_nonneg (sq_nonneg (margin (Apricot.grid j))) (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.04) h₆)) _ ?_
  intro p hp q hq
  obtain ⟨hp,hp',_⟩ := in_begin hb hp
  obtain ⟨hq',hr,_⟩ := in_follow hp hq
  have hh := (mul_le_mul_of_nonneg_right ha ht).trans_lt hp'
  have hg := prodAt_rough hp hh hq
  have hv : (margin (Apricot.grid j) + 0.1264301 + 0.21*refund X)*log X ≤ 0.75 * V X (prodAt X p q) := by
    rw [V,prodAt_val hp hq]
    exact h₅ hp hq' ha hp' hr
  rw [defect,color_product hp (h₄ hp hh) hq,debt,prime_vanish hp hq,h₃ _ hg,
    Fig.shell,ite_eq_left hg,mul_comm (margin _ ^ 2 + _),mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangent ha ht he h₂ h₆ hv _) (Nat.cast_nonneg _)

end
end Linnik2.Finch.Hazel.Sharp

end

/- OakMiddle -/
section
namespace Linnik2.Finch.Hazel.Sharp.Plum
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}
open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (tag)
open Apricot

def margin (a : ℝ) := 0.2245669 - 0.75 * drop a

lemma tag_loss (ha : A ⊆ Ico 1 q) (hp : p.Prime) (hq : q.Prime) :
    worth A (tag X) - pulse A (tag X) ((p*q:ℕ):ℤ) ≤ (p:ℝ) * bucket A p := by
  simp only [worth,pulse,bucket,←sum_sub_distrib,sum_filter,mul_sum]
  refine sum_le_sum fun n hn => ?_
  have he := mem_Ico.mp (ha hn)
  have hw := wave_error hp hq he.1 he.2
  rw [mul_comm (mu n),←mul_sub]
  obtain ⟨h₁,h₂⟩ := Skew.Band.Hazel.bounds X n
  refine (mul_le_mul_of_nonneg_left hw h₁).trans ?_
  split
  · exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (mu_nonneg _)) h₂
  rw [mul_zero,mul_zero]

lemma bucket_middle (hj : j ≤ 124) (H : Large X) (hC : Harmonic C)
    (ht : 10000000*(C+1) ≤ log X) (hp : p.Prime)
    (hl : 0.214 ≤ a) (hr : a*log X < log p) :
    (p:ℝ) * bucket (Sedge.pack j X) p ≤ (drop a+0.000001)*log X := by
  have hT : 0 < log X := by linarith only [H.log]
  have hl' : 0 ≤ a := by linarith
  have he := bulk_middle hC.pos (T:=log X) ht
    ((mul_le_mul_of_nonneg_right hl hT.le).trans hr.le) hl' hp
  refine (bucket_le hC hp (pack_subset hj H) (mul_nonneg (drop_bounds hl').1 hT.le) ?_).trans he
  exact fun n hn hd => pack_multiple hj hT hp ((le_div_iff₀ hT).mpr hr.le) hn hd
open Cubes.Full Cubes.Full.Willow
theorem value (hOak : Oak.Confirmed) :
    ∀ᶠ X : ℕ in atTop, ∀ {p q : ℕ} {x : ℝ}, p.Prime → q.Prime →
      0.214 ≤ x → x * log X < log p → 0.5*log X < log q →
      (margin x + 0.1264301)*log X ≤
        0.75 * Skew.Band.Hazel.carrier 124 X ((p*q:ℕ):ℤ) := by
  obtain ⟨C,hC⟩ := harmonic_exists
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Skew.Band.Willow.Mean.large,gain_own hOak,refund_nn,ht.eventually_ge_atTop (10000000*(C+1))]
    with X H hg hR hx
  intro p q x hp hq hl hr hq'
  have hT : 0 < log X := by linarith only [H.log]
  have ha : Icc 1 (limit X) ⊆ Ico 1 q := fun _ hn =>
    mem_Ico.mpr ⟨(mem_Icc.mp hn).1,(mem_Icc.mp hn).2.trans_lt (qtall H hq hq')⟩
  have hu := (tag_loss (X:=X) ((pack_small H).trans ha) hp hq).trans
    (bucket_middle le_rfl H hC hx hp hl hr)
  rw [price_eq] at hg
  change Haz.capital X - Skew.Band.Hazel.carrier 124 X ((p*q:ℕ):ℤ) ≤ _ at hu
  unfold margin
  linarith only [hu,hg,(net hT).1,(net hT).2.2,hT,mul_nonneg (show 0 ≤ refund X from hR) hT.le]

end
end Linnik2.Finch.Hazel.Sharp.Plum

end

/- OakPrices -/
section
namespace Linnik2.Finch.Hazel.Sharp.Plum
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}
open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (tag)
open Apricot
def point (j : ℕ) : ℕ := 2140144 + 4999*j
def grid (j : ℕ) := (point j:ℝ)/10000000
def removed (j : ℕ) := min (4978700 - point j) (8732800 - 2 * point j)
lemma grid_incr : StrictMono grid := by
  intro m n h
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact Nat.cast_lt.mpr (by unfold point;omega)

lemma grid_start (j : ℕ) : 0.214 ≤ grid j :=
  le_trans (by norm_num [grid,point] : (0.214:ℝ) ≤ grid 0) (grid_incr.monotone (Nat.zero_le _))

lemma grid_end (hj : j ≤ 144) : grid j ≤ 0.49999 :=
  le_trans (grid_incr.monotone hj) (by norm_num [grid,point])

lemma removed_eq (j : ℕ) : (removed j:ℝ) = 10000000 * drop (grid j) := by
  unfold removed drop grid
  rw [Nat.cast_min,nat_max_diff,nat_max_diff,mul_max_of_nonneg _ _ (by norm_num),
    mul_min_of_nonneg _ _ (by norm_num),mul_zero,max_min_distrib_left]
  push_cast
  congr 2 <;> ring
def residue (j : ℕ) := 2245669000 - 750 * removed j
def cell (j : ℕ) := 9999*4999*residue j^2 / (1000000 * point (j+1) * (10000000-point (j+1)))
theorem bill : ((List.range 144).map cell).sum = 63946358 := by decide +kernel

lemma margin_range (hx : 0.214 ≤ x) : 0.01 ≤ margin x ∧ 2*margin x ≤ 1/2 := by
  have hr : drop x ≤ 0.28387 :=
    max_le (by norm_num) ((min_le_left ..).trans (by linarith only [hx]))
  have hz : 0 ≤ drop x := le_max_left ..
  unfold margin
  constructor <;> linarith only [hr,hz]

lemma residue_eq (j : ℕ) : (residue j : ℝ) = 10000000000*margin (grid j) := by
  have h := (margin_range (grid_start j)).1
  rw [residue,nat_max_diff,Nat.cast_mul,removed_eq]
  push_cast
  unfold margin at h ⊢
  rw [max_eq_right (by linarith only [h])]
  ring

lemma cell_fee (hj : j < 144) :
    (cell j:ℝ)/100000000000 ≤ factor (grid j) (grid (j+1)) * (margin (grid j))^2 := by
  have hu : point (j+1) ≤ 10000000 := by unfold point;omega
  have ha := Nat.div_mul_le_self (9999*4999*residue j^2)
    (1000000*point (j+1)*(10000000-point (j+1)))
  have hr : (cell j:ℝ) * (1000000 * (point (j+1):ℝ) * ((10000000-point (j+1):ℕ):ℝ)) ≤
      9999*4999*(residue j:ℝ)^2 := by exact_mod_cast ha
  rw [Nat.cast_sub hu,residue_eq] at hr
  have h₁ := grid_start (j+1)
  have h₂ := grid_end hj
  have hp : 0 < grid (j+1)*(1-grid (j+1)) := mul_pos (by linarith) (by linarith)
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ hp]
  have eq : grid (j+1) - grid j = 0.0004999 := by unfold grid point;push_cast;ring
  rw [eq]
  change _ * ((point _ : ℝ)/10000000 * (1 - (point _ : ℝ)/10000000)) ≤ _
  push_cast at hr
  linarith only [hr]

def due (j : ℕ) := factor (grid j) (grid (j+1)) * margin (grid j)^2

lemma sum_fee_at (n : ℕ) (hn : n ≤ 144) (h : ((List.range n).map cell).sum = 63946358) :
    0.00063946 ≤ ∑ j ∈ range n, due j := by
  have ht (j : ℕ) (hj : j ∈ range n) : (cell j:ℝ)/100000000000 ≤ due j :=
    cell_fee ((mem_range.mp hj).trans_le hn)
  refine le_trans ?_ (sum_le_sum ht)
  rw [←sum_div,←Nat.cast_sum,nat_table,h]
  norm_num

lemma sum_fee : 0.00063946 ≤ ∑ j ∈ range 144, due j :=
  sum_fee_at 144 le_rfl bill

lemma edge : grid 144 = Apricot.grid 0 := by norm_num [grid,point,Apricot.grid,Apricot.point]

end
end Linnik2.Finch.Hazel.Sharp.Plum

end

/- OakMedium -/
section
namespace Linnik2.Finch.Hazel.Sharp.Plum
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}
open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (tag)
open Apricot
open Cubes.Full
open Cubes.Full.Willow.Rect (base_lower)
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
variable {F : ZMod X → ℝ}

lemma large_factor (w : ℕ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ {p : ℕ}, p.Prime → 0.214*log X < log p → p.Coprime w := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (6*log w)] with X h
  intro p hp hl
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hm := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hp.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos w) hd))
  change 6*log w ≤ log X at h
  linarith only [hl,hm,h,log_natCast_nonneg w]

lemma tangent (ha : 0.214 ≤ a) (hT : 0 ≤ T) (h₁ : 0 ≤ x)
    (h₂ : x ≤ 0.1264301*T) (hv : (margin a + 0.1264301)*T ≤ 0.75*v) (z : ℝ) :
    margin a ^ 2 * T ^ 2 ≤ (0.59*0 - 0.75*v - x*z)^2 + x*(T/2)*Fig.loss (z+1) := by
  have h : margin a * T ≤ 0.75*v-x := by linarith only [hv,h₂]
  have hl : 0 ≤ Fig.loss (z+1) := le_max_right ..
  have hg : -(z+1) ≤ Fig.loss (z+1) := le_max_left ..
  obtain ⟨h₃,h₄⟩ := margin_range ha
  have he := mul_le_mul_of_nonneg_left
    (show margin a*T ≤ 0.75*v+x*z+x*Fig.loss (z+1) by
      linarith only [h,mul_le_mul_of_nonneg_left hg h₁]) (mul_nonneg (show 0 ≤ margin a by linarith only [h₃]) hT)
  have ht := mul_le_mul_of_nonneg_right h₄ (mul_nonneg (mul_nonneg h₁ hT) hl)
  linarith only [he,ht,sq_nonneg (0.75*v+x*z-margin a*T)]

theorem defect_batch (hOak : Oak.Confirmed) (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] (hj : j < 144) :
    ∀ᶠ X : ℕ in atTop, ∀ F : ZMod X → ℝ,
    due j * (X*log X) ≤ ∑ i ∈ batch X ℓ (grid j) (grid (j+1)), Hazel.defect B ℓ F i := by
  have ha := grid_start j
  have hl := grid_incr (Nat.lt_succ_self j)
  have hb := grid_end (j:=j+1) hj
  filter_upwards [batch_count (by linarith only [ha]) hl hb ℓ,base_lower hB,base_upper hB,
    short_fit hB,large_factor w,value hOak] with X hc h₁ h₂ h₃ h₄ h₅ F
  have ht := log_natCast_nonneg X
  have he := (show 0 ≤ 0.1264299*log X by positivity).trans h₁
  refine hc _ (sq_nonneg (margin (grid j))) _ ?_
  intro p hp q hq
  obtain ⟨hp,hp',_⟩ := in_begin hb hp
  obtain ⟨hq',hr,_⟩ := in_follow hp hq
  have hh := (mul_le_mul_of_nonneg_right ha ht).trans_lt hp'
  have hg : Fig.Rough X (prodAt X p q).val := ⟨p,q,hp,hq',hh,hr,prodAt_val hp hq⟩
  have hv : (margin (grid j)+0.1264301)*log X ≤ 0.75*V X (prodAt X p q) := by
    rw [V,prodAt_val hp hq]
    exact h₅ hp hq' ha hp' hr
  rw [Hazel.defect,color_product hp (h₄ hp hh) hq,Hazel.debt,prime_vanish hp hq,h₃ _ hg,
    Fig.shell,ite_eq_left hg,mul_comm (margin _ ^ 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangent ha ht he h₂ hv _) (Nat.cast_nonneg _)

lemma separated (ℓ : (ZMod w)ˣ) (i j : ℕ) (hi : i < 144) (hj : j < 144) (hne : i ≠ j) (X : ℕ) :
    Disjoint (batch X ℓ (grid i) (grid (i+1))) (batch X ℓ (grid j) (grid (j+1))) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact batch_disjoint (grid_incr.monotone h) (grid_end hi) (grid_end hj) ℓ (log_natCast_nonneg _)
  exact (batch_disjoint (grid_incr.monotone h) (grid_end hj) (grid_end hi) ℓ (log_natCast_nonneg _)).symm

end
end Linnik2.Finch.Hazel.Sharp.Plum

end

/- OakTotal -/
section
namespace Linnik2.Finch.Hazel.Sharp
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)
variable {F : ZMod X → ℝ}

lemma lower_total [NeZero X] (ℓ : (ZMod w)ˣ) (F : ZMod X → ℝ)
    (hh : 0 ≤ base B X)
    (hg : 0 ≤ refund X)
    (hl : ∀ j ∈ range 144, Plum.due j * (X*log X) ≤
      ∑ i ∈ batch X ℓ (Plum.grid j) (Plum.grid (j+1)), defect B ℓ F i)
    (ht : ∀ j ∈ range 428, credit j (refund X) * (X*log X) ≤
      ∑ i ∈ batch X ℓ (Apricot.grid j) (Apricot.grid (j+1)), defect B ℓ F i) :
    (0.03016151+0.0231*refund X) * log X ≤ 𝔼 i, defect B ℓ F i := by
  let U j := batch X ℓ (Apricot.grid j) (Apricot.grid (j+1))
  have he : Set.PairwiseDisjoint (↑(range 428)) U :=
    fun i hi j hj hn => separated ℓ i j (mem_range.mp hi) (mem_range.mp hj) hn X
  let R j := batch X ℓ (Plum.grid j) (Plum.grid (j+1))
  have dr : Set.PairwiseDisjoint (↑(range 144)) R :=
    fun i hi j hj hn => Plum.separated ℓ i j (mem_range.mp hi) (mem_range.mp hj) hn X
  have dis : Disjoint ((range 144).biUnion R) ((range 428).biUnion U) := by
    refine disjoint_left.mpr fun i h₁ h₂ => ?_
    obtain ⟨j,hj,h₃⟩ := mem_biUnion.mp h₁
    obtain ⟨k,hk,h₄⟩ := mem_biUnion.mp h₂
    have hg := (Plum.grid_incr.monotone (show j+1 ≤ 144 from mem_range.mp hj)).trans
      (Plum.edge.trans_le (grid_incr.monotone (Nat.zero_le k)))
    exact disjoint_left.mp
      (batch_disjoint hg (Plum.grid_end (mem_range.mp hj)) (grid_end (mem_range.mp hk)) ℓ
        (log_natCast_nonneg _)) h₃ h₄
  have hnn : 0 ≤ (X:ℝ)*log X := mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [expect_eq_sum_div_card,card_univ,ZMod.card,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos X)),
    mul_assoc,mul_comm (log X)]
  have hr : 0.03016151+0.0231*refund X ≤
      (∑ j ∈ range 144, Plum.due j) + ∑ j ∈ range 428, credit j (refund X) := by
    linarith only [Plum.sum_fee,credit_total hg]
  refine (mul_le_mul_of_nonneg_right hr hnn).trans ?_
  rw [add_mul,sum_mul,sum_mul]
  refine (add_le_add (sum_le_sum hl) (sum_le_sum ht)).trans ?_
  rw [←sum_biUnion he,←sum_biUnion dr,←sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => defect_nn hh ℓ F i

theorem saving (hOak : Oak.Confirmed) (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ F : ZMod X → ℝ,
    (0.03016151+0.0231*refund X) * log X ≤ 𝔼 i, defect B ℓ F i := by
  filter_upwards [base_lower hB,refund_nn,
    (eventually_all_finset (range 144)).mpr fun j hj => Plum.defect_batch hOak hB ℓ (mem_range.mp hj),
    (eventually_all_finset (range 428)).mpr fun j hj =>
    defect_batch hOak hB ℓ (mem_range.mp hj)] with X hh hg hp h
  intro _ F
  have ht := log_natCast_nonneg X
  exact lower_total ℓ F (by linarith only [hh,ht]) hg (fun j hj => hp j hj F) fun j hj => h j hj F

end
end Linnik2.Finch.Hazel.Sharp

end

/- OakCost -/
section
namespace Linnik2.Finch.Hazel.Sharp
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Skew.Band.Hazel (big tag tag_eq)
open Apricot

open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)
variable {F : ZMod X → ℝ}

open Cubes.Full.Willow (old_mul L_on_old_prime rootCost)
open Cubes.Full.Crown (P P_square colored_PNT)

theorem debt_bound (hOak : Oak.Confirmed) (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], (𝔼 i, color ℓ i * debt X i ^ 2) ≤ (0.19085481 + 0.0231*refund X)*log X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Skew.Band.Willow.Mean.large,gain_own hOak,colored_V ℓ,cap_bounds,
    colored_PNT ℓ (by norm_num : (0:ℝ)<0.00000001),ht.eventually_ge_atTop 10000000]
    with X H hg hV hC hp hx
  change 10000000 ≤ log X at hx
  intro _
  have hm : |0.3481*log X-0.885*capital X| ≤ 10*log X := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hC.1,hx]
  have he := mul_le_mul hm hp (abs_nonneg _) (by linarith only [hx])
  rw [←abs_mul] at he
  rw [price_eq] at hg
  obtain ⟨hc,hc',hr⟩ := net (show 0 < log X by linarith only [hx])
  refine (debt_mean H ℓ).trans ?_
  linarith only [(abs_le.mp he).2,hg,hx,hV,hc,hc',hr]

end
end Linnik2.Finch.Hazel.Sharp

end

/- OakBound -/
section
namespace Linnik2.Finch.Hazel.Sharp
open Finset Real Filter Skew.Band Skew.Band.Willow Skew.Band.Sedge
open scoped BigOperators Topology Classical
noncomputable section
variable {p q r X j k m n B w d N y : ℕ} {a b v u x t z C T ε δ : ℝ} {A : Finset ℕ}

open Skew.UnitHeight GBLin.ShiftDisp Skew.Band.Willow.Mean
open Cubes.Full Cubes.Full.Willow.Haz
open Cubes.AP Wheel
open Cubes.Full.Willow (base L)
open Cubes.Full.Half (box den_eq power_fit)
variable {ℓ : (ZMod w)ˣ}
open Cubes.Full.Crown (color color_nn color_le)
open Cubes.Full.Willow.Haz (V)
open Cubes.Full.Willow.Rect (base_lower)
variable {F : ZMod X → ℝ}
open Cubes.Full.Willow (old_mul L_on_old_prime rootCost)
open Cubes.Full.Crown (P P_square colored_PNT)

theorem projected_gain (hOak : Oak.Confirmed) (hB : 0 < B) (ℓ : (ZMod w)ˣ) [NeZero w] :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], ∀ F : ZMod X → ℝ,
    (𝔼 i, (earnings ℓ (P X) (Cubes.Full.Willow.Haz.charge B X) (rootCost B X) F i - shortfall ℓ F i)) ≤ 1.27101 := by
  filter_upwards [Skew.Band.Willow.Mean.large,saving hOak hB ℓ,debt_bound hOak ℓ,base_lower hB,L_on_old_prime hB]
    with X H hs hd hh hp
  intro _ F
  have hb : 0 < base B X := by linarith only [hh,H.log]
  apply le_of_mul_le_mul_left _ hb
  rw [mul_expect,expect_congr rfl (fun i _ => close_square hb ℓ F i (hp i)),expect_sub_distrib]
  linarith only [hs F,hd,hh,H.log]

end
end Linnik2.Finch.Hazel.Sharp

end

/- BlueRate -/
section
namespace Linnik2.Blue
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
variable {m n w X k d N B q i j l h a₀ b₀ : ℕ} {ε η δ C D R A : ℝ}
variable {ℓ : (ZMod w)ˣ} {F G f g W Ω : ZMod X → ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {a : J → Fin k → ℕ}

open Finch.Pine (Law wave wave_unit)
variable (ρ : Law) {P : ℝ}
lemma general_rate (hP : Finch.Walnut.Quote.Rate P) : Pays (trimmed ρ) P := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  have eq (d X : ℕ) [NeZero X] :
      weightAt (trimmed ρ) d X = Finch.Pine.tariff ρ d X := by
    ext y
    simp only [weightAt,trimmed,selected_wave,Finch.Pine.tariff]
  simp only [eq]
  exact Finch.Pine.Quote.exact_tariff ρ hP h hv hk hk' hν

lemma sharp_rate (h : Skew.Band.Sedge.Oak.Confirmed) :
    Pays (trimmed ρ) 1.27101 := by
  apply general_rate
  intro w B hB ℓ hw
  exact Finch.Hazel.Sharp.projected_gain h hB ℓ
end
end Linnik2.Blue

end

/- MallowVeil -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

def veil (m g : ℝ) := if g ≤ m then 1 else Real.sqrt (m/g)

lemma veil_bounds (hm : 0 ≤ m) (g : ℝ) :
    0 ≤ veil m g ∧ veil m g ≤ 1 := by
  unfold veil
  split
  · norm_num
  next hg =>
    have hp := hm.trans_lt (lt_of_not_ge hg)
    exact ⟨sqrt_nonneg _,Real.sqrt_le_one.mpr ((div_le_one hp).mpr (le_of_not_ge hg))⟩

theorem shield (hm : 0 ≤ m) (hg : 0 ≤ v) :
    v * veil m v ^ 2 = min v m := by
  rw [veil]
  split
  · next h => rw [min_eq_left h,one_pow,mul_one]
  next h =>
    have hv := hm.trans_lt (lt_of_not_ge h)
    rw [Real.sq_sqrt (div_nonneg hm hg),mul_div_cancel₀ _ hv.ne',min_eq_right (le_of_not_ge h)]

lemma veil_loss (hm : 0 ≤ m) (hg : 0 ≤ v) (hu : u ≤ m) :
    v * (1 - veil m v) ≤ |v-u| := by
  obtain ⟨h,h'⟩ := veil_bounds hm v
  have he := mul_le_mul_of_nonneg_left (pow_le_of_le_one h h' (by decide : (2:ℕ) ≠ 0)) hg
  rw [shield hm hg] at he
  rcases le_total v m with hv|hv
  · rw [veil,ite_eq_left hv,sub_self,mul_zero]
    exact abs_nonneg _
  rw [min_eq_right hv] at he
  linarith only [he,hu,le_abs_self (v-u)]

end
end Linnik2.Briar

end

/- MallowSpread -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

def atten (G : X → ℝ) (m : ℝ) (F : X → ℝ) (x : X) := veil m (G x) * F x

theorem Density.spread (hd : Density loc G) (hm : 0 ≤ m) (F : X → ℝ) :
    (𝔼 b, 𝔼 i, atten G m F (loc b i)^2) =
      𝔼 x, min (G x) m * F x^2 := by
  rw [hd (fun x => atten G m F x ^ 2)]
  exact expect_congr rfl fun x _ => by rw [atten,mul_pow,←mul_assoc,shield hm (hd.nn x)]

theorem Density.loss (hd : Density loc G) (hm : 0 ≤ m) (hh : ∀ x, H x ≤ m)
    (F : X → ℝ) :
    (𝔼 b, 𝔼 i, |F (loc b i) - atten G m F (loc b i)|) ≤
      𝔼 x, |G x - H x| * |F x| := by
  rw [hd (fun x => |F x - atten G m F x|)]
  refine expect_le_expect fun x _ => ?_
  simp only [atten,←one_sub_mul,abs_mul,abs_of_nonneg
    (sub_nonneg.mpr (veil_bounds hm (G x)).2),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (veil_loss hm (hd.nn x) (hh x)) (abs_nonneg _)

theorem Density.truncate (hd : Density loc G) (hh : ∀ x, H x ≤ m) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : (𝔼 x, F x^2) ≤ s^2) (hb : (𝔼 x, (G x-H x)^2) ≤ t^2) :
    (𝔼 b, 𝔼 i, atten G m F (loc b i)^2) ≤ m*s^2 ∧
    (𝔼 b, 𝔼 i, |F (loc b i) - atten G m F (loc b i)|) ≤ s*t := by
  constructor
  · rw [hd.spread hm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hm)
    rw [mul_expect]
    exact expect_le_expect fun _ _ =>
      mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)
  refine (hd.loss hm hh _).trans ?_
  have hv := expect_mul_sq_le_sq_mul_sq univ (fun x => |G x-H x|) (fun x => |F x|)
  simp only [sq_abs] at hv
  refine le_of_sq_le_sq (hv.trans ?_) (mul_nonneg hs ht)
  rw [mul_pow,mul_comm (s^2)]
  exact mul_le_mul hb ha (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

end
end Linnik2.Briar

end

/- MallowDivide -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

def Division (K : B → I → ℝ) (R T : ℝ) : Prop :=
  ∃ L : B → I → ℝ, (𝔼 b, 𝔼 i, L b i ^ 2) ≤ R ∧
    (𝔼 b, 𝔼 i, |K b i - L b i|) ≤ T

theorem Density.divide (hd : Density loc G) (hh : ∀ x, H x ≤ m) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : (𝔼 x, F x^2) ≤ s^2) (hb : (𝔼 x, (G x-H x)^2) ≤ t^2) :
    Division (fun b i => F (loc b i)) (m*s^2) (s*t) :=
  ⟨_,hd.truncate hh hm hs ht ha hb⟩

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q] [NeZero n] {S T : Finset ℕ}

variable {L : B → I → ZMod Q} {a : ZMod Q}

theorem divide (w : Wide Q n) (ha : a+a+a = 0)
    (h : Density L (drift n j k (tint a (baseWeight Q))))
    (hm : 0 ≤ m) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hS : S ⊆ Q.divisors) (hT : T ⊆ Q.divisors)
    (hf : (∑ q ∈ Q.divisors \ S, tailMoment q (d+e)) ≤ s^2)
    (hg : (∑ q ∈ Q.divisors \ T, tailMoment q (j+k)) ≤ t^2)
    (h₀ : ∀ x, tint a (band Q j k T) x ≤ m) :
    Division (fun b i => output a n d e (L b i) - tint (-a) (band Q d e S) (L b i))
      (m*(2*s)^2) (2*s*(2*t)) := by
  have hn : -a + -a + -a = 0 := by rw [←neg_add,←neg_add,ha,neg_zero]
  simp only [remove w hS]
  apply h.divide h₀ hm (by positivity) (by positivity)
  · linarith only [tint_energy w.sq hn (show Q.divisors \ S ⊆ Q.divisors from sdiff_subset) d e,hf]
  · linarith only [omitted w ha hT j k,hg]

end
end Linnik2.Briar

end

/- MallowBlend -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

variable {K J : B → I → ℝ} {R T : ℝ}

def blendK (c : ℝ) (K J : B → I → ℝ) (b : B) (i : I) :=
  (1-c)*K b i + c*J b i

theorem Division.blend (a : Division K R T) (b : Division J R T)
    (hc : c ∈ Set.Icc (0:ℝ) 1) : Division (blendK c K J) R T := by
  obtain ⟨F,hF,hf⟩ := a
  obtain ⟨G,hG,hg⟩ := b
  obtain ⟨h₁,h₂⟩ := hc
  have h := sub_nonneg.mpr h₂
  refine ⟨blendK c F G,?_,?_⟩
  · have hp : ∀ x y : ℝ, ((1-c)*x+c*y)^2 ≤ (1-c)*x^2 + c*y^2 := by
      intro x y
      linear_combination mul_nonneg (mul_nonneg h₁ h) (sq_nonneg (x-y))
    refine le_trans (expect_le_expect fun _ _ => expect_le_expect fun _ _ => hp _ _) ?_
    simp only [expect_add_distrib,←mul_expect]
    linarith only [mul_le_mul_of_nonneg_left hF h,mul_le_mul_of_nonneg_left hG h₁]
  have hl : ∀ x y u v : ℝ, |(1-c)*x+c*y-((1-c)*u+c*v)| ≤
      (1-c)*|x-u| + c*|y-v| := by
    intro x y u v
    rw [show (1-c)*x+c*y-((1-c)*u+c*v) = (1-c)*(x-u)+c*(y-v) by ring]
    simpa only [abs_mul,abs_of_nonneg h,abs_of_nonneg h₁] using
      abs_add_le ((1-c)*(x-u)) (c*(y-v))
  refine le_trans (expect_le_expect fun _ _ => expect_le_expect fun _ _ => hl _ _ _ _) ?_
  simp only [expect_add_distrib,←mul_expect]
  linarith only [mul_le_mul_of_nonneg_left hf h,mul_le_mul_of_nonneg_left hg h₁]

end
end Linnik2.Briar

end

/- MallowPose -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

def Pose (K : B → I → ℝ) (R T : ℝ) : Prop :=
  ∃ y z : B → ℝ, (∀ b, 0 ≤ y b) ∧ (∀ b, 0 ≤ z b) ∧
    (𝔼 b, y b^2) ≤ R ∧ (𝔼 b, z b) ≤ T ∧
    ∀ b (f : I → ℝ) (r : ℝ), (∀ i, |f i| ≤ r) →
      |𝔼 i, f i * K b i| ≤ y b * √(𝔼 i, f i^2) + z b*r

variable {K : B → I → ℝ} {R T : ℝ}

theorem Division.pose (hd : Division K R T) : Pose K R T := by
  obtain ⟨L,hL,he⟩ := hd
  refine ⟨fun b => √(𝔼 i, L b i^2),fun b => 𝔼 i, |K b i-L b i|,
    fun _ => sqrt_nonneg _, fun _ => expect_nonneg fun _ _ => abs_nonneg _,
    ?_,he,fun b f r hr => ?_⟩
  · exact le_trans (expect_le_expect fun b _ => (Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)).le) hL
  have hv : |𝔼 i, f i*L b i| ≤ √(𝔼 i, L b i^2)*√(𝔼 i, f i^2) := by
    rw [mul_comm,←sqrt_mul (expect_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (by
      rw [sq_abs]
      exact expect_mul_sq_le_sq_mul_sq univ f (L b))
  have h : (𝔼 i, f i*K b i) = (𝔼 i, f i*L b i) + 𝔼 i, f i*(K b i-L b i) := by
    simp only [mul_sub,expect_sub_distrib,add_sub_cancel]
  rw [h]
  refine (abs_add_le ..).trans (add_le_add hv ?_)
  rw [expect_mul]
  refine (abs_expect_le _ _).trans (expect_le_expect fun i _ => ?_)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hr _) (abs_nonneg _)

end
end Linnik2.Briar

end

/- MallowTerms -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n j k d e : ℕ} [NeZero Q] [NeZero n] {S T : Finset ℕ}

def subspace (n v : ℕ) (S : Finset ℕ) (h : Nat.Coprime 3 Q)
    (d e : ℕ) (L : (ZMod Q)ˣ → I → ZMod (3*Q)) : Prop :=
  Division (fun b i => output (cut h 1) n d e (L b i) -
    tint (-cut h 1) (band (3*Q) d e S) (L b i))
    (bank v * (2*limit (d+e))^2) (2*limit (d+e)*(2*limit v))

structure Cases (n : ℕ) (h : Nat.Coprime 3 Q) (S : Finset ℕ) : Prop where
  p : subspace n 1 S h 1 2 (shift n h)
  m : subspace n 1 S h 2 1 (negshift n h)
  pp : subspace n 2 S h 0 2 (addtwo n h)
  pm : subspace n 2 S h 1 1 (mix n h)
  mm : subspace n 2 S h 2 0 (subtwo n h)
  ppm : subspace n 3 S h 0 1 (addsub n h)
  pmm : subspace n 3 S h 1 0 (subadd n h)

theorem parts (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hn : Even n)
    (hS : S ⊆ (3*Q).divisors) (hf : ∀ q ∈ (3*Q).divisors \ S, 16384 ≤ q) :
    Cases n h S := by
  have ht := Nat.divisors_subset_of_dvd (NeZero.ne (3*Q))
    (Nat.mul_dvd_mul_left 3 (stalk_in Q))
  have hh {A : Type} [Fintype A] {L : (ZMod Q)ˣ → A → ZMod (3*Q)}
      (j k : ℕ) {d e : ℕ}
      (hl : Density L (drift n j k (origin h))) (hd : 0 < d+e) (hj : 0 < j+k) :
      subspace n (j+k) S h d e L :=
    divide w (third h 1) hl (bank_pos _).le (pos _).le (pos _).le hS ht
      (high (w.prime_to_two sdiff_subset) hf hd)
      (high (w.prime_to_two sdiff_subset) beyond hj)
      (canopy h (stalk_in Q) w hn (stalk_under h) hj)
  exact ⟨hh 0 1 (one n h) (by decide) (by decide),hh 1 0 (negone n h) (by decide) (by decide),
    hh 0 2 (twice n h) (by decide) (by decide),hh 1 1 (couple n h) (by decide) (by decide),
    hh 2 0 (ntwice n h) (by decide) (by decide),hh 1 2 (ptriple n h) (by decide) (by decide),
    hh 2 1 (ntriple n h) (by decide) (by decide)⟩

end
end Linnik2.Briar

end

/- MallowGrid -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix

abbrev Site (Q : ℕ) := ZMod (3*Q)
abbrev Grid (Q : ℕ) := ℕ → ℕ → Site Q → ℝ
abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Triple (n : ℕ) := Pair n × Fin n

variable {Q n : ℕ} [NeZero Q]

def fullGrid (n : ℕ) (h : Nat.Coprime 3 Q) : Grid Q := output (cut h 1) n
def lowGrid (S : Finset ℕ) (h : Nat.Coprime 3 Q) : Grid Q :=
  fun d e => tint (-cut h 1) (band (3*Q) d e S)

variable (n : ℕ) (h : Nat.Coprime 3 Q) (D : Grid Q)

def g1 := blendK (1/2) (fun b i => D 1 2 (shift n h b i))
    (fun b i => D 2 1 (negshift n h b i))

def g2 := blendK (2/3)
    (blendK (1/2) (fun b i => D 0 2 (addtwo n h b i))
      (fun b i => D 2 0 (subtwo n h b i)))
    (fun b i => D 1 1 (mix n h b i))

def g3 := blendK (1/2) (fun b i => D 0 1 (addsub n h b i))
    (fun b i => D 1 0 (subadd n h b i))

omit [NeZero Q] in
lemma g1_sub (C : Grid Q) : g1 n h (D-C) = g1 n h D - g1 n h C := by
  funext b i
  simp only [g1,blendK,Pi.sub_apply]
  ring
omit [NeZero Q] in
lemma g2_sub (C : Grid Q) : g2 n h (D-C) = g2 n h D - g2 n h C := by
  funext b i
  simp only [g2,blendK,Pi.sub_apply]
  ring
omit [NeZero Q] in
lemma g3_sub (C : Grid Q) : g3 n h (D-C) = g3 n h D - g3 n h C := by
  funext b i
  simp only [g3,blendK,Pi.sub_apply]
  ring

end
end Linnik2.Briar

end

/- MallowWalk -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

def slack (k : ℕ) := bank k * (2*limit (4-k))^2
def toll (k : ℕ) := 2*limit (4-k)*(2*limit k)

lemma Cases.first (a : Cases n h S) :
    Division (g1 n h (fullGrid n h) - g1 n h (lowGrid S h)) (slack 1) (toll 1) := by
  rw [←g1_sub]
  have hp := a.p
  have hm := a.m
  unfold subspace at hp hm
  exact hp.blend hm (by norm_num : (1:ℝ)/2 ∈ Set.Icc 0 1)

lemma Cases.second (a : Cases n h S) :
    Division (g2 n h (fullGrid n h) - g2 n h (lowGrid S h)) (slack 2) (toll 2) := by
  rw [←g2_sub]
  have hp := a.pp
  have hm := a.mm
  have ht := a.pm
  unfold subspace at hp hm ht
  exact (hp.blend hm (by norm_num : (1:ℝ)/2 ∈ Set.Icc 0 1)).blend ht
    (by norm_num : (2:ℝ)/3 ∈ Set.Icc 0 1)

lemma Cases.third (a : Cases n h S) :
    Division (g3 n h (fullGrid n h) - g3 n h (lowGrid S h)) (slack 3) (toll 3) := by
  rw [←g3_sub]
  have hp := a.ppm
  have hm := a.pmm
  unfold subspace at hp hm
  exact hp.blend hm (by norm_num : (1:ℝ)/2 ∈ Set.Icc 0 1)

theorem probes [NeZero n] (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hn : Even n)
    (hS : S ⊆ (3*Q).divisors) (hf : ∀ q ∈ (3*Q).divisors \ S, 16384 ≤ q) :
    Pose (g1 n h (fullGrid n h) - g1 n h (lowGrid S h)) (slack 1) (toll 1) ∧
    Pose (g2 n h (fullGrid n h) - g2 n h (lowGrid S h)) (slack 2) (toll 2) ∧
    Pose (g3 n h (fullGrid n h) - g3 n h (lowGrid S h)) (slack 3) (toll 3) := by
  have H := parts w h hn hS hf
  exact ⟨H.first.pose,H.second.pose,H.third.pose⟩

end
end Linnik2.Briar

end

/- MallowBlock -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

abbrev Point (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

def port : Point n := fun i j k l =>
  tint (-cut h 1) (baseWeight (3*Q))
    (atOne h b + spark i + spark j - spark k - spark l)

lemma port_formula (i j k l : Fin n) : port n h b i j k l =
    if (spark i+spark j-spark k-spark l : ZMod 3) = 1 then
      3 * baseWeight Q (b.val+spark i+spark j-spark k-spark l) else 0 := by
  simpa only [add_zero,zero_add,atOne,port] using alternate h b.val 0 i j k l

theorem port_nn (i j k l : Fin n) : 0 ≤ port n h b i j k l := by
  rw [port_formula]
  split
  · unfold baseWeight
    split <;> positivity
  exact le_rfl

def value (F : Point n) :=
  𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, F i j k l * port n h b i j k l

lemma value_left (F : Point n) :
    value n h b (fun i j k l => F j i k l) = value n h b F := by
  rw [value,expect_comm,value]
  simp only [port,add_right_comm (atOne h b)]

lemma value_right (F : Point n) :
    value n h b (fun i j k l => F i j l k) = value n h b F := by
  apply expect_congr rfl
  intro i _
  refine expect_congr rfl fun j _ => ?_
  rw [expect_comm]
  simp only [port,sub_right_comm (atOne h b + spark i + spark j)]

lemma value_le {F G : Point n} (hl : ∀ i j k l, F i j k l ≤ G i j k l) :
    value n h b F ≤ value n h b G :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
  expect_le_expect fun _ _ => expect_le_expect fun _ _ =>
    mul_le_mul_of_nonneg_right (hl _ _ _ _) (port_nn ..)

end
end Linnik2.Briar

end

/- MallowVal -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma value_add (F H : Point n) :
    value n h b (fun i j k l => F i j k l + H i j k l) = value n h b F + value n h b H := by
  simp only [value,add_mul,expect_add_distrib]

lemma value_sub (F H : Point n) :
    value n h b (fun i j k l => F i j k l - H i j k l) = value n h b F - value n h b H := by
  simp only [value,sub_mul,expect_sub_distrib]

lemma value_scale (c : ℝ) (F : Point n) :
    value n h b (fun i j k l => c * F i j k l) = c * value n h b F := by
  simp only [value,mul_assoc,mul_expect]

lemma value_div (F : Point n) (c : ℝ) :
    value n h b (fun i j k l => F i j k l / c) = value n h b F / c := by
  simp only [value,div_mul_eq_mul_div,expect_div]

def mass := value n h b 1

lemma value_const (c : ℝ) : value n h b (fun _ _ _ _ => c) = c * mass n h b := by
  simpa only [mass,Pi.one_apply,mul_one] using value_scale n h b c 1

lemma mass_nn : 0 ≤ mass n h b :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg zero_le_one (port_nn ..)

end
end Linnik2.Briar

end

/- MallowTwist -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

variable {n : ℕ}

def quad (F : Point n) := 𝔼 i, 𝔼 j, 𝔼 k, 𝔼 l, F i j k l

theorem quad_mix (F : Point n) : quad F = quad (fun i j k l => F i k j l) := by
  unfold quad
  exact expect_congr rfl fun _ _ => expect_comm ..

theorem quad_flip (F : Point n) : quad F = quad (fun i j k l => F k l i j) := by
  simp only [quad]
  have hv : (𝔼 p : Pair n, 𝔼 u : Pair n, F p.1 p.2 u.1 u.2) =
      (𝔼 u : Pair n, 𝔼 p : Pair n, F p.1 p.2 u.1 u.2) := expect_comm ..
  simpa only [Pair,←univ_product_univ,expect_product] using hv

theorem quad_minus (F : Point n) : quad F = quad (fun i j k l => F j k i l) := by
  rw [quad_mix F]
  exact expect_comm ..

theorem quad_carry (F : Point n) : quad F = quad (fun i j k l => F i l j k) := by
  rw [quad_mix F]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  exact expect_comm ..

end
end Linnik2.Briar

end

/- MallowSingles -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma val_p (f : Fin n → ℝ) :
    value n h b (fun i _ _ _ => f i) =
      𝔼 p : Fin n, f p * fullGrid n h 1 2 (shift n h b p) := by
  change quad (fun i j k l => f i * port n h b i j k l) = _
  simp only [quad,fullGrid,output,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,pullback,mul_expect,port,shift]

lemma val_m (f : Fin n → ℝ) :
    value n h b (fun _ _ k _ => f k) =
      𝔼 p : Fin n, f p * fullGrid n h 2 1 (negshift n h b p) := by
  change quad (fun i j k l => f k * port n h b i j k l) = _
  rw [quad_minus]
  simp only [quad,fullGrid,output,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,pullback,mul_expect,port,negshift]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  congr 2
  abel

end
end Linnik2.Briar

end

/- MallowMultis -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

lemma val_pp (f : Fin n → Fin n → ℝ) :
    value n h b (fun i j _ _ => f i j) =
      𝔼 p : Pair n, f p.1 p.2 * fullGrid n h 0 2 (addtwo n h b p) := by
  change quad (fun i j k l => f i j * port n h b i j k l) = _
  simp only [quad,←univ_product_univ,expect_product,fullGrid,output,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,pullback,mul_expect,port,addtwo,shift]

lemma val_mm (f : Fin n → Fin n → ℝ) :
    value n h b (fun _ _ k l => f k l) =
      𝔼 p : Pair n, f p.1 p.2 * fullGrid n h 2 0 (subtwo n h b p) := by
  change quad (fun i j k l => f k l * port n h b i j k l) = _
  rw [quad_flip]
  simp only [quad,←univ_product_univ,expect_product,fullGrid,output,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,mul_expect,port,subtwo,negshift]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  congr 2
  abel

lemma val_pm (f : Fin n → Fin n → ℝ) :
    value n h b (fun i _ k _ => f i k) =
      𝔼 p : Pair n, f p.1 p.2 * fullGrid n h 1 1 (mix n h b p) := by
  change quad (fun i j k l => f i k * port n h b i j k l) = _
  rw [quad_mix]
  simp only [quad,←univ_product_univ,expect_product,fullGrid,output,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,pullback,mul_expect,port,mix,shift]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  congr 2
  abel

lemma val_ppm (f : Fin n → Fin n → Fin n → ℝ) :
    value n h b (fun i j k _ => f i j k) =
      𝔼 p : Triple n, f p.1.1 p.1.2 p.2 * fullGrid n h 0 1 (addsub n h b p) := by
  change quad (fun i j k l => f i j k * port n h b i j k l) = _
  simp only [quad,←univ_product_univ,expect_product,fullGrid,output,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,pullback,mul_expect,port,addsub,addtwo,shift]

lemma val_pmm (f : Fin n → Fin n → Fin n → ℝ) :
    value n h b (fun i _ k l => f i k l) =
      𝔼 p : Triple n, f p.1.1 p.1.2 p.2 * fullGrid n h 1 0 (subadd n h b p) := by
  change quad (fun i j k l => f i k l * port n h b i j k l) = _
  rw [quad_carry]
  simp only [quad,←univ_product_univ,expect_product,fullGrid,output,drift,Function.iterate_succ_apply',
    Function.iterate_zero_apply,push,mul_expect,port,subadd,mix,shift]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  congr 2
  abel

end
end Linnik2.Briar

end

/- MallowPolar -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

open Heron (Pack)

def gather (f : Fin n → ℝ) (i j k l : Fin n) : Pack := ⟨f i,f j,f k,f l⟩
def p1 (D : Grid Q) (f : Fin n → ℝ) :=
  𝔼 i, f i * g1 n h D b i
def p2 (D : Grid Q) (f : Fin n → ℝ) :=
  𝔼 p : Pair n, (f p.1*f p.2) * g2 n h D b p
def p3 (D : Grid Q) (f : Fin n → ℝ) :=
  𝔼 p : Triple n, (f p.1.1*f p.1.2*f p.2) * g3 n h D b p

omit [Fintype B] in
lemma blend_sum (K J : B → I → ℝ) (a : B) (f : I → ℝ) (c : ℝ) :
    (𝔼 i, f i * blendK c K J a i) =
      (1-c)*(𝔼 i, f i*K a i) + c*(𝔼 i, f i*J a i) := by
  simp only [blendK,mul_expect,←expect_add_distrib]
  exact expect_congr rfl fun _ _ => by ring

theorem first_mean (f : Fin n → ℝ) :
    value n h b (fun i j k l => (gather n f i j k l).one) = p1 n h b (fullGrid n h) f := by
  simp only [gather,Heron.Pack.one,value_div,value_add]
  rw [value_left n h b (fun i _ _ _ => f i),value_right n h b (fun _ _ k _ => f k),
    val_p,val_m,p1,g1,blend_sum]
  ring

end
end Linnik2.Briar

end

/- MallowMeans -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

open Heron (Pack)

theorem second_mean (f : Fin n → ℝ) :
    value n h b (fun i j k l => (gather n f i j k l).two) = p2 n h b (fullGrid n h) f := by
  simp only [gather,Heron.Pack.two,value_div,value_add]
  rw [value_left n h b (fun i _ _ l => f i*f l),
    value_left n h b (fun i _ k _ => f i*f k),
    value_right n h b (fun i _ k _ => f i*f k)]
  rw [val_pp n h b (fun i j => f i*f j),val_pm n h b (fun i j => f i*f j),
    val_mm n h b (fun i j => f i*f j),p2,g2,blend_sum,blend_sum]
  ring

theorem third_mean (f : Fin n → ℝ) :
    value n h b (fun i j k l => (gather n f i j k l).three) = p3 n h b (fullGrid n h) f := by
  simp only [gather,Heron.Pack.three,value_div,value_add]
  rw [value_left n h b (fun i _ k l => f i*f k*f l),
    value_right n h b (fun i j k _ => f i*f j*f k)]
  rw [val_ppm n h b (fun i j k => f i*f j*f k),val_pmm n h b (fun i j k => f i*f j*f k),
    p3,g3,blend_sum]
  ring

end
end Linnik2.Briar

end

/- MallowLinear -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

variable (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ)

open Heron (Pack)

def yield4 (f : Fin n → ℝ) :=
  value n h b (fun i j k l => (gather n f i j k l).four)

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
end Linnik2.Briar

end

/- MallowPetals -/
section
namespace Linnik2.Briar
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

def displaced (x : ℝ) (f : Fin n → ℝ) (i : Fin n) := f i - x
def residual (m t : ℝ) (f : Fin n → ℝ) (i : Fin n) := (f i-m)^2 - t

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
end Linnik2.Briar

end

/- MallowForm -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

structure Form (n : ℕ) where
  base : ℝ
  one : Fin n → ℝ
  two : Pair n → ℝ
  three : Triple n → ℝ

def form (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) (f g e : Fin n → ℝ) : Form n where
  base := c₀
  one i := c₁*f i + c₂*g i
  two p := c₃*(f p.1*f p.2) + c₅*(e p.1*e p.2)
  three p := c₄*(f p.1.1*f p.1.2*f p.2)

def pairK (f g : I → ℝ) := 𝔼 i, f i * g i

def Form.score (L : Form n) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (D : Grid Q) : ℝ :=
  L.base*mass n h b + pairK L.one (g1 n h D b) +
    pairK L.two (g2 n h D b) + pairK L.three (g3 n h D b)

theorem score_eq (D : Grid Q) (b : (ZMod Q)ˣ) (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ)
    (f g e : Fin n → ℝ) :
    (form c₀ c₁ c₂ c₃ c₄ c₅ f g e).score h b D =
    schedule n h b D c₀ c₁ c₂ c₃ c₄ c₅ f g e := by
  unfold Form.score pairK
  simp only [form,add_mul,expect_add_distrib,mul_assoc,←mul_expect,schedule,p1,p2,p3]
  ring

end
end Linnik2.Briar

end

/- MallowRange -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

structure Charge (B : Type) where
  rms : B → ℝ
  leak : B → ℝ

def Paid (v : Charge B) (k : ℕ) : Prop :=
  (∀ b, 0 ≤ v.rms b) ∧ (∀ b, 0 ≤ v.leak b) ∧
    (𝔼 b, v.rms b^2) ≤ slack k ∧ (𝔼 b, v.leak b) ≤ toll k

def Charge.test (v : Charge B) (b : B) (f : I → ℝ) :=
  v.rms b * √(𝔼 i, f i^2) + v.leak b * ‖f‖

theorem fit (A D : B → I → ℝ) (k : ℕ)
    (hu : Pose (A-D) (slack k) (toll k)) :
    ∃ v : Charge B, Paid v k ∧
      ∀ b (f : I → ℝ), |pairK f (A b) - pairK f (D b)| ≤ v.test b f := by
  rcases hu with ⟨y,z,hy,hz,hv,hw,hs⟩
  refine ⟨⟨y,z⟩,⟨hy,hz,hv,hw⟩,fun b f => ?_⟩
  have hl : ∀ i, |f i| ≤ ‖f‖ := fun i => Real.norm_eq_abs _ ▸ norm_le_pi_norm f i
  simpa only [pairK,Charge.test,Pi.sub_apply,mul_sub,expect_sub_distrib] using hs b f _ hl

end
end Linnik2.Briar

end

/- MallowThrees -/
section
namespace Linnik2.Briar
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

lemma gather_valid (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (i j k l : Fin n) :
    (gather n f i j k l).Valid := ⟨hf i,hf j,hf k,hf l⟩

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
end Linnik2.Briar

end

/- MallowBudget -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

structure Allowance (B : Type) where
  a : Charge B
  b : Charge B
  c : Charge B

def Allowance.valid (U : Allowance B) := Paid U.a 1 ∧ Paid U.b 2 ∧ Paid U.c 3

def Allowance.fee (U : Allowance B) (b : B) (L : Form n) :=
  U.a.test b L.one + U.b.test b L.two + U.c.test b L.three

def Accepts (h : Nat.Coprime 3 Q) (S : Finset ℕ) (n : ℕ)
    (U : Allowance (ZMod Q)ˣ) :=
  ∀ (b : (ZMod Q)ˣ) (L : Form n),
    |L.score h b (fullGrid n h) - L.score h b (lowGrid S h)| ≤ U.fee b L

theorem account [NeZero n] (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hn : Even n)
    (hS : S ⊆ (3*Q).divisors) (hf : ∀ q ∈ (3*Q).divisors \ S, 16384 ≤ q) :
    ∃ U : Allowance (ZMod Q)ˣ, U.valid ∧ Accepts h S n U := by
  obtain ⟨h₁,h₂,h₃⟩ := probes w h hn hS hf
  obtain ⟨u,hu,hu'⟩ := fit _ _ _ h₁
  obtain ⟨v,hv,hv'⟩ := fit _ _ _ h₂
  obtain ⟨z,hz,hz'⟩ := fit _ _ _ h₃
  refine ⟨⟨u,v,z⟩,⟨hu,hv,hz⟩,fun b L => ?_⟩
  simp only [Form.score,Allowance.fee,abs_le]
  obtain ⟨ua,ub⟩ := abs_le.mp (hu' b L.one)
  obtain ⟨va,vb⟩ := abs_le.mp (hv' b L.two)
  obtain ⟨za,zb⟩ := abs_le.mp (hz' b L.three)
  constructor
  · linarith only [ua,va,za]
  · linarith only [ub,vb,zb]

end
end Linnik2.Briar

end

/- MallowSheet -/
section
namespace Linnik2.Briar
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {B I X : Type} [Fintype B] [Fintype I] [Fintype X]
variable {c m r s t u v w : ℝ} {F G H : X → ℝ} {loc : B → I → X}

open Arcade GBLin.Alias GoldbachLiLiuFourier GoldbachLiLiuCanonicalPrefix
variable {Q n : ℕ} [NeZero Q] {h : Nat.Coprime 3 Q} {S : Finset ℕ}

open Heron

def stencil4 (v : Fin n → ℝ) (a V x : ℝ) :=
  form (Petal.constant a V x) (4*Petal.entry a V x) (2*(V+x^2))
    (6*(a^2-x^2)) (4*(a-x)) 1
    (displaced n a v) (residual n 0 (V+a^2) v)
    (residual n (a-x) (V+x^2) v)
def stencil3 (v : Fin n → ℝ) (a : ℝ) :=
  form (a^3) (3*a^2) 0 (3*a) 1 0 (displaced n a v) 0 0
def stencilC (v : Fin n → ℝ) (a : ℝ) :=
  form (a-3*a^2+3*a^3) ((1-3*a)^2) 0 (9*a-3) 3 0 (displaced n a v) 0 0

def active (v : Fin n → ℝ) (L : Form n) :=
  (∃ a V x, L = stencil4 v a V x) ∨
  (∃ a, L = stencil3 v a) ∨ (∃ a, L = stencilC v a)

theorem active.cost {v : Fin n → ℝ} {L : Form n} (hu : active v L)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) :
    yield4 n h b v ≤ L.score h b (fullGrid n h) := by
  rcases hu with ⟨a,V,x,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · rw [stencil4,score_eq]
    exact invoice4 ..
  · rw [stencil3,score_eq]
    exact invoice3 _ _ _ _ _ hv
  rw [stencilC,score_eq]
  exact invoice_other _ _ _ _ _ hv

theorem Accepts.estimate {U : Allowance (ZMod Q)ˣ} (HA : Accepts h S n U)
    {v : Fin n → ℝ} {L : Form n} (hu : active v L)
    (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (b : (ZMod Q)ˣ) :
    yield4 n h b v ≤ L.score h b (lowGrid S h) + U.fee b L :=
  (hu.cost hv h b).trans (by linarith only [(abs_le.mp (HA b L)).2])

end
end Linnik2.Briar

end

/- WeavePort -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

lemma offset (Q : ℕ) (i j k l : Fin d) :
    (step (i,j) (k,l) : ZMod Q) = spark i+spark j-spark k-spark l := by
  simp [Arcade.step,amount,spark,sub_sub]

theorem atPort (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (i j k l : Fin d) :
    port d h b i j k l =
    3 * tile 1 b.val (white * orient (1 : ZMod Q → ℝ) (-1)) (i,j) (k,l) := by
  rw [port_formula,tile,Arcade.pick,offset,offset,Pi.mul_apply,orient,Pi.one_apply,mul_one]
  rw [←add_sub_assoc,←add_sub_assoc,←add_assoc]
  split
  · rw [one_mul]
    rfl
  rw [zero_mul,mul_zero]

end
end Linnik2.Weave

end

/- WeaveEmbed -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

lemma row (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (v : Fin d → ℝ) :
    yield4 d h b v = 3 * fixed v 1 b.val := by
  unfold yield4 value fixed Arcade.gauge
  simp only [Slot,←univ_product_univ,expect_product,mul_expect]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
    expect_congr rfl fun k _ => expect_congr rfl fun l _ => ?_
  rw [atPort]
  simp only [Heron.Pack.four,Briar.gather,fourMag,twoMag]
  ring

lemma row_full (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) (d : ℕ) :
    mass d h b = 3 * rows d b.val := by
  rw [rows,←row,yield4]
  refine congrArg (value d h b) ?_
  funext i j k l
  simp only [Briar.gather,Heron.Pack.four,Pi.one_apply,one_mul]

variable (s : Shell w Q)

def spot (b : (ZMod w)ˣ) := (s.loc_unit b).unit

theorem spot_mean (F : (ZMod Q)ˣ → ℝ) :
    (𝔼 b, F (spot s b)) = 𝔼 b, F b := by
  let f : ZMod Q → ℝ := fun z => if hz : IsUnit z then F hz.unit else 0
  have hv (b : (ZMod w)ˣ) : f (s.location b) = F (spot s b) := dite_eq_left (s.loc_unit b)
  have hw (b : (ZMod Q)ˣ) : f b.val = F b := by
    rw [show f b.val = F b.isUnit.unit from dite_eq_left b.isUnit]
    exact congrArg F (Units.ext rfl)
  simpa only [hv,hw] using s.loc_mean f

theorem row_total (d : ℕ) :
    board w (1 : Fin d → ℝ) 1 = 𝔼 b, mass d s.coprime b := by
  simp only [s.loc_all,row_full,mul_expect]

theorem row_single (b : (ZMod w)ˣ) (v : Fin d → ℝ) :
    degree v 1 b = yield4 d s.coprime (spot s b) v :=
  (s.loc_degree v 1 b).trans (row s.coprime (spot s b) v).symm

end
end Linnik2.Weave

end

/- WeaveCycle -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

theorem wide (s : Shell (rack q) Q) : Wide (3*Q) q.factorial := by
  have h₂ : Nat.Coprime 2 Q := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => s.no2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,NeZero.ne Q⟩))
  have ho : Odd (3*Q) := Odd.mul (by decide) (Nat.coprime_two_left.mp h₂)
  refine ⟨(Nat.squarefree_mul s.coprime).mpr ⟨Nat.prime_three.squarefree,s.sq⟩,ho,?_⟩
  have hd : 3*Q ∣ rack q := s.coprime.mul_dvd_of_dvd_of_dvd s.three s.divide
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr
    ((Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd)).symm

lemma even (hq : 2 ≤ q) : Even q.factorial :=
  even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) hq)

end
end Linnik2.Weave

end

/- WeaveCap -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

variable {I J : Type} [Fintype J]

structure At (v : J → Fin d → ℝ) (r : J → ℝ) (L : I → Label) : Prop where
  box : ∀ y i, v y i ∈ Set.Icc (0:ℝ) 1
  path : ∀ y, PathRule (v y)
  nn : ∀ y, 0 ≤ r y
  low : ∀ y, 0 < r y → admissible (v y)
  mass : (∑ y, r y) ≤ 4.09754
  paid : ∀ i, (∑ y, (L i).test d (v y)*r y) ≤ (L i).price

omit [NeZero w] in
lemma at_spot {L : I → Label} {v : J → Fin d → ℝ} {g : J → (ZMod w)ˣ → ℝ}
    (ha : Allowed L v g) (b : (ZMod w)ˣ) :
    At v (fun y => g y b^2) L :=
  ⟨ha.box,ha.path,fun _ => sq_nonneg _,fun y hy =>
    ha.low y b (lt_of_le_of_ne (ha.nn y b) (fun he => by rw [←he] at hy;norm_num at hy)),
    ha.mass b, fun i => ha.priced i b⟩

def Cap (h : Nat.Coprime 3 Q) (n : ℕ) (L : I → Label) (A ε : ℝ) :=
  ∃ F : (ZMod Q)ˣ → ℝ, (𝔼 b, F b) ≤ A*(𝔼 b, Briar.mass n h b)+ε ∧
    ∀ b, ∀ {J : Type} [Fintype J] (v : J → Fin n → ℝ) (r : J → ℝ), At v r L →
      (∑ y, yield4 n h b (v y) * r y) ≤ F b

theorem transfer (s : Shell w Q) (v : J → Fin d → ℝ) (g : J → (ZMod w)ˣ → ℝ)
    (h : ∀ y i, 0 ≤ v y i) :
    (∑ y, board w (v y) (g y)) ≤
      𝔼 b : (ZMod w)ˣ, ∑ y, yield4 d s.coprime (spot s b) (v y) * g y b ^ 2 := by
  rw [expect_sum_comm]
  refine sum_le_sum fun y _ => ?_
  exact schur (s:=1) (h y) (fun _ => zero_lt_one)
    (fun b => by rw [row_single s,Pi.one_apply,mul_one]) (g y)

end
end Linnik2.Weave

end

/- WeaveCells -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

variable {I : Type} {L : I → Label}

theorem Cap.boardCost (s : Shell w Q) (hc : Cap s.coprime n L A ε) :
    FiniteCost L n w A ε := by
  obtain ⟨F,hF,hc⟩ := hc
  intro J _ v g hg
  refine (transfer s v g (fun y i => (hg.box y i).1)).trans ?_
  have he := expect_le_expect (s:=univ) (fun b _ =>
    hc (spot s b) v _ (at_spot hg b))
  rw [spot_mean] at he
  rw [row_total s]
  exact he.trans hF

def Sheet (h : Nat.Coprime 3 Q) (n : ℕ) (L : I → Label) (A ε : ℝ)
    (S : Finset ℕ) :=
  ∀ U : Allowance (ZMod Q)ˣ, U.valid → Accepts h S n U →
  ∃ F : (ZMod Q)ˣ → ℝ, (𝔼 b, F b) ≤ A*(𝔼 b, Briar.mass n h b)+ε ∧
    ∀ b, ∀ {J : Type} [Fintype J] (v : J → Fin n → ℝ) (r : J → ℝ), At v r L →
    ∃ σ : J → Form n, (∀ y, active (v y) (σ y)) ∧
      (∑ y, ((σ y).score h b (lowGrid S h) + U.fee b (σ y))*r y) ≤ F b

lemma Sheet.cap [NeZero n] (hw : Wide (3*Q) n) (hn : Even n)
    (hS : S ⊆ (3*Q).divisors) (hf : ∀ q ∈ (3*Q).divisors \ S, 16384 ≤ q)
    (hs : Sheet h n L A ε S) :
    Cap h n L A ε := by
  obtain ⟨U,hu,hh⟩ := account hw h hn hS hf
  obtain ⟨F,hF,hG⟩ := hs U hu hh
  refine ⟨F,hF,fun b J _ v r a => ?_⟩
  obtain ⟨σ,hσ,hp⟩ := hG b v r a
  exact le_trans (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (hh.estimate (hσ y) (a.box y) b) (a.nn y)) hp

end
end Linnik2.Weave

end

/- WeaveFinal -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

def Columns (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (I : Type) (_ : Fintype I) (L : I → Label),
  ∀ᶠ q : ℕ in atTop, ∃ (Q : ℕ) (_ : NeZero Q) (s : Shell (rack q) Q),
    Cap s.coprime q.factorial L A ε

def Tables (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (I : Type) (_ : Fintype I) (L : I → Label),
  ∀ᶠ q : ℕ in atTop, ∃ (Q : ℕ) (_ : NeZero Q) (s : Shell (rack q) Q) (S : Finset ℕ),
    S ⊆ (3*Q).divisors ∧ (∀ k ∈ (3*Q).divisors \ S, 16384 ≤ k) ∧
      Sheet s.coprime q.factorial L A ε S

theorem Tables.columns (ht : Tables A) : Columns A := by
  intro ε hε
  obtain ⟨I,hI,L,hu⟩ := ht ε hε
  refine ⟨I,hI,L,?_⟩
  filter_upwards [hu,eventually_ge_atTop 2] with q hq he
  obtain ⟨Q,hQ,s,S,hs,hf,hc⟩ := hq
  exact ⟨Q,hQ,s,hc.cap (wide s) (even he) hs hf⟩

theorem Columns.step (hc : Columns A) : FiniteStep A := by
  intro ε hε
  obtain ⟨I,hI,L,hu⟩ := hc ε hε
  refine ⟨I,hI,L,?_⟩
  filter_upwards [hu] with q hq
  obtain ⟨Q,_,s,hf⟩ := hq
  exact hf.boardCost s

theorem Tables.done (ht : Tables A) (ha : 0 ≤ A) (hA : A < 7/8) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    sides (Nat.log 2 N / 20) (actual N) ≤
      (15/8 : ℝ)*N*sides (Nat.log 2 N / 20) KcDev.SingularWheel.S :=
  ht.columns.step.done ha hA

end
end Linnik2.Weave

end

/- WeaveMatch -/
section
namespace Linnik2.Weave
open Finset Real Filter Blue Kiln Arcade Briar
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {S : Finset ℕ} {A ε : ℝ}

theorem Tables.frozen (h : Tables A) (ha : 0 ≤ A) (hA : A < 7/8) :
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
  classical
  obtain ⟨N₀,hN,h⟩ := h.done ha hA
  refine ⟨N₀,hN,fun N hn he => ?_⟩
  have hh := h N hn he
  have hp (l : ℕ) : panel l =
      ((shifts l).product (shifts l)).filter
        (fun p => p.1 ≠ p.2 ∧ Blue.change p.1 p.2 % 3 ≠ 0) := by
    ext
    rw [panel,Finset.mem_filter,Finset.mem_filter]
    rfl
  rw [sides,sides,hp] at hh
  exact hh

end
end Linnik2.Weave

end

/- AloePoints -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

def lane (𝒱 : Ultrafilter Sample) (k : ℕ) :=
  ⨅ s : ℕ, trains 𝒱 s k totalDensity

lemma lane_le (s : ℕ) : lane 𝒱 k ≤ trains 𝒱 s k totalDensity :=
  iInf_le _ s

lemma model_limit (hm : ModelsPart 𝒱 ℱ k entire totalDensity L₁) :
    Tendsto L₁ ℱ (lane 𝒱 k) := le_iInf fun s => hm.tends s

lemma model_id (hm : ModelsPart 𝒱 ℱ k entire totalDensity L₁) :
    ModelsPart 𝒱 (lane 𝒱 k) k entire totalDensity id :=
  ⟨hm.rep,fun s => tendsto_id.mono_right (lane_le s)⟩

lemma member (p : Set FieldAt) : p ∈ lane 𝒱 k ↔ ∃ i, p ∈ trains 𝒱 i k totalDensity := by
  have hd : Directed (· ≥ ·) (fun i => trains 𝒱 i k totalDensity) :=
    fun i j => ⟨max i j,trains_le _ _ _ (le_max_left ..),trains_le _ _ _ (le_max_right ..)⟩
  exact mem_iInf_of_directed hd _

def seq (m : ℕ) : ℝ := 1/((m:ℝ)+1)
lemma seq_pos (m : ℕ) : 0 < seq m := by unfold seq; positivity

end
end Linnik2.Aloe

end

/- AloeStrip -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

abbrev Address := ℕ × ℕ × ℕ

theorem strip (P : FieldAt → Prop) (he : ¬∀ᶠ v in lane 𝒱 k, P v) :
    ∃ f : Address → FieldAt, (∀ a, ¬P (f a)) ∧
      ∀ p ∈ lane 𝒱 k, ∃ a, f a ∈ p := by
  have hg (s j : ℕ) : ¬(∀ D : ℝ, 0 < D → ∃ σ : ℝ, 0 < σ ∧
      ∀ i U V, FromTrain 𝒱 s k V → PieceFit 𝒱 totalDensity U V i D (seq j) σ → P V) :=
    fun h => he ((member _).mpr ⟨s,seq j,seq_pos _,h⟩)
  push Not at hg
  choose D hD hk using hg
  have hfun (a : Address) := hk a.1 a.2.1 (seq a.2.2) (seq_pos _)
  choose i U V hv ht hn using hfun
  refine ⟨V,hn,fun p hp => ?_⟩
  obtain ⟨s,δ,hδ,hp'⟩ := (member _).mp hp
  obtain ⟨u,hu⟩ := exists_nat_one_div_lt hδ
  obtain ⟨σ,hσ,hp''⟩ := hp' (D s u) (hD s u)
  obtain ⟨v,hw⟩ := exists_nat_one_div_lt hσ
  let t : Address := (s,u,v)
  exact ⟨t,hp'' (i t) (U t) (V t) (hv t) ((ht t).relax hu.le hw.le)⟩

end
end Linnik2.Aloe

end

/- AloeSteer -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

variable {T : Type} [Countable T] [Nonempty T]

lemma disjoint_cofinal (B : T → ℕ → Prop) (hb : ∀ i, ¬∀ᶠ q : ℕ in atTop, B i q) :
    ∃ (a : ℕ → T) (s : ℕ → ℕ), Function.Injective (fun i => (s i).factorial) ∧
      (∀ i, ¬B (a i) (s i)) ∧ ∀ t j, ∃ i, a i = t ∧ j ≤ s i := by
  obtain ⟨u,hu⟩ := exists_surjective_nat (T × ℕ)
  have h (i : T) (M : ℕ) : ∃ q, M < q ∧ ¬B i q := by
    by_contra! h
    exact hb i ((eventually_gt_atTop M).mono h)
  choose g hg hn using h
  let v (i : ℕ) (q : ℕ) := g (u i).1 (max (u i).2 q)
  let s : ℕ → ℕ := Nat.rec (v 0 0) (fun i last => v (i+1) last)
  have h₀ (i q : ℕ) := hg (u i).1 (max (u i).2 q)
  have ht : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact (le_max_right ..).trans_lt (h₀ (i+1) (s i))
  have hx (i : ℕ) : (u i).2 < s i ∧ ¬B (u i).1 (s i) := by
    have hh (z : ℕ) : (u i).2 < v i z ∧ ¬B (u i).1 (v i z) :=
      ⟨(le_max_left ..).trans_lt (h₀ _ z),hn _ _⟩
    cases i with
    | zero => exact hh 0
    | succ i => exact hh (s i)
  have hf : StrictMono (fun i => (s i).factorial) := fun i _ hi =>
    Nat.factorial_lt_of_lt ((Nat.zero_le _).trans_lt (hx i).1) (ht hi)
  refine ⟨fun i => (u i).1,s,hf.injective,fun i => (hx i).2,fun t j => ?_⟩
  obtain ⟨i,hi⟩ := hu (t,j)
  have ha := (hx i).1
  rw [hi] at ha
  exact ⟨i,congrArg Prod.fst hi,ha.le⟩

end
end Linnik2.Aloe

end

/- AloeUniform -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

theorem promote {T : Type} (R : FieldAt → ℕ → T → Prop)
    (h : ∀ a : ℕ → T, ∀ᶠ v in lane 𝒱 k, ∀ᶠ q : ℕ in atTop, R v q (a q.factorial)) :
    ∀ᶠ v in lane 𝒱 k, ∀ᶠ q : ℕ in atTop, ∀ t, R v q t := by
  by_contra h'
  obtain ⟨f,hf,hit⟩ := strip _ h'
  let B := fun (i : Address) q => ∀ t, R (f i) q t
  obtain ⟨b,s,hs,hb,hg⟩ := disjoint_cofinal B hf
  have hbad (i : ℕ) : ∃ t, ¬R (f (b i)) (s i) t := not_forall.mp (hb i)
  choose t ht using hbad
  let a := t ∘ Function.invFun (fun i => (s i).factorial)
  have ha (i : ℕ) : a (s i).factorial = t i := by
    unfold a
    rw [Function.comp_apply,Function.leftInverse_invFun hs i]
  obtain ⟨w,hw⟩ := hit _ (h a)
  change ∀ᶠ q : ℕ in atTop, R (f w) q (a q.factorial) at hw
  obtain ⟨q,hq⟩ := eventually_atTop.1 hw
  obtain ⟨i,h₁,h₂⟩ := hg w q
  exact ht i (by rw [h₁,←ha];exact hq _ h₂)

end
end Linnik2.Aloe

end

/- AloeMenu -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

open Finch.Pecan (Enough)
open Mesa (Depth)
variable {T : Type} {P : T → Program}

def Flexible (P : T → Program) (A : ℝ) :=
  ∀ a : ℕ → T, Pays (fun d => P (a d) d) A

def Entry (𝒱 : Ultrafilter Sample) (P : Program) (A ε : ℝ) (v : FieldAt) (q : ℕ) :=
  ∀ w [NeZero w], w ∣ wheel q.factorial → ∀ᶠ x in 𝒱,
    Enough w (fixedWeight q x) (v x) (weightAt P q.factorial x.modulus) A ε

theorem Flexible.all [NeBot ℱ] {o : Run 2 (k+1) neutral 0.5}
    (hP : Flexible P A) (hm : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : Depth k)
    (hk' : 16384 < k+1) (he : 0 < ε) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ t, Entry 𝒱 (P t) A ε (L₁ j) q := by
  let : NeBot (lane 𝒱 (k+1)) := (model_limit hm).neBot
  exact (model_limit hm).eventually (promote (𝒱:=𝒱) (k:=k+1) (fun v q t => Entry 𝒱 (P t) A ε v q)
    (fun a => hP a (model_id hm) hv hk hk' ε he))

end
end Linnik2.Aloe

end

/- AloeAverage -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

open Finch.Pecan (Enough)
open Mesa (Depth)
variable {T : Type} {P : T → Program}

variable {I : Type} [Fintype I]

lemma enough_mix [NeZero X] [NeZero w] {G f : ZMod X → ℝ}
    {F : I → ZMod X → ℝ} {c : I → ℝ} (hc : ∀ i, 0 ≤ c i)
    (ht : ∑ i, c i = 1) (ho : ∀ i, Enough w G f (F i) A ε) :
    Enough w G f (fun x => ∑ i, c i * F i x) A ε := by
  choose e he hu using ho
  refine ⟨fun b => ∑ i, c i * e i b,⟨fun b =>
    sum_nonneg fun i _ => mul_nonneg (hc i) ((he i).1 b),?_⟩,fun b => ?_⟩
  · rw [sum_comm]
    simp_rw [←mul_sum]
    exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i).2 (hc i))
      (le_of_eq (by rw [←sum_mul,ht,one_mul]))
  have hv := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hu i b) (hc i)
  simp only [mul_add,sum_add_distrib,←sum_mul,ht,one_mul] at hv
  refine le_trans (le_of_eq ?_) hv
  simp only [Finch.Pecan.trace,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def Sampled (P : T → Program) (S : Program) : Prop :=
  ∀ d : ℕ, [NeZero d] → ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (f : I → T),
    (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ ∀ v, S d v = ∑ i, c i * P (f i) d v

end
end Linnik2.Aloe

end

/- AloeLottery -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

open Finch.Pecan (Enough)
open Mesa (Depth)
variable {T : Type} {P : T → Program}

variable {S : Program}

theorem Flexible.sample (hP : Flexible P A) (hs : Sampled P S) : Pays S A := by
  intro ι ℱ _ L₁ 𝒱 k o hm hv hk hk' ε he
  filter_upwards [hP.all hm hv hk hk' he] with j hj
  filter_upwards [hj] with q hq
  let : NeZero q.factorial := ⟨(Nat.factorial_pos q).ne'⟩
  obtain ⟨I,hI,c,f,hc,ht,hh⟩ := hs q.factorial
  intro w _ hw
  filter_upwards [eventually_all.mpr (fun i : I => hq (f i) w hw)] with x hx
  have hz : weightAt S q.factorial x.modulus =
      fun y => ∑ i, c i * weightAt (P (f i)) q.factorial x.modulus y := by
    funext y
    exact hh (envelope q.factorial y)
  rw [hz]
  exact enough_mix hc ht hx

lemma Sampled.nonnegative (hs : Sampled P S)
    (hp : ∀ t d X [NeZero d] [NeZero X] (y : ZMod X), 0 ≤ weightAt (P t) d X y)
    (d X : ℕ) [NeZero d] [NeZero X] (y : ZMod X) :
    0 ≤ weightAt S d X y := by
  obtain ⟨I,hI,c,f,hc,_,hh⟩ := hs d
  rw [weightAt,hh]
  exact sum_nonneg fun i _ => mul_nonneg (hc i) (hp _ _ _ y)

end
end Linnik2.Aloe

end

/- AloeProfiles -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)

def chain (a : ℕ → Law) : Law where
  p d := (a d).p d
  nn d := (a d).nn d
  total d _ := (a d).total d

def shot (P : Program) (p r t : ℝ) (σ : Law × Law) : Program :=
  tilted σ.1 (couple p P (shaped σ.2)) r t

variable {P : Program} {c p r t : ℝ}

theorem sector (hp : Qualified P c) (h : p ∈ Set.Icc (0:ℝ) 1)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1)
    (hh : p*c+(1-p)*1.5 < r+t) :
    Flexible (shot P p r t) 2.2043 := by
  intro a
  let D := 1.5 + (r+t-(p*c+(1-p)*1.5))/2
  have hd : 1.5 < D := by unfold D; linarith only [hh]
  have hD : p*c+(1-p)*D < r+t := by
    unfold D
    nlinarith only [hh,mul_nonneg h.1 (sub_nonneg.mpr hh.le)]
  intro ι ℱ _ L₁ 𝒱 k o hm hv hk hk' ε he
  exact mixed_charge (chain (fun d => (a d).1)) hp (chain (fun d => (a d).2)) hd h ht hr hs hD
    hm hv hk hk' ε he

lemma shot_nn (P : Program) (p r t : ℝ) (σ : Law × Law)
    (d X : ℕ) [NeZero d] [NeZero X] (y : ZMod X) :
    0 ≤ weightAt (shot P p r t σ) d X y := by
  have h := selected_mem (d:=d) σ.1 y
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (gate_nn ..))
    (mul_nonneg h.1 (gate_nn ..))

end
end Linnik2.Aloe

end

/- AloePoint -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)
variable {P : Program} {c p r t : ℝ}

def atNat (j : ℕ) : Law where
  p d i := if j % d = i.val then 1 else 0
  nn d i := by split <;> simp
  total d _ := by
    let k : Fin d := ⟨j % d,Nat.mod_lt _ (NeZero.pos d)⟩
    have h (i : Fin d) : j % d = i.val ↔ k=i := ⟨fun H => Fin.ext H,fun H => congrArg Fin.val H⟩
    simp [h]

lemma atNat_select (i : Fin d) (v : Fin d → ℝ) :
    selected (atNat i.val) d v = v i^2 := by
  have h (j : Fin d) : i.val = j.val ↔ i=j := Fin.ext_iff.symm
  simp [selected,atNat,Nat.mod_eq_of_lt i.isLt,h]

def trigger (b r t a : ℝ) :=
  (1-b)*gate r a + b*gate t a

def part (P : Program) (p r t : ℝ) (ρ : Law) : Program := fun d v =>
  ∑ i : Fin d, ρ.p d i * trigger (v i ^ 2) r t (p*P d v+(1-p)*((1+v i ^ 2)/2))

lemma part_sample (ρ : Law) : Sampled (shot P p r t) (part P p r t ρ) := by
  intro d _
  refine ⟨Fin d,inferInstance,ρ.p d,fun i => (atNat i.val,atNat i.val),ρ.nn d,
    ρ.total d,fun v => ?_⟩
  simp only [part,shot,tilted,shaped,couple,atNat_select,trigger]

end
end Linnik2.Aloe

end

/- AloeLabel -/
section
namespace Linnik2.Aloe
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing Blue
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X : ℕ} {ε A : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}

open Finch.Pine (Law)
open Finch.Pecan (gate gate_nn)
variable {P : Program} {c p r t : ℝ}

theorem local_cost (hp : Qualified P c) (h : p ∈ Set.Icc (0:ℝ) 1)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1)
    (hh : p*c+(1-p)*1.5 < r+t) (ρ : Law) :
    Pays (part P p r t ρ) 2.2043 :=
  (sector hp h ht hr hs hh).sample (part_sample ρ)

def localLabel (hp : Qualified P c) (h : p ∈ Set.Icc (0:ℝ) 1)
    (ht : 0.468 < t) (hr : t ≤ r) (hs : r ≤ 1)
    (hh : p*c+(1-p)*1.5 < r+t) (ρ : Law) : Label :=
  ⟨part P p r t ρ,2.2043,by norm_num,local_cost hp h ht hr hs hh ρ,
   (part_sample ρ).nonnegative (shot_nn P p r t)⟩

def above (r : ℝ) (ρ : Law) : Program := fun d v =>
  ∑ i, ρ.p d i * gate r (v i ^ 2)

lemma local_above (P : Program) (r : ℝ) (ρ : Law) :
    part P 0 ((1+r)/2) ((1+r)/2) ρ = above r ρ := by
  funext d v
  refine sum_congr rfl fun i _ => ?_
  have he : (1+r)/2 ≤ (1+v i^2)/2 ↔ r ≤ v i^2 := by constructor <;> intro h <;> linarith
  simp only [trigger,gate,zero_mul,zero_add,sub_zero,one_mul,he]
  ring

theorem above_cost (hr : 0.5 < r) (hs : r ≤ 1) (ρ : Law) :
    Pays (above r ρ) 2.2043 := by
  rw [←local_above joint]
  exact local_cost joint_qualified (by constructor <;> norm_num) (by linarith) le_rfl
    (by linarith) (by linarith) ρ

end
end Linnik2.Aloe

end
