import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U30
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger031 for the common LinnikFiveUnconditional environment.

/- MangoBudget -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {Pr : ι → Selection → Prop} {u : ℕ → ι}

def common (Pr : ι → Selection → Prop) (u : ℕ → ι) (A : Selection) :=
  ∀ n, Pr (u n) A

lemma countable_budget [Nonempty ι] (Pr : ι → Selection → Prop)
    (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∃ u : ℕ → ι, ∀ A, common Pr u A → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in 𝒱, loadOn A x ≤ sInf (readings Pr 𝒱)+ε := by
  let b := readings Pr 𝒱
  have h (n : ℕ) : ∃ R ∈ b, R < sInf b + 1/((n:ℝ)+1) :=
    exists_lt_of_csInf_lt (readings_ne Pr hv) (lt_add_of_pos_right _ (by positivity))
  choose R hR hr using h
  choose f hf using hR
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ × ℕ)
  refine ⟨fun i => f (g i).1 (g i).2,fun A ha ε he => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  have h₀ (m : ℕ) : Pr (f n m) A := by
    obtain ⟨i,hi⟩ := hg (n,m)
    simpa only [hi] using ha i
  exact (hf n A h₀).mono fun _ hx => hx.trans ((hr n).le.trans (add_le_add le_rfl hn.le))




lemma nearly_full (𝒱 : Ultrafilter Sample) (h : ∀ i, Pr i (fun _ => ∅))
    (u : ℕ → ι) (i : ι) (he : 0 < ε) :
    ∃ A, common Pr u A ∧ Pr i A ∧
      ∀ᶠ x in 𝒱, sInf (readings Pr 𝒱) - ε < loadOn A x := by
  let M := sInf (readings Pr 𝒱)
  by_contra hf
  have hB : M-ε ∈ readings Pr 𝒱 := by
    refine ⟨fun n => if n = 0 then i else u (n-1),fun A ha => ?_⟩
    rcases 𝒱.em (fun x => loadOn A x ≤ M-ε) with h₁|h₂
    · exact h₁
    refine (hf ⟨A,fun n => ?_,?_,h₂.mono fun _ hx => lt_of_not_ge hx⟩).elim
    · simpa using ha (n+1)
    simpa using ha 0
  exact (not_lt_of_ge (csInf_le (readings_below 𝒱 h) hB)) (sub_lt_self M he)

def Approached (𝒱 : Ultrafilter Sample) (A : Selection) (R : Selection → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ B, R B ∧ ∀ᶠ x in 𝒱, loadOn (fun x => A x ∪ B x) x - loadOn B x ≤ ε

theorem countable_reduction [Nonempty ι] (hv : (𝒱 : Filter Sample) ≤ o.models)
    (h₀ : ∀ i, Pr i (fun _ => ∅))
    (hu : ∀ i A B, Pr i A → Pr i B → Pr i (fun x => A x ∪ B x))
    (hc : ∀ i A, Approached 𝒱 A (Pr i) → Pr i A) :
    ∃ u : ℕ → ι, ∀ A, common Pr u A → ∀ i, Pr i A := by
  obtain ⟨u,hb⟩ := countable_budget Pr hv
  refine ⟨u,fun A ha i => hc i A (fun ε he => ?_)⟩
  obtain ⟨B,hB,hi,h⟩ := nearly_full 𝒱 h₀ u i (half_pos he)
  refine ⟨B,hi,?_⟩
  have h₁ : common Pr u (fun x => A x ∪ B x) := fun n => hu _ A B (ha n) (hB n)
  filter_upwards [h,hb _ h₁ _ (half_pos he)] with x hx hy
  linarith only [hx,hy]


end
end Linnik2.Cubes.Full.Half

end

/- MangoJoin -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {Pr : ι → Selection → Prop} {u : ℕ → ι}

def CanRead (𝒱 : Ultrafilter Sample) (k : ℕ) (U : FieldAt) :=
  ∀ ε : ℝ, 0 < ε → ∃ F, StableBound 𝒱 k F ∧ WheelClose 𝒱 F U ε

lemma Separates.join (hu : CanRead 𝒱 k U) (hp : PrimeControl 𝒱 k C) (hC : 0 < C)
    (hs : Separates 𝒱 k C S U) (ht : Separates 𝒱 k C T U) :
    Separates 𝒱 k C (fun x => S x ∪ T x) U := by
  refine separates_of_small hp hC ?_
  intro δ hδ
  obtain ⟨F,hF,hf⟩ := hu _ (half_pos hδ)
  exact ⟨_,hF,hf.mono (half_le_self hδ.le),
    ((hs.union ht) hF hf _ hδ).mono fun _ hx => hx.trans_eq (by ring)⟩

lemma Separates.empty (hu : CanRead 𝒱 k U) (hp : PrimeControl 𝒱 k C) (hC : 0 < C) :
    Separates 𝒱 k C (fun _ => ∅) U := by
  refine separates_of_small hp hC ?_
  intro δ hδ
  obtain ⟨F,hF,hf⟩ := hu δ hδ
  refine ⟨_,hF,hf,Eventually.of_forall fun _ => ?_⟩
  simpa [restrSq,Ink.mask] using (show 0 ≤ 4*C*δ+δ by positivity)

lemma Separates.closure (hv : (𝒱 : Filter Sample) ≤ o.models)
    (ha : Approached 𝒱 S (fun A => Separates 𝒱 k C A U)) :
    Separates 𝒱 k C S U := by
  intro F B hF hf ε he
  obtain ⟨D,hD,hd⟩ := hF.bounded hv
  obtain ⟨T,hT,ht⟩ := ha _ (div_pos (half_pos he) (pow_pos hD 2))
  unfold BoundedAt at hd
  filter_upwards [hT hF hf _ (half_pos he),ht,hd] with x hx hy hz
  exact (restr_extend S T x hz).trans
    ((add_le_add hx (mul_le_mul_of_nonneg_right hy (sq_nonneg _))).trans_eq
      (by rw [div_mul_cancel₀ _ (by positivity)];ring))

theorem countable_separation [Nonempty ι] (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hp : PrimeControl 𝒱 k C) (hC : 0 < C)
    (W : ι → FieldAt) (hw : ∀ i, CanRead 𝒱 k (W i)) :
    ∃ u : ℕ → ι, ∀ A, (∀ n, Separates 𝒱 k C A (W (u n))) → ∀ i, Separates 𝒱 k C A (W i) :=
  countable_reduction (Pr:=fun i A => Separates 𝒱 k C A (W i)) hv
    (fun i => Separates.empty (hw i) hp hC)
    (fun i _ _ => Separates.join (hw i) hp hC)
    (fun _ _ => Separates.closure hv)


end
end Linnik2.Cubes.Full.Half

end

/- MangoPartition -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι κ : Type} [Nonempty ι] [Nonempty κ]
variable {𝒰 : ι → FieldAt} {𝒲 : κ → FieldAt}

/-- There is no cardinality restriction on either family of tests. -/
theorem unrestricted_partition (hm : ∀ i j, Mutual 𝒱 k (𝒰 i) (𝒲 j))
    (hp : PrimeControl 𝒱 k C) (hC : 0 < C) (hv : (𝒱 : Filter Sample) ≤ o.models) :
    ∃ A : Selection, (∀ i, Separates 𝒱 k C A (𝒰 i)) ∧
      ∀ j, Separates 𝒱 k C (outside A) (𝒲 j) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨j₀⟩ := (inferInstance : Nonempty κ)
  have h₁ (i) : CanRead 𝒱 k (𝒰 i) := by
    intro ε he
    obtain ⟨F,_,hF,_,hf,_⟩ := hm i j₀ ε he
    exact ⟨_,hF,hf⟩
  have h₂ (j) : CanRead 𝒱 k (𝒲 j) := by
    intro ε he
    obtain ⟨_,G,_,hG,_,hg,_⟩ := hm i₀ j ε he
    exact ⟨_,hG,hg⟩
  obtain ⟨u,hu⟩ := countable_separation hv hp hC 𝒰 h₁
  obtain ⟨v,hv'⟩ := countable_separation hv hp hC 𝒲 h₂
  obtain ⟨A,ha⟩ := universal_partition (𝒰:=fun n => 𝒰 (u n)) (𝒲:=fun n => 𝒲 (v n))
    (fun i j => hm (u i) (v j)) hp hC hv
  exact ⟨A,hu A fun _ => (ha _).1,hv' (outside A) fun _ => (ha _).2⟩


end
end Linnik2.Cubes.Full.Half

end

/- PapayaNear -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {α₀ : Origin} {a c : ℕ} {Z Z' : FieldAt}

theorem Represents.slice_near_unturned (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (he : 0 < ε) :
    ∃ F, StableBound 𝒱 (k+1) F ∧ WheelClose 𝒱 F (sliceAt d h Z U) ε := by
  let := hZ.trains_neBot hv hk
  obtain ⟨W,hW,hq⟩ := ((trained ..).and
    (hZ.direct_fixed hv hk hU hd hh zero_lt_one zero_lt_one he)).exists
  obtain ⟨q,hr⟩ := hq.exists
  refine ⟨_,hW.fixed_stable hv hd q h,CloseWeighted.plain ?_ hv⟩
  exact (eventually_ge_atTop q).mono hr

theorem Represents.slice_near_turn (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (ha : 0 < a) (hc : 0 < c) (α : Origin)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (he : 0 < ε) :
    ∃ F, StableBound 𝒱 (k+1) F ∧
      CloseWeighted 𝒱 F (opposite α (sliceAt d h Z U)) a c ε := by
  let := hZ.trains_neBot hv hk
  obtain ⟨W,hW,hq⟩ := ((trained ..).and (hZ.return_fixed hv hk hU hd hh ha hc he)).exists
  obtain ⟨q,hr⟩ := hq.exists
  refine ⟨opposite α (fixedTrace q d h W),(hW.fixed_stable hv hd q h).reflect α,?_⟩
  filter_upwards [eventually_ge_atTop q] with m hm
  intro i
  filter_upwards [hr m hm i] with x hx
  rw [opposite,opposite,wsize_turn]
  exact hx _


theorem Profile.sliced_fixed (Z Z' : FieldAt) (hU : Profile o₀ d h U) (hV : Profile o₀ a c V)
    (hd : 0 < d) (hh : 0 < h)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hf : Fades o₀ (overlap U (opposite α₀ V)))
    (hF : WheelClose 𝒱 F (sliceAt d h Z U) δ)
    (hG : CloseWeighted 𝒱 G (opposite α₀ (sliceAt a c Z' V)) d h L)
    (hA : 0 < A) (hB : 0 < B) (hb : BoundedAt 𝒱 F A) (hc : BoundedAt 𝒱 G B) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱,
      wsize (wheelRaw m x.modulus) (F x*G x) ≤ 2*B^2*δ + 50*L + ε := by
  filter_upwards [hF,hG] with m hm hn
  have hD := zero_lt_one.trans_le (residue_ge m.factorial)
  obtain ⟨r,hr,h₀⟩ := pair_parameters hA hB hD he
  obtain ⟨i,hi⟩ := (o₀.ground_approx hd hh hr).exists
  filter_upwards [hm,hn i,hb,hc,hi.filter_mono hv,(hf r hr).filter_mono hv] with
    x hx hx' hu hg hw hz
  have H := mixed_mean (u:=sliceAt d h Z U x) (v:=opposite α₀ (sliceAt a c Z' V) x)
    (u₀:=U x) (v₀:=opposite α₀ V x) m (terrain_nn i x.modulus d h)
    (fun y => (hU.slice_range Z x y).1) (fun y => (hV.slice_range Z' x (α₀ x-y)).1)
    (fun y => (hU.slice_range Z x y).2.trans (min_le_left ..))
    (fun y => (hV.slice_range Z' x (α₀ x-y)).2.trans (min_le_left ..))
    (fun y => (hU.slice_range Z x y).2.trans (level_five U d h x y)) hu hg
  refine H.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
    (mul_le_mul_of_nonneg_left hx' (by norm_num))) (le_trans ?_ h₀))
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity))
    ((le_abs_self _).trans hz)) (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- PapayaMutual -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η} {α₀ : Origin} {a c : ℕ} {Z Z' : FieldAt}

theorem Profile.sliced_mutual (hZ : Represents 𝒱 (k+1) (portion S) Z)
    (hZ' : Represents 𝒱 (k+1) (portion T) Z')
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hU : Profile o₀ d h U) (hV : Profile o₀ a c V)
    (hd : 0 < d) (hh : 0 < h) (ha : 0 < a) (hc : 0 < c)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hf : Fades o₀ (overlap U (opposite α₀ V)))
    (hC : 0 < C) (hp : PrimeControl 𝒱 (k+1) C) :
    Mutual 𝒱 (k+1) (sliceAt d h Z U) (opposite α₀ (sliceAt a c Z' V)) := by
  intro ε he
  obtain ⟨L,hL,hl,hm⟩ := mutual_cost hC he
  obtain ⟨G,hG,hG'⟩ := hZ'.slice_near_turn hk hV ha hc hd hh α₀ hv hL
  obtain ⟨B,hB,hb⟩ := hG.bounded hv
  obtain ⟨δ,hδ,ht,h₀⟩ := hm B hB
  obtain ⟨F,hF,hF'⟩ := hZ.slice_near_unturned hk hU hd hh hv hδ
  obtain ⟨A,hA,hA'⟩ := hF.bounded hv
  refine ⟨F,G,hF,hG,hF'.mono ht,(hG'.unweight hd hv).mono hl,?_⟩
  have hw := hU.sliced_fixed Z Z' hV hd hh hv hf hF' hG' hA hB hA' hb hL
  exact ((hp.product hF hG).apply hC hw hL).mono fun _ hx => hx.trans h₀


end
end Linnik2.Cubes.Full.Half

end

/- PapayaCross -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {a : ℕ} {Z : ℕ → Screen} {M : Bundle}

def RepresentsAll (𝒱 : Ultrafilter Sample) (k : ℕ) (M : Bundle) :=
  ∀ S : Selection, Represents 𝒱 k (portion S) (M S)

abbrev oneSlice (Z : ℕ → Screen) (M : Bundle) (S : Selection) (d b : ℕ) :=
  sliceAt d (2^b) (M S) (Z d d (2^b))

abbrev twoSlice (Z : ℕ → Screen) (M : Bundle) (S : Selection) (d u v : ℕ) :=
  sliceAt d (2^(u+1)+2^v) (M S) (Z d d (2^(u+1)+2^v))

lemma ManyMisses.sliced_cross (hz : ManyMisses o Z) (hv : RefinesAll o 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < t+1)
    (hM : RepresentsAll 𝒱 (t+1) M) (S T : Selection)
    (hC : 0 < C) (hp : PrimeControl 𝒱 (t+1) C)
    (hd : 0 < d) (ha : 0 < a) (b u v : ℕ) :
    Mutual 𝒱 (t+1) (oneSlice Z M S d b) (opposite aim (twoSlice Z M T a u v)) := by
  let j := max d a
  have hj : 1 ≤ j := hd.trans_le (le_max_left ..)
  have h₁ := Missing.raise_forms (hz d) hd (le_max_left d a) (show 0 < 2^b by positivity)
  have h₂ := Missing.raise_forms (hz a) ha (le_max_right d a)
    (show 0 < 2^(u+1)+2^v by positivity)
  apply h₁.sliced_mutual (hM S) (hM T) hk h₂ hd (by positivity) ha (by positivity) (hv j) _ hC hp
  have hf := ((hz 1).pairs 1 one_pos le_rfl (u+1) (Nat.succ_pos _) v b).raise hj
  exact hf.mirror.refine_both (Missing.raise_forms (hz 1) one_pos hj (by positivity))
    h₁ (by positivity) hd (Missing.raise_forms (hz 1) one_pos hj (by positivity)) h₂ ha
    (by positivity)

lemma ManyMisses.sliced_reverse (hz : ManyMisses o Z) (hv : RefinesAll o 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < t+1)
    (hM : RepresentsAll 𝒱 (t+1) M) (S T : Selection)
    (hC : 0 < C) (hp : PrimeControl 𝒱 (t+1) C)
    (hd : 0 < d) (ha : 0 < a) (b u v : ℕ) :
    Mutual 𝒱 (t+1) (twoSlice Z M T a u v) (opposite aim (oneSlice Z M S d b)) := by
  let j := max d a
  have hj : 1 ≤ j := hd.trans_le (le_max_left ..)
  have h₁ := Missing.raise_forms (hz d) hd (le_max_left d a) (show 0 < 2^b by positivity)
  have h₂ := Missing.raise_forms (hz a) ha (le_max_right d a)
    (show 0 < 2^(u+1)+2^v by positivity)
  apply h₂.sliced_mutual (hM T) (hM S) hk h₁ ha (by positivity) hd (by positivity) (hv j) _ hC hp
  have hf := ((hz 1).pairs 1 one_pos le_rfl (u+1) (Nat.succ_pos _) v b).raise hj
  exact hf.refine_both (Missing.raise_forms (hz 1) one_pos hj (by positivity))
    h₂ (by positivity) ha (Missing.raise_forms (hz 1) one_pos hj (by positivity)) h₁ hd
    (by positivity)


end
end Linnik2.Cubes.Full.Half

end

/- PapayaDivide -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {a : ℕ} {Z : ℕ → Screen} {M : Bundle}

structure SplitAll (𝒱 : Ultrafilter Sample) (k : ℕ) (Z : ℕ → Screen)
    (M : Bundle) (C : ℝ) (A B : Selection) : Prop where
  left : ∀ S d, 0 < d → ∀ b, Separates 𝒱 k C A (oneSlice Z M S d b)
  right : ∀ T d, 0 < d → ∀ u v, Separates 𝒱 k C (outside A)
    (opposite aim (twoSlice Z M T d u v))
  first : ∀ T d, 0 < d → ∀ u v, Separates 𝒱 k C B (twoSlice Z M T d u v)
  last : ∀ S d, 0 < d → ∀ b, Separates 𝒱 k C (outside B)
    (opposite aim (oneSlice Z M S d b))

theorem ManyMisses.divide_all (hz : ManyMisses o Z) (hv : RefinesAll o 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < t+1)
    (hM : RepresentsAll 𝒱 (t+1) M) (hC : 0 < C) (hp : PrimeControl 𝒱 (t+1) C) :
    ∃ A B, SplitAll 𝒱 (t+1) Z M C A B := by
  let 𝒳 := fun i : Selection × ℕ × ℕ => oneSlice Z M i.1 (i.2.1+1) i.2.2
  let 𝒴 := fun i : Selection × ℕ × ℕ × ℕ => twoSlice Z M i.1 (i.2.1+1) i.2.2.1 i.2.2.2
  obtain ⟨A,hA,hA'⟩ := unrestricted_partition
    (𝒰:=𝒳) (𝒲:=fun i => opposite aim (𝒴 i))
    (fun i j => hz.sliced_cross hv hk hM i.1 j.1 hC hp (Nat.succ_pos _) (Nat.succ_pos _)
      i.2.2 j.2.2.1 j.2.2.2) hp hC (hv 1)
  obtain ⟨B,hB,hB'⟩ := unrestricted_partition
    (𝒰:=𝒴) (𝒲:=fun i => opposite aim (𝒳 i))
    (fun i j => hz.sliced_reverse hv hk hM j.1 i.1 hC hp (Nat.succ_pos _) (Nat.succ_pos _)
      j.2.2 i.2.2.1 i.2.2.2) hp hC (hv 1)
  refine ⟨A,B,?_,?_,?_,?_⟩
  · rintro S (_|d) hd b
    · exact (lt_irrefl _ hd).elim
    exact hA (S,d,b)
  · rintro S (_|d) hd u v
    · exact (lt_irrefl _ hd).elim
    exact hA' (S,d,u,v)
  · rintro S (_|d) hd u v
    · exact (lt_irrefl _ hd).elim
    exact hB (S,d,u,v)
  rintro S (_|d) hd b
  · exact (lt_irrefl _ hd).elim
  exact hB' (S,d,b)


end
end Linnik2.Cubes.Full.Half

end

/- PapayaParts -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {Z : ℕ → Screen} {M : Bundle}

structure AllParts (𝒱 : Ultrafilter Sample) (k : ℕ) (Z : ℕ → Screen) (M : Bundle)
    (C : ℝ) (S T : Selection) : Prop where
  apart : Apart S T
  cost : 0 < C
  front : ∀ I d, 0 < d → ∀ u v, Separates 𝒱 k C S (twoSlice Z M I d u v)
  back : ∀ I d, 0 < d → ∀ u v,
    Separates 𝒱 k C T (opposite aim (twoSlice Z M I d u v))
  front_one : ∀ I d, 0 < d → ∀ b, Separates 𝒱 k C (outside T) (oneSlice Z M I d b)
  back_one : ∀ I d, 0 < d → ∀ b,
    Separates 𝒱 k (2*C) (outside S) (opposite aim (oneSlice Z M I d (b+2)))

theorem ManyMisses.all_parts (hz : ManyMisses o Z) (hv : RefinesAll o 𝒱)
    (hk : 2*exponent (Vertex (Bool × Unit)) < t+1)
    (hk' : 2*exponent (Vertex (Bool × (Bool × Unit))) < t+1)
    (hM : RepresentsAll 𝒱 (t+1) M) :
    ∃ C S T, AllParts 𝒱 (t+1) Z M C S T := by
  obtain ⟨C,hC,hp⟩ := prime_control_exists (hv 1) hk hk'
  obtain ⟨A,B,h⟩ := hz.divide_all hv hk hM hC hp
  refine ⟨C,fun x => A x ∩ B x,outside A,?_,hC,?_,h.right,?_,?_⟩
  · exact fun x => Set.disjoint_left.mpr fun _ h₁ h₂ => h₂ h₁.1
  · exact fun I d hd u v => Separates.restrict (h.first I d hd u v) fun _ =>
      Set.inter_subset_right
  · exact fun I d hd b => Separates.restrict (h.left I d hd b) fun x => by simp [outside]
  intro I d hd b
  have h₁ : Separates 𝒱 (t+1) C (outside A) (opposite aim (oneSlice Z M I d (b+2))) := by
    unfold oneSlice
    rw [show (2:ℕ)^(b+2) = 2^(b+1)+2^(b+1) by rw [pow_succ,mul_two] ]
    exact h.right I d hd b (b+1)
  intro F D hF hg
  exact Separates.restrict (T:=outside (fun x => A x ∩ B x)) (Separates.union h₁ (h.last I d hd (b+2)))
    (fun x => by simp [outside]) hF hg


end
end Linnik2.Cubes.Full.Half

end

/- GuavaNear -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}

lemma ModelsPart.slice_direct (hp : ModelsPart 𝒱 ℱ (k+1) T Z L₁)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h) :
    FixedNear 𝒱 ℱ (traced L₁ d h) (sliceAt d h Z U) := by
  intro ε he
  filter_upwards [(hp.tends s).eventually
    (hp.rep.direct_fixed hv hk hU hd hh zero_lt_one zero_lt_one he)] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq q le_rfl 0,(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span zero_lt_one).filter_mono hv] with x hx hs h₀
  let : NeZero (span 1 x.modulus) := ⟨h₀.ne'⟩
  exact (unit_size ((wheel_chain hs).trans (dvd_mul_right _ x.period)) _).trans hx

lemma ModelsPart.slice_reflected (hp : ModelsPart 𝒱 ℱ (k+1) T Z L₁)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (α : Origin) :
    FixedNear 𝒱 ℱ (fun i q => opposite α (traced L₁ d h i q)) (opposite α (sliceAt d h Z U)) := by
  intro ε he
  filter_upwards [(hp.tends s).eventually
    (hp.rep.return_fixed hv hk hU hd hh zero_lt_one zero_lt_one he)] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq q le_rfl 0,(o₀.tends.eventually_ge_atTop q).filter_mono hv,
    (o₀.span zero_lt_one).filter_mono hv] with x hx hs h₀
  let : NeZero (span 1 x.modulus) := ⟨h₀.ne'⟩
  have h₁ := hx (α x)
  rw [←wsize_turn] at h₁
  exact (unit_size ((wheel_chain hs).trans (dvd_mul_right _ x.period)) _).trans h₁


end
end Linnik2.Cubes.Full.Half

end

/- GuavaMasked -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}

variable [NeBot ℱ]

lemma ModelsPart.slice_direct_masked (hp : ModelsPart 𝒱 ℱ (k+1) T Z L₁)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hV : Represents 𝒱 (k+1) (portion S) V) (hl : Along 𝒱 ℱ (k+1) L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (hs : Separates 𝒱 (k+1) C S (sliceAt d h Z U)) :
    MaskedSilent 𝒱 ℱ L₂ (traced L₁ d h) := by
  intro q w _ l hw
  exact (hp.slice_direct hk hv hU hd hh).silent (hl.dye_mul hv l hw) hv (Nat.succ_pos _)
      (hV.masked_invisible hv l hw (fun _ he => hp.rep.slice_near_unturned hk hU hd hh hv he) hs)

lemma ModelsPart.slice_mirror_masked (hp : ModelsPart 𝒱 ℱ (k+1) T Z L₁)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hV : Represents 𝒱 (k+1) (portion S) V) (hl : Along 𝒱 ℱ (k+1) L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hU : Profile o₀ d h U) (hd : 0 < d) (hh : 0 < h)
    (hs : Separates 𝒱 (k+1) C S (opposite aim (sliceAt d h Z U))) :
    MaskedSilent 𝒱 ℱ L₂ (reflectedTrace L₁ d h) := by
  intro q w _ l hw
  refine (hp.slice_reflected hk hv hU hd hh aim).silent (hl.dye_mul hv l hw) hv (Nat.succ_pos _) ?_
  refine hV.masked_invisible hv l hw ?_ hs
  intro ε he
  obtain ⟨G,hG,hg⟩ := hp.rep.slice_near_turn hk hU hd hh zero_lt_one zero_lt_one aim hv he
  exact ⟨_,hG,hg.plain hv⟩

structure AllZeros (𝒱 : Ultrafilter Sample) (ℱ : Filter ι) (L₁ L₂ L₃ L₄ : ι → FieldAt) :
    Prop where
  front : ∀ d, 0 < d → ∀ u v,
    MaskedSilent 𝒱 ℱ (fields L₂) (traced L₄ d (2^(u+1)+2^v))
  back : ∀ d, 0 < d → ∀ u v,
    MaskedSilent 𝒱 ℱ (fields L₃) (reflectedTrace L₄ d (2^(u+1)+2^v))
  front_one : ∀ d, 0 < d → ∀ b,
    MaskedSilent 𝒱 ℱ (fun i => fields L₁ i - fields L₃ i) (traced L₄ d (2^b))
  back_one : ∀ d, 0 < d → ∀ b,
    MaskedSilent 𝒱 ℱ (fun i => fields L₁ i - fields L₂ i) (reflectedTrace L₄ d (2^(b+2)))


end
end Linnik2.Cubes.Full.Half

end

/- GuavaResult -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]
variable {M : Bundle} {L₄ : ι → FieldAt}

theorem AllParts.masked_zeros (hP : AllParts 𝒱 (k+1) 𝒵 M C S T)
    (hv : RefinesAll o₀ 𝒱) (hz : ManyMisses o₀ 𝒵)
    (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hp : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (I : Selection) (hI : ModelsPart 𝒱 ℱ (k+1) I (M I) L₄)
    (hS : ModelsPart 𝒱 ℱ (k+1) S U L₂) (hT : ModelsPart 𝒱 ℱ (k+1) T V L₃) :
    AllZeros 𝒱 ℱ L₁ L₂ L₃ L₄ := by
  have h := hp.along (hv s)
  have hs := hS.along (hv s)
  have ht := hT.along (hv s)
  have hs' := hS.rep.other (hv s) hk
  have ht' := hT.rep.other (hv s) hk
  constructor
  · intro d hd u v
    have hh : 0 < 2^(u+1)+2^v := by positivity
    exact hI.slice_direct_masked hk hS.rep hs (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.front I d hd u v)
  · intro d hd u v
    have hh : 0 < 2^(u+1)+2^v := by positivity
    exact hI.slice_mirror_masked hk hT.rep ht (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.back I d hd u v)
  · intro d hd b
    have hh : 0 < 2^b := by positivity
    exact hI.slice_direct_masked hk ht' (h.sub ht) (hv d) ((hz d).forms d hd le_rfl _ hh)
      hd hh (hP.front_one I d hd b)
  intro d hd b
  have hh : 0 < 2^(b+2) := by positivity
  exact hI.slice_mirror_masked hk hs' (h.sub hs) (hv d) ((hz d).forms d hd le_rfl _ hh)
    hd hh (hP.back_one I d hd b)


end
end Linnik2.Cubes.Full.Half

end

/- GuavaCase -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

structure Failure (s k : ℕ) (η : ℝ) where
  run : Run s (k+1) neutral η
  depth₂ : 2*exponent (Vertex (Bool × Unit)) < k+1
  depth₃ : 2*exponent (Vertex (Bool × (Bool × Unit))) < k+1
  𝒱 : Ultrafilter Sample
  Z : ℕ → Screen
  models : RefinesAll run 𝒱
  misses : ManyMisses run Z
  M : Bundle
  ℱ : Filter Bundle
  proper : NeBot ℱ
  all_eq : M entire = totalDensity
  reads : ∀ S, ModelsPart 𝒱 ℱ (k+1) S (M S) (bundleAt S)
  C : ℝ
  S : Selection
  T : Selection
  parts : AllParts 𝒱 (k+1) Z M C S T

lemma Failure.total (c : Failure s k η) :
    ModelsPart c.𝒱 c.ℱ (k+1) entire totalDensity (bundleAt entire) :=
  c.all_eq ▸ c.reads entire

theorem Failure.zeros (c : Failure s k η) (I : Selection) :
    AllZeros c.𝒱 c.ℱ (bundleAt entire) (bundleAt c.S) (bundleAt c.T) (bundleAt I) := by
  let := c.proper
  exact c.parts.masked_zeros c.models c.misses c.depth₂ c.total I (c.reads I)
    (c.reads c.S) (c.reads c.T)

theorem failure_of_neg (hn : ¬Frozen.LinnikThreeCarryShortPrimeFirstMoment)
    (s k : ℕ) (hk : 16384 < k+1) (he : 0 < η) (ht : η ≤ 0.7)
    (h₂ : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (h₃ : 2*exponent (Vertex (Bool × (Bool × Unit))) < k+1) :
    Nonempty (Failure s k η) := by
  change ¬Rich d₃ at hn
  obtain ⟨U,hU,hp⟩ := choose_poor hn
  let o : Run s (k+1) neutral η := ⟨U,hU,one_dvd _,hk,he,ht⟩
  obtain ⟨𝒱,h⟩ := o.atLevel_filter
  have hv : RefinesAll o 𝒱 := h
  choose Z hz using fun i => missing (o:=o.atLevel i) hp
  have hm : ManyMisses o Z := hz
  obtain ⟨M,ℱ,hℱ,ha,hM⟩ := hv.represent h₂
  obtain ⟨C,S,T,hp⟩ := hm.all_parts hv h₂ h₃ (M:=M) (fun I => (hM I).rep)
  exact ⟨⟨o,h₂,h₃,𝒱,Z,hv,hm,M,ℱ,hℱ,ha,hM,C,S,T,hp⟩⟩


end
end Linnik2.Cubes.Full.Half

end

/- LoquatMasks -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

structure Sheet (m : ℕ) (x : Sample) (c : x.Func) : Prop where
  small : c ∈ Cube x.Space 1
  period : Invariant (wheel m.factorial) c

theorem StableBound.sheets (hf : StableBound 𝒱 k F) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ c, Sheet m x c →
      |wsize (liveWeight x) (c*F x) - wsize (fixedWeight m x) (c*F x)| ≤ ε := by
  obtain ⟨r,D,hD,h⟩ := hf.exists
  have hr := Nat.factorial_pos r
  obtain ⟨δ,η,hδ,hd,hη,hδ'⟩ := strand_parameters hD zero_lt_one he
  filter_upwards [o.change_at (I:=Bool × Unit) hr hk hη,h] with m hm hu
  filter_upwards [hm.filter_mono hv,hu δ hδ,(o.span hr).filter_mono hv,
    (o.tends.eventually_ge_atTop m).filter_mono hv] with x hx hu' hv' hn
  obtain ⟨g,hg,hf'⟩ := hu'
  let : NeZero (span r.factorial x.modulus) := ⟨hv'.ne'⟩
  intro c hc
  have h₁ : signedBound Unit r.factorial k m D (c*g) := by
    simpa only [one_mul] using hg.cover zero_lt_one hc.small hc.period
  have h₂ : c*F x-c*g ∈ Cube x.Space δ := by
    rw [←mul_sub]
    simpa only [one_mul] using cube_mult hc.small hf'
  exact (mirror_change ((wheel_chain hn).trans (dvd_mul_right _ _)) (dvd_mul_right _ _)
    h₁ h₂ hx hη.le hd).trans hδ'


end
end Linnik2.Cubes.Full.Half

end

/- LoquatSize -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

lemma Sheet.contract {c : x.Func} (hc : Sheet m x c) (f : x.Func) :
    wsize (liveWeight x) (c*f) ≤ wsize (liveWeight x) f := by
  simpa only [one_pow,one_mul] using wsize_mult (live_nn x) hc.small f

theorem Along.sheets (ha : Along 𝒱 ℱ k L₁ U) (hv : (𝒱 : Filter Sample) ≤ o.models)
    (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ c, Sheet q x c →
      |wsize (fixedWeight q x) (c*L₁ i x) - wsize (liveWeight x) (c*U x)| ≤ ε := by
  obtain ⟨D,hD,hb⟩ := ha.lives.energy hv
  obtain ⟨δ,hδ,_,hd⟩ := tiny_continuous (f:=fun r => 2*Real.sqrt (D*r)+r)
    (by fun_prop) (by simp) (half_pos he)
  filter_upwards [ha.stable,ha.near _ hδ] with i hi hi'
  filter_upwards [hi.sheets hv hk (half_pos he)] with q hq
  filter_upwards [hq,hi',hb] with x hx hy hz
  intro c hc
  have ex := hx c hc
  have h₁ := (hc.contract _).trans hz
  have h₂ : wsize (liveWeight x) (c*U x-c*L₁ i x) ≤ δ := by
    rw [←mul_sub]
    exact (hc.contract _).trans hy
  rw [abs_sub_comm]
  refine (abs_sub_le _ (wsize (liveWeight x) (c*L₁ i x)) _).trans
    ((add_le_add ?_ ex).trans_eq (add_halves _))
  rw [wsize_taylor]
  have hh := weighted_cs (live_nn x) h₁ h₂
  have hn := wsize_nn (live_nn x) (c*U x-c*L₁ i x)
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh,h₂,hn,hd]


end
end Linnik2.Cubes.Full.Half

end

/- LoquatPair -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]



theorem Along.paired_sheets (ha : Along 𝒱 ℱ k L₁ U) (hb : Along 𝒱 ℱ k L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ c, Sheet q x c →
      |pair (fixedWeight q x * (c*L₁ i x)) (c*L₂ i x) - pair (liveWeight x * (c*U x)) (c*V x)| ≤ ε := by
  filter_upwards [(ha.add hb).sheets hv hk he,(ha.sub hb).sheets hv hk he] with i hi hj
  filter_upwards [hi,hj] with q hq hq'
  filter_upwards [hq,hq'] with x hx hy
  intro c hc
  have hx := hx c hc
  have hy := hy c hc
  simp only [Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,abs_le] at hx hy
  have h₁ := paired_square (fixedWeight q x) (c*L₁ i x) (c*L₂ i x)
  have h₂ := paired_square (liveWeight x) (c*U x) (c*V x)
  rw [abs_le]
  constructor <;> linarith only [hx,hy,h₁,h₂,he]


end
end Linnik2.Cubes.Full.Half

end

/- LoquatUnion -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

def arrayPaint (s : Finset (ZMod w)ˣ) (x : ZMod X) : ℝ :=
  ∑ l ∈ s, paint l x.val

lemma arrayPaint_values (s : Finset (ZMod w)ˣ) (x : ZMod X) :
    arrayPaint s x = 0 ∨ arrayPaint s x = 1 := by
  by_cases h : IsUnit ((x.val:ℤ):ZMod w)
  · have e (l : (ZMod w)ˣ) : ((x.val:ℤ):ZMod w) = ↑l ↔ l=h.unit :=
      ⟨fun a => Units.ext a.symm,by rintro rfl;rfl⟩
    unfold arrayPaint paint
    simp only [e,sum_ite_eq']
    split <;> simp
  have e (l : (ZMod w)ˣ) : ((x.val:ℤ):ZMod w) ≠ ↑l := fun p => h (p.symm ▸ l.isUnit)
  left
  unfold arrayPaint paint
  simp only [e,ite_false,sum_const_zero]

theorem arrayPaint_sheet (hw : w ∣ wheel m.factorial) (hx : wheel m.factorial ∣ x.modulus)
    (s : Finset (ZMod w)ˣ) : Sheet m x (arrayPaint s) := by
  constructor
  · refine cube.mpr fun y => ?_
    rcases arrayPaint_values s y with h|h <;> simp [h]
  apply inv_widen hw
  exact fun a b => sum_congr rfl (fun l _ => paint_inv l (hw.trans hx) a b)


end
end Linnik2.Cubes.Full.Half

end

/- LoquatBalance -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

def colorPair [NeZero X] (l : (ZMod w)ˣ) (z f g : ZMod X → ℝ) :=
  pair (color l * z * f) g

lemma arrayPaint_sum [NeZero X] (s : Finset (ZMod w)ˣ) (z f g : ZMod X → ℝ) :
    ∑ l ∈ s, colorPair l z f g =
      (w.totient:ℝ)*pair (z*(arrayPaint s*f)) (arrayPaint s*g) := by
  simp only [colorPair,Model.pair,←expect_sum_comm,mul_expect]
  refine expect_congr rfl fun y _ => ?_
  simp only [Pi.mul_apply,color,←sum_mul,←mul_sum]
  rw [←arrayPaint]
  rcases arrayPaint_values s y with h|h <;> rw [h] <;> ring

theorem abs_of_partial {I : Type} [Fintype I] (f : I → ℝ)
    (h : ∀ s : Finset I, |∑ i ∈ s, f i| ≤ A) :
    ∑ i, |f i| ≤ A + A := by
  let s := univ.filter fun i => 0 ≤ f i
  let t := univ.filter fun i => ¬0 ≤ f i
  have he : ∑ i, |f i| = (∑ i ∈ s, f i) - (∑ i ∈ t, f i) := by
    unfold s t
    rw [sum_filter,sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hr : 0 ≤ f i
    · simp [hr,abs_of_nonneg hr]
    simp [hr,abs_of_neg (lt_of_not_ge hr)]
  rw [he,sub_eq_add_neg]
  exact add_le_add (le_of_abs_le (h s)) ((neg_le_abs _).trans (h t))


end
end Linnik2.Cubes.Full.Half

end

/- LoquatLocal -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

theorem Along.local_sums (ha : Along 𝒱 ℱ k L₁ U) (hb : Along 𝒱 ℱ k L₂ V)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ (w : ℕ) [NeZero w], w ∣ wheel q.factorial →
      (∑ l : (ZMod w)ˣ, |colorPair l (fixedWeight q x) (L₁ i x) (L₂ i x) -
        colorPair l (liveWeight x) (U x) (V x)|) ≤ (w.totient:ℝ)*ε := by
  filter_upwards [ha.paired_sheets hb hv hk (half_pos he)] with i hi
  filter_upwards [hi] with q hq
  filter_upwards [hq,(o.tends.eventually_ge_atTop q).filter_mono hv] with x hx hn
  intro w _ hw
  have H : wheel q.factorial ∣ x.modulus := (wheel_chain hn).trans (dvd_mul_right _ _)
  rw [←add_halves ε,mul_add]
  refine abs_of_partial _ fun s => ?_
  rw [sum_sub_distrib,arrayPaint_sum,arrayPaint_sum,←mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hx _ (arrayPaint_sheet hw H s)) (Nat.cast_nonneg _)


end
end Linnik2.Cubes.Full.Half

end

/- LoquatMatrix -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

def linearField (a : I → ℝ) (v : I → ZMod X → ℝ) : ZMod X → ℝ :=
  fun x => ∑ i, a i*v i x

lemma color_form [NeZero X] (l : (ZMod w)ˣ) (z : ZMod X → ℝ)
    (a : I → ℝ) (v : I → ZMod X → ℝ) :
    wsize (color l * z) (linearField a v) =
      ∑ i, ∑ j, a i*a j * colorPair l z (v i) (v j) := by
  simp only [colorPair,Model.pair,wsize,linearField,mul_expect,←expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp only [sq,sum_mul,mul_sum,Pi.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def colorError [NeZero X] (l : (ZMod w)ˣ) (y z : ZMod X → ℝ)
    (u v : I → ZMod X → ℝ) : ℝ :=
  ∑ i, ∑ j, |colorPair l y (u i) (u j) - colorPair l z (v i) (v j)|

lemma linear_error [NeZero X] (l : (ZMod w)ˣ) (y z : ZMod X → ℝ)
    (u v : I → ZMod X → ℝ) (a : I → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    |wsize (color l * y) (linearField a u)-wsize (color l * z) (linearField a v)| ≤
      colorError l y z u v := by
  rw [color_form,color_form,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [←mul_sub,abs_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul (ha i) (ha j) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul _))


end
end Linnik2.Cubes.Full.Half

end

/- LoquatRow -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

def vectors (F G U V : FieldAt) : Fin 4 → FieldAt := ![F,G,U,V]

def rowOf (l : (ZMod w)ˣ) (S T : Selection) (α β γ : ℝ) (x : Sample) : Fin 4 → ℝ :=
  ![α,-(β*localShare l S x+γ*localShare l T x),β,γ]

lemma rowOf_bound (l : (ZMod w)ˣ) (S T : Selection) (x : Sample)
    (h : |α|+|β|+|γ| ≤ 1) : ∀ i, |rowOf l S T α β γ x i| ≤ 1 := by
  have h₁ := share01 l S x
  have h₂ := share01 l T x
  have hb := abs_nonneg β
  have hc := abs_nonneg γ
  have ha := abs_nonneg α
  intro i
  fin_cases i <;> norm_num [rowOf]
  · linarith
  · refine (abs_add_le ..).trans ?_
    rw [add_comm,abs_neg,abs_neg,abs_mul,abs_mul,abs_of_nonneg h₁.1,abs_of_nonneg h₂.1]
    exact (add_le_add (mul_le_of_le_one_right hb h₁.2) (mul_le_of_le_one_right hc h₂.2)).trans
      (by linarith)
  · linarith
  linarith


end
end Linnik2.Cubes.Full.Half

end

/- LoquatSum -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]
variable {R₁ : I → ι → FieldAt} {R₂ : I → FieldAt}

lemma sum_color_error [NeZero X] [NeZero w] (y z : ZMod X → ℝ)
    (u v : I → ZMod X → ℝ) (h : ∀ i j,
      (∑ l : (ZMod w)ˣ, |colorPair l y (u i) (u j) - colorPair l z (v i) (v j)|) ≤
      D) : (∑ l : (ZMod w)ˣ, colorError l y z u v) ≤
        Fintype.card I * (Fintype.card I * D) := by
  unfold colorError
  rw [sum_comm]
  refine le_trans (b:=∑ _ : I, Fintype.card I * D) (sum_le_sum fun i _ => ?_) (le_of_eq ?_)
  · rw [sum_comm]
    exact (sum_le_sum (fun j _ => h i j)).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem matrix_convergence [Nonempty I] (ha : ∀ j, Along 𝒱 ℱ k (R₁ j) (R₂ j))
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ᶠ x in 𝒱, ∀ (w : ℕ) [NeZero w], w ∣ wheel q.factorial →
      (∑ l : (ZMod w)ˣ, colorError l (fixedWeight q x) (liveWeight x)
        (fun j => R₁ j i x) (fun j => R₂ j x)) ≤ (w.totient:ℝ)*ε := by
  have h : 0 < (Fintype.card I:ℝ) := by positivity
  have hh (b : I × I) := (ha b.1).local_sums (ha b.2) hv hk (div_pos (div_pos he h) h)
  filter_upwards [eventually_all.mpr hh] with i hi
  filter_upwards [eventually_all.mpr hi] with q hq
  filter_upwards [eventually_all.mpr hq] with x hx
  intro w _ hw
  refine (sum_color_error (w:=w) (fixedWeight q x) (liveWeight x)
    (fun j => R₁ j i x) (fun j => R₂ j x) (fun j t => hx (j,t) w hw)).trans_eq ?_
  field_simp


end
end Linnik2.Cubes.Full.Half

end

/- LoquatForms -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

def fixedRows (L₁ L₂ L₃ : ι → FieldAt) (j : Fin 4) (i : ι) : FieldAt :=
  vectors (L₁ i) (fields L₁ i) (fields L₂ i) (fields L₃ i) j

def liveRows (U V : FieldAt) := vectors totalResidue totalDensity U V

omit [NeBot ℱ] in
lemma read_rows (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hS : ModelsPart 𝒱 ℱ (k+1) S U L₂) (hT : ModelsPart 𝒱 ℱ (k+1) T V L₃)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) :
    ∀ j, Along 𝒱 ℱ (k+1) (fixedRows L₁ L₂ L₃ j) (liveRows U V j) := by
  intro j
  fin_cases j
  · exact h.offset hv
  · exact h.along hv
  · exact hS.along hv
  exact hT.along hv

lemma fixed_formula (l : (ZMod w)ˣ) (S T : Selection) (α β γ : ℝ)
    (L₁ L₂ L₃ : ι → FieldAt) (i : ι) (x : Sample) :
    fixedTri l S T α β γ L₁ L₂ L₃ i x =
      linearField (rowOf l S T α β γ x) (fun j => fixedRows L₁ L₂ L₃ j i x) := by
  funext y
  simp [fixedTri,fixedMix,multAt,linearField,rowOf,fixedRows,vectors,Fin.sum_univ_succ]
  ring

lemma live_formula (l : (ZMod w)ˣ) (S T : Selection) (α β γ : ℝ)
    (U V : FieldAt) (x : Sample) :
    triField l S T α β γ U V x =
      linearField (rowOf l S T α β γ x) (fun j => liveRows U V j x) := by
  funext y
  simp [triField,mixAt,multAt,linearField,rowOf,liveRows,vectors,Fin.sum_univ_succ]
  ring


end
end Linnik2.Cubes.Full.Half

end

/- MelonCompact -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {Ω : Type} {𝒲 : Ultrafilter Ω} {Q : Ω → ℝ → ℝ → ℝ → ℝ}

lemma ultra_subseq {f : Ω → ℝ} (h : ∀ᶠ x in 𝒲, A ≤ f x ∧ f x ≤ B) :
    ∃ t, Tendsto f 𝒲 (𝓝 t) := by
  have hh : (𝒲.map f : Filter ℝ) ≤ 𝓟 (Set.Icc A B) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact h
  obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hh
  rw [Ultrafilter.coe_map] at ht
  exact ⟨t,ht⟩

def WeakUpper (𝒲 : Ultrafilter Ω) (Q : Ω → ℝ → ℝ → ℝ → ℝ) :=
  ∀ a b c ε : ℝ, 0 < ε → ∀ᶠ x in 𝒲, Q x a b c ≤ ε

def PointBound (𝒲 : Ultrafilter Ω) (Q : Ω → ℝ → ℝ → ℝ → ℝ) :=
  ∀ a b c : ℝ, ∃ C : ℝ, ∀ᶠ x in 𝒲, C ≤ Q x a b c

lemma WeakUpper.limit (h : WeakUpper 𝒲 Q) (hl : PointBound 𝒲 Q) (a b c : ℝ) :
    ∃ t, Tendsto (fun x => Q x a b c) 𝒲 (𝓝 t) := by
  obtain ⟨C,hC⟩ := hl a b c
  exact ultra_subseq (hC.and (h a b c 1 zero_lt_one))

def expandThree (a b c x y z p q r : ℝ) :=
  a^2*x+b^2*y+c^2*z+a*b*(p-x-y)+a*c*(q-x-z)+b*c*(r-y-z)

def QuadraticThree (Q : Ω → ℝ → ℝ → ℝ → ℝ) :=
  ∀ x a b c, Q x a b c = expandThree a b c (Q x 1 0 0) (Q x 0 1 0) (Q x 0 0 1)
    (Q x 1 1 0) (Q x 1 0 1) (Q x 0 1 1)


end
end Linnik2.Cubes.Full.Half

end

/- MelonVary -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {Ω : Type} {𝒲 : Ultrafilter Ω} {Q : Ω → ℝ → ℝ → ℝ → ℝ}

lemma expand_tendsto {f g h u v w a b c : Ω → ℝ} {a₀ b₀ c₀ u₀ v₀ w₀ f₀ g₀ h₀ : ℝ}
    (ha : Tendsto a 𝒲 (𝓝 a₀)) (hb : Tendsto b 𝒲 (𝓝 b₀)) (hc : Tendsto c 𝒲 (𝓝 c₀))
    (hf : Tendsto f 𝒲 (𝓝 f₀)) (hg : Tendsto g 𝒲 (𝓝 g₀)) (hh : Tendsto h 𝒲 (𝓝 h₀))
    (hu : Tendsto u 𝒲 (𝓝 u₀)) (hv : Tendsto v 𝒲 (𝓝 v₀)) (hw : Tendsto w 𝒲 (𝓝 w₀)) :
    Tendsto (fun x => expandThree (a x) (b x) (c x) (f x) (g x) (h x) (u x) (v x) (w x))
      𝒲 (𝓝 (expandThree a₀ b₀ c₀ f₀ g₀ h₀ u₀ v₀ w₀)) :=
  (((((((ha.pow 2).mul hf).add ((hb.pow 2).mul hg)).add ((hc.pow 2).mul hh)).add
    ((ha.mul hb).mul ((hu.sub hf).sub hg))).add ((ha.mul hc).mul ((hv.sub hf).sub hh))).add
    ((hb.mul hc).mul ((hw.sub hg).sub hh)))

lemma WeakUpper.vary (h : WeakUpper 𝒲 Q) (hl : PointBound 𝒲 Q)
    (hq : QuadraticThree Q) {a b c : Ω → ℝ} {a₀ b₀ c₀ : ℝ}
    (ha : Tendsto a 𝒲 (𝓝 a₀)) (hb : Tendsto b 𝒲 (𝓝 b₀)) (hc : Tendsto c 𝒲 (𝓝 c₀))
    (he : 0 < ε) : ∀ᶠ x in 𝒲, Q x (a x) (b x) (c x) ≤ ε := by
  obtain ⟨f,hf⟩ := h.limit hl 1 0 0
  obtain ⟨g,hg⟩ := h.limit hl 0 1 0
  obtain ⟨z,hz⟩ := h.limit hl 0 0 1
  obtain ⟨u,hu⟩ := h.limit hl 1 1 0
  obtain ⟨v,hv⟩ := h.limit hl 1 0 1
  obtain ⟨w,hw⟩ := h.limit hl 0 1 1
  have h₁ := expand_tendsto ha hb hc hf hg hz hu hv hw
  have h₂ := expand_tendsto (a:=fun _ => a₀) (b:=fun _ => b₀) (c:=fun _ => c₀)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hf hg hz hu hv hw
  have ht := h₁.sub h₂
  rw [sub_self] at ht
  filter_upwards [ht.eventually_lt_const (half_pos he),h a₀ b₀ c₀ _ (half_pos he)] with x hx hy
  rw [hq x a₀ b₀ c₀] at hy
  rw [hq x (a x) (b x) (c x)]
  linarith only [hy,hx]


end
end Linnik2.Cubes.Full.Half

end

/- MelonBox -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {Ω : Type} {𝒲 : Ultrafilter Ω} {Q : Ω → ℝ → ℝ → ℝ → ℝ}

theorem WeakUpper.box (h : WeakUpper 𝒲 Q) (hl : PointBound 𝒲 Q)
    (hq : QuadraticThree Q) (he : 0 < ε) :
    ∀ᶠ x in 𝒲, ∀ a b c, |a|+|b|+|c| ≤ 1 → Q x a b c ≤ ε := by
  let P (x : Ω) := ∀ a b c, |a|+|b|+|c| ≤ 1 → Q x a b c ≤ ε
  have hx (x : Ω) : ∃ a b c, |a|+|b|+|c| ≤ 1 ∧ (Q x a b c ≤ ε → P x) := by
    by_cases hp : P x
    · exact ⟨0,0,0,by norm_num,fun _ => hp⟩
    unfold P at hp
    push Not at hp
    obtain ⟨a,b,c,ht,hb⟩ := hp
    exact ⟨a,b,c,ht,fun h => (hb.not_ge h).elim⟩
  choose a b c ht hy using hx
  have ha (x : Ω) : -1 ≤ a x ∧ a x ≤ 1 :=
    abs_le.mp (by linarith only [ht x,abs_nonneg (b x),abs_nonneg (c x)])
  have hb (x : Ω) : -1 ≤ b x ∧ b x ≤ 1 :=
    abs_le.mp (by linarith only [ht x,abs_nonneg (a x),abs_nonneg (c x)])
  have hc (x : Ω) : -1 ≤ c x ∧ c x ≤ 1 :=
    abs_le.mp (by linarith only [ht x,abs_nonneg (a x),abs_nonneg (b x)])
  obtain ⟨_,ha'⟩ := ultra_subseq (𝒲:=𝒲) (f:=a) (Eventually.of_forall ha)
  obtain ⟨_,hb'⟩ := ultra_subseq (𝒲:=𝒲) (f:=b) (Eventually.of_forall hb)
  obtain ⟨_,hc'⟩ := ultra_subseq (𝒲:=𝒲) (f:=c) (Eventually.of_forall hc)
  exact (h.vary hl hq ha' hb' hc' he).mono hy


end
end Linnik2.Cubes.Full.Half

end

/- MelonForm -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {Ω : Type} {𝒲 : Ultrafilter Ω} {Q : Ω → ℝ → ℝ → ℝ → ℝ}

lemma QuadraticThree.sub {Q' : Ω → ℝ → ℝ → ℝ → ℝ}
    (h : QuadraticThree Q) (h' : QuadraticThree Q') :
    QuadraticThree fun x a b c => Q x a b c - Q' x a b c := by
  intro x a b c
  dsimp only
  rw [h x a b c,h' x a b c,expandThree,expandThree,expandThree]
  ring

lemma charge_quadratic (l : (ZMod w)ˣ) (S T : Selection) :
    QuadraticThree fun x a b c => Crown.chargePrice a (tagVar l S T b c x) := by
  intro x a b c
  unfold Crown.chargePrice tagVar Crown.splitVar expandThree
  ring

lemma tri_point (l : (ZMod w)ˣ) (S T : Selection) (U V : FieldAt) (x : Sample)
    (a b c : ℝ) (y : x.Space) :
    triField l S T a b c U V x y = a*totalResidue x y+
      b*(U x y-localShare l S x*totalDensity x y)+c*(V x y-localShare l T x*totalDensity x y) := by
  simp [triField,mixAt,multAt,mul_add]

lemma live_quadratic (l : (ZMod w)ˣ) (S T : Selection) (U V : FieldAt) :
    QuadraticThree fun x a b c =>
      wsize (painted l x) (triField l S T a b c U V x) := by
  intro x a b c
  simp only [expandThree,wsize,mul_expect,←expect_sub_distrib,←expect_add_distrib]
  refine expect_congr rfl fun y _ => ?_
  simp only [tri_point]
  ring


end
end Linnik2.Cubes.Full.Half

end

/- MelonLive -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {o₀ : Run s (k+1) neutral η}

lemma live_floor [NeZero w] (l : (ZMod w)ˣ) (S T : Selection) (U V : FieldAt)
    (𝒱 : Ultrafilter Sample) :
    PointBound 𝒱 (fun x a b c => wsize (painted l x) (triField l S T a b c U V x)
      - Crown.chargePrice a (tagVar l S T b c x)) := by
  intro a b c
  refine ⟨-Crown.chargePrice a (b^2+c^2),Eventually.of_forall fun x => ?_⟩
  have hz : ∀ y, 0 ≤ painted l x y :=
    fun y => mul_nonneg (color_nn _ _) (live_nn _ _)
  have hn := wsize_nn hz (triField l S T a b c U V x)
  have hb := mul_le_of_le_one_right (sq_nonneg b) (share01 l S x).2
  have hc := mul_le_of_le_one_right (sq_nonneg c) (share01 l T x).2
  simp only [Crown.chargePrice,tagVar,Crown.splitVar]
  linarith only [hn,hb,hc,sq_nonneg (b*localShare l S x+c*localShare l T x)]

theorem Apart.live_box [NeZero w] (hST : Apart S T)
    (hU : Represents 𝒱 (k+1) (portion S) U) (hV : Represents 𝒱 (k+1) (portion T) V)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (hw : w ∣ wheel q.factorial) (he : 0 < ε) :
    ∀ᶠ x in 𝒱, ∀ (l : (ZMod w)ˣ) (a b c : ℝ), |a|+|b|+|c| ≤ 1 →
      wsize (painted l x) (triField l S T a b c U V x) ≤
        Crown.chargePrice a (tagVar l S T b c x) + ε := by
  refine eventually_all.mpr fun l => ?_
  have hh : WeakUpper 𝒱 (fun x a b c => wsize (painted l x) (triField l S T a b c U V x)
      - Crown.chargePrice a (tagVar l S T b c x)) := by
    intro a b c r hr
    filter_upwards [hST.covariance hU hV hv hk l hw a b c hr] with x hx
    exact sub_le_iff_le_add'.mpr hx
  filter_upwards [hh.box (live_floor l S T U V 𝒱)
    ((live_quadratic l S T U V).sub (charge_quadratic l S T)) he] with x hx
  exact fun a b c habc => sub_le_iff_le_add'.mp (hx a b c habc)


end
end Linnik2.Cubes.Full.Half

end

/- MelonCost -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

def SmallError [NeZero w] (ε : ℝ) (e : (ZMod w)ˣ → ℝ) :=
  (∀ l, 0 ≤ e l) ∧ (∑ l, e l) ≤ (w.totient:ℝ)*ε

lemma smallError_add [NeZero w] (e : (ZMod w)ˣ → ℝ) (ha : ∀ l, 0 ≤ e l)
    (hb : (∑ l, e l) ≤ (w.totient:ℝ)*(ε/2)) (he : 0 < ε) :
    SmallError ε fun l => e l + ε/2 := by
  refine ⟨fun l => add_nonneg (ha l) (half_pos he).le,?_⟩
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
  linarith only [hb]

def FixedCost (w : ℕ) [NeZero w] (S T : Selection)
    (L₁ L₂ L₃ : ι → FieldAt) (i : ι) (q : ℕ) (x : Sample) (ε : ℝ) :=
  ∃ e : (ZMod w)ˣ → ℝ, SmallError ε e ∧
    ∀ (l : (ZMod w)ˣ) (a b c : ℝ), |a|+|b|+|c| ≤ 1 →
      wsize (tinted l q x) (fixedTri l S T a b c L₁ L₂ L₃ i x) ≤
        Crown.chargePrice a (tagVar l S T b c x) + e l

theorem Apart.uniform_covariance (hST : Apart S T)
    (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity L₁)
    (hS : ModelsPart 𝒱 ℱ (k+1) S U L₂) (hT : ModelsPart 𝒱 ℱ (k+1) T V L₃)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : 2*exponent (Vertex (Bool × Unit)) < k+1)
    (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ (w : ℕ) [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, FixedCost w S T L₁ L₂ L₃ i q x ε := by
  filter_upwards [matrix_convergence (read_rows h hS hT hv) hv (Nat.succ_pos _) (half_pos he)]
    with i hi
  filter_upwards [hi] with q hq
  intro w _ hw
  filter_upwards [hq,hST.live_box hS.rep hT.rep hv hk hw (half_pos he)] with x hx hy
  let f := fun j => fixedRows L₁ L₂ L₃ j i x
  let g := fun j => liveRows U V j x
  let e := fun l : (ZMod w)ˣ => colorError l (fixedWeight q x) (liveWeight x) f g
  have hn (l : (ZMod w)ˣ) : 0 ≤ e l :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_,smallError_add e hn (hx w hw) he,?_⟩
  intro l a b c habc
  have hc : |wsize (tinted l q x) (fixedTri l S T a b c L₁ L₂ L₃ i x) -
      wsize (painted l x) (triField l S T a b c U V x)| ≤ e l := by
    rw [fixed_formula,live_formula]
    exact linear_error l _ _ f g _ (rowOf_bound l S T x habc)
  linarith only [hy l a b c habc,le_of_abs_le hc]


end
end Linnik2.Cubes.Full.Half

end

/- MelonMean -/
section
namespace Linnik2.Cubes.Full.Half
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Pier Linnik2.Skew.Band.Mean Linnik2.Rotor Linnik2.Sail
variable {I J : Type} [Fintype I] [Fintype J]
variable {X d b k n N m j i q t s r h : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {Y : Stream} {p : Setting}
variable {o : Run s (t+1) neutral η} {𝒱 : Ultrafilter Sample} {U V F G : FieldAt}
variable {w : ℕ} {l : (ZMod w)ˣ} {α β γ ρ σ : ℝ} {S T : Selection} {x : Sample}

variable {ι : Type} {ℱ : Filter ι} {a b₀ : ι → ℕ → FieldAt}
variable {o₀ : Run s (k+1) neutral η} {Z : FieldAt} {H : ℕ}
variable {L₁ L₂ : ι → FieldAt}
variable {𝒵 : ℕ → Screen} {u v : ℕ}
variable {c : Sample → ℝ} {L₃ : ι → FieldAt}
variable [NeBot ℱ]

theorem ModelsPart.uniform_mean (h : ModelsPart 𝒱 ℱ k S U L₁)
    (hv : (𝒱 : Filter Sample) ≤ o.models) (hk : 0 < k) (he : 0 < ε) :
    ∀ᶠ i in ℱ, ∀ᶠ q : ℕ in atTop, ∀ (w : ℕ) [NeZero w], w ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, SmallError ε (fun l : (ZMod w)ˣ =>
        |pair (tinted l q x) (fields L₁ i x) - localShare l S x|) := by
  filter_upwards [((stable_one hv).const ℱ).local_sums (h.along hv) hv hk (half_pos he)] with i hi
  filter_upwards [hi] with q hq
  intro w _ hw
  have H (l : (ZMod w)ˣ) := h.rep.local_mean hv l hw _ (half_pos he)
  filter_upwards [hq,eventually_all.mpr H] with x hx hy
  let e := fun l : (ZMod w)ˣ =>
    |pair (tinted l q x) (fields L₁ i x)-pair (painted l x) (U x)|
  have h₀ : (∑ l, e l) ≤ (w.totient:ℝ)*(ε/2) := by
    simpa only [e,colorPair,Pi.one_apply,mul_one,tinted,painted] using hx w hw
  have hs := smallError_add e (fun l => abs_nonneg _) h₀ he
  refine ⟨fun l => abs_nonneg _,le_trans ?_ hs.2⟩
  refine sum_le_sum fun l _ => ?_
  exact (abs_sub_le _ (pair (painted l x) (U x)) _).trans (add_le_add le_rfl (hy l))


end
end Linnik2.Cubes.Full.Half

end

/- MastOrders -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

def initial (W k : ℕ) : Finset ℕ :=
  W.primeFactors.filter fun p => p = 2 ∨ repeated 1 k p

def hub (W k : ℕ) : ℕ := Ram.mass (initial W k)

lemma primes_init (W k : ℕ) : Ram.Good (initial W k) :=
  fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

lemma hub_pos (W k : ℕ) : 0 < hub W k := (primes_init W k).pos

lemma hub_set (W k : ℕ) : (hub W k).primeFactors = initial W k :=
  Nat.primeFactors_prod (primes_init W k)

lemma hub_div (W k : ℕ) : hub W k ∣ W :=
  (Ram.mass_dvd (filter_subset _ W.primeFactors)).trans (Nat.prod_primeFactors_dvd W)

lemma hub_chain (W : ℕ) (hk : k ≤ m) : hub W k ∣ hub W m := by
  apply Ram.mass_dvd
  intro p hp
  rcases mem_filter.mp hp with ⟨hp,h|⟨j,hj,h⟩⟩
  · exact mem_filter.mpr ⟨hp,Or.inl h⟩
  exact mem_filter.mpr ⟨hp,Or.inr ⟨j,Icc_subset_Icc_right hk hj,h⟩⟩

lemma hub_count (W : ℕ) (hk : 2 ≤ k) :
    (hub W k).primeFactors.card ≤ k^3 := by
  rw [hub_set]
  have he : ((initial W k).erase 2).card ≤ 1*k^2 := by
    refine count_repeat zero_lt_one (by omega) fun p hp => ?_
    have ha := mem_erase.mp hp
    exact ⟨primes_init _ _ p ha.2,(mem_filter.mp ha.2).2.resolve_left ha.1⟩
  have hl : (initial W k).card ≤ ((initial W k) \ ({2} : Finset ℕ)).card+({2} : Finset ℕ).card :=
    card_le_card_sdiff_add_card
  rw [sdiff_singleton_eq_erase,card_singleton] at hl
  have ha : k^2*2 ≤ k^3 := by rw [pow_succ k 2]; exact Nat.mul_le_mul_left _ hk
  have hb : 1 ≤ k^2 := one_le_pow₀ (by omega)
  omega


end
end Linnik2.Mast

end

/- MastOuter -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

def Far (k p : ℕ) := p.Prime ∧ 2 < p ∧ k < p ∧ ¬repeated 1 k p

lemma far_iff (hp : p.Prime) (h₂ : p ≠ 2) (h : ¬repeated 1 k p) : Far k p := by
  have a := hp.two_le
  have b : 2 < p := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hz : (2:ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) b)
  refine ⟨hp,b,?_,h⟩
  by_contra! hl
  exact h ⟨p-1,mem_Icc.mpr (by omega),by
    rw [one_mul]; exact (mersenne_iff ..).mpr (ZMod.orderOf_dvd_card_sub_one hz)⟩

lemma extra_far (hp : p ∈ Ram.extra (hub W k) (hub W m)) : Far k p := by
  obtain ⟨hu,hc⟩ := mem_filter.mp hp
  rw [hub_set] at hu
  have ht := primes_init W m _ hu
  have hh : p ≠ 2 ∧ ¬repeated 1 k p := by
    refine not_or.mp fun hr => ht.coprime_iff_not_dvd.mp hc (Ram.member_dvd
      (A:=initial W k) (mem_filter.mpr ⟨(mem_filter.mp hu).1,hr⟩))
  exact far_iff ht hh.1 hh.2

lemma hub_final (W : ℕ) (hk : W ≤ k) : (hub W k).primeFactors = W.primeFactors := by
  rw [hub_set,initial]
  refine filter_true_of_mem fun p hp => ?_
  by_contra h
  have he := far_iff (Nat.prime_of_mem_primeFactors hp) (not_or.mp h).1 (not_or.mp h).2
  exact he.2.2.1.not_ge ((Nat.le_of_mem_primeFactors hp).trans hk)


end
end Linnik2.Mast

end

/- MastSpacing -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

lemma sparse_order {g : ℕ → Finset ℕ} (hg : Line d M S g)
    (hs : ∀ p ∈ S, Far k p) (hk : 0 < k) (hd : 0 < d) (ht : T ∈ subs S) :
    ((occurrences M g T).card:ℝ) ≤ 1 + M*(d/(k:ℝ)) := by
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr (mem_subs.mp ht).1
  have hf := hs p ((mem_subs.mp ht).2 hp)
  refine Power.step (by positivity) (fun _ hi => (mem_range.mp (mem_filter.mp hi).1).le) ?_
  intro i hi j hj e
  obtain ⟨u,v⟩ := mem_filter.mp hi
  obtain ⟨x,y⟩ := mem_filter.mp hj
  have h : k < d*(j-i) := by
    by_contra! hh
    exact hf.2.2.2 ⟨d*(j-i),mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.sub_pos_of_lt e),hh⟩,
      by rw [one_mul];exact hg.gap i u j x e p (v hp) (y hp)⟩
  rw [←Nat.cast_sub e.le,←mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ)<k),
    one_mul,mul_comm]
  exact_mod_cast h.le

lemma sparse_charge {g : ℕ → Finset ℕ} (hg : Line d M S g)
    (hs : ∀ p ∈ S, Far k p) (hk : 0 < k) (hd : 0 < d) (j : ℕ) :
    (∑ i ∈ range M, energy j (g i)) ≤ energy j S * (1 + M*(d/(k:ℝ))) := by
  rw [hg.swap,energy,←euler_sub,sum_mul]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
    (sparse_order hg hs hk hd ht) (charge_nn _ _)


end
end Linnik2.Mast

end

/- MastThin -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

lemma order_line (ha : 0 < a) (hn : a ≤ k) (hs : ∀ p ∈ S, Far k p)
    (M d : ℕ) (w : ℤ) :
    Line d M S (fun i => marks S (w-(a:ℤ)*2^(d*i))) := by
  refine ⟨fun _ _ => filter_subset ..,?_⟩
  intro i _ j _ hij p u v
  obtain ⟨hp,hp'⟩ := mem_filter.mp u
  have he := dvd_sub hp' (mem_filter.mp v).2
  have h : (p:ℤ) ∣ (a:ℤ) * ((2:ℤ)^(d*j) - 2^(d*i)) := by
    convert he using 1
    ring
  obtain ⟨ht,hg,hq,_⟩ := hs p hp
  exact power_divide ht hg (by exact_mod_cast Nat.not_dvd_of_pos_of_lt ha (hn.trans_lt hq)) hij h

lemma order_thin {a : ℕ} (ha : 0 < a) (hn : a*2 ≤ k) (hs : ∀ p ∈ S, Far k p)
    (hd : 0 < d) (hm : k ≤ M) (j : ℕ) :
    Thin S j (energy j S * ((d+1:ℝ)/k)) (beam M d a) := by
  have hk : 0 < k := (show 0 < a*2 by positivity).trans_le hn
  have hM := hk.trans_le hm
  intro w
  have aux := sparse_charge (order_line (by positivity : 0 < a*2) hn hs M d w) hs hk hd j
  rw [←Fin.sum_univ_eq_sum_range] at aux
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,
    div_le_iff₀ (Nat.cast_pos.mpr hM)]
  simp only [beam_eq]
  refine aux.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (energy_nn ..)
  have hx : 1 ≤ (M:ℝ)/k := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hm)
  exact (add_le_add_left hx _).trans_eq (by ring)


end
end Linnik2.Mast

end

/- MastAxis -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

variable [DecidableEq I] {b₁ : I → J → ℤ} {z₁ v₁ : I → J}

omit [Fintype J] in
lemma affine_vertex (b₁ : I → J → ℤ) (z₁ v₁ : I → J) (p : Vertex I) (i : I) :
    ∃ c : ℤ, ∀ u, vertex b₁ (update z₁ i u) v₁ p =
      c + if i ∈ p.val then 0 else b₁ i u := by
  let r := ∑ j ∈ univ.erase i, b₁ j (mix p.val z₁ v₁ j)
  have h (u : J) :
      vertex b₁ (update z₁ i u) v₁ p =
       b₁ i (mix p.val (update z₁ i u) v₁ i) + r := by
    rw [vertex,GridCS.offset,←add_sum_erase _ _ (mem_univ i)]
    refine congrArg (b₁ i (mix p.val (update z₁ i u) v₁ i) + ·) (sum_congr rfl fun j hj => ?_)
    simp only [mix,update_of_ne (mem_erase.mp hj).1]
  by_cases a : i ∈ p.val
  · exact ⟨b₁ i (v₁ i)+r,fun u => by rw [h];simp [mix,a]⟩
  exact ⟨r,fun u => by rw [h];simp [mix,a,add_comm]⟩

lemma face_gap (p q : Vertex I) (h : p ≠ q) :
    ∃ i : I, ¬(i ∈ p.val ↔ i ∈ q.val) := by
  by_contra! hn
  exact h (Subtype.ext (Finset.ext hn))


end
end Linnik2.Mast

end

/- MastEdges -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

variable [DecidableEq I] {b₁ : I → J → ℤ} {z₁ v₁ : I → J}

variable [Nonempty J]

lemma vertex_pair_thin (ha : ∀ i, Thin S k ε (b₁ i)) (v₁ : I → J)
    (p q : Vertex I) (h : p ≠ q) :
    (𝔼 z, energy k (marks S (-vertex b₁ z v₁ p - -vertex b₁ z v₁ q))) ≤ ε := by
  obtain ⟨i,hi⟩ := face_gap p q h
  rw [GridCS.resample i]
  refine expect_le univ_nonempty fun z _ => ?_
  obtain ⟨a,hp⟩ := affine_vertex b₁ z v₁ p i
  obtain ⟨b,hq⟩ := affine_vertex b₁ z v₁ q i
  push Not at hi
  rcases hi with ⟨g,g'⟩|⟨g,g'⟩
  · simp only [hp,hq,g,g',↓reduceIte,add_zero]
    simp_rw [marks_rev S (-a),show ∀ t, -(b+t) - -a = a-b-t from fun t => by abel]
    exact ha i _
  simp only [hp,hq,g,g',↓reduceIte,add_zero]
  simp_rw [show ∀ t, -(a+t) - -b = b-a-t from fun t => by abel]
  exact ha i _

lemma edge_price (ha : ∀ i, Thin S k ε (b₁ i)) (v₁ : I → J) (he : 0 ≤ ε)
    (e : Vertex I × Vertex I) :
    (𝔼 z, energy k (Pier.edge S (-vertex b₁ z v₁) e)) ≤ ε := by
  by_cases h : e.1 = e.2
  · simpa only [Pier.edge,h,ne_eq,not_true_eq_false,false_and,filter_false,energy,
      sum_empty,mul_zero,exp_zero,sub_self,expect_const univ_nonempty] using he
  simpa only [Pier.edge,ne_eq,h,not_false_eq_true,true_and,marks,Pi.neg_apply] using
    vertex_pair_thin ha v₁ e.1 e.2 h


end
end Linnik2.Mast

end

/- MastRecoil -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

variable [DecidableEq I] {b₁ : I → J → ℤ} {z₁ v₁ : I → J}

lemma slip_acc (hk : 0 < k) (hs : ∀ p ∈ S, Far k p) (j : ℕ) :
    ∑ p ∈ S, slip j p ≤ (j:ℝ)^2 * (k:ℝ)⁻¹ := by
  let b := ∑ p ∈ S, p
  have h : S ⊆ Ico (k+1) (k+b+1) := fun p hp => by
    have e : p ≤ b := single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hp
    exact mem_Ico.mpr ⟨(hs _ hp).2.2.1,by omega⟩
  simp only [slip,mul_pow,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _).trans
    ((window_sq hk b).trans (sub_le_self _ (by positivity)))

abbrev checks (I : Type*) [Fintype I] := Fintype.card (Vertex I × Vertex I)

lemma recoil_avg [Nonempty J] (hk : 0 < k) (hs : ∀ p ∈ S, Far k p)
    (ha : ∀ i, Thin S (2*Fintype.card (Vertex I)*checks I) ε (b₁ i)) (v₁ : I → J) (he : 0 ≤ ε) :
    (𝔼 z, recoil S (-vertex b₁ z v₁)) ≤
      (Fintype.card (Vertex I):ℝ)^2 * (k:ℝ)⁻¹ + checks I * ε := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  simp only [recoil,expect_add_distrib,expect_const univ_nonempty]
  refine add_le_add (slip_acc hk hs _) ?_
  refine le_trans (expect_le_expect fun z _ => energy_hits S (-vertex b₁ z v₁) _) ?_
  simp only [expect_sum_comm]
  refine (sum_le_sum fun e _ => edge_price ha v₁ he e).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]


end
end Linnik2.Mast

end

/- MastRoof -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

def roof (C : ℝ) (m : ℕ) := log ((m:ℝ)^3) * exp C

lemma roof_pos (hm : 2 ≤ m) (C : ℝ) : 0 < roof C m := by
  have ht : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  exact mul_pos (log_pos (one_lt_pow₀ ht (by decide))) (exp_pos C)

lemma roof_bound (hr : Recip C) (hm : 2 ≤ m)
    (ht : S ⊆ (hub W m).primeFactors) (j : ℕ) :
    exp ((j:ℝ)*∑ p ∈ S, (p:ℝ)⁻¹) ≤ (roof C m)^j := by
  have hp := hm.trans (Nat.le_self_pow (show 3 ≠ 0 by decide) m)
  have h := grow hr hp ((card_le_card ht).trans (hub_count W hm))
    (fun _ h => Nat.prime_of_mem_primeFactors (ht h)) j
  simpa only [roof,Nat.cast_pow] using h

lemma fee_roof (hr : Recip C) (hm : 2 ≤ m) (h : k ≤ m) (W : ℕ) (s : I → ℤ) :
    Pier.fee (hub W k) (hub W m) s ≤
      roof C m ^ (2*Fintype.card I) * recoil (Ram.extra (hub W k) (hub W m)) s := by
  have he : hits (hub W k).primeFactors s ⊆ (hub W m).primeFactors :=
    (filter_subset ..).trans (Nat.primeFactors_mono (hub_chain W h) (hub_pos W m).ne')
  have hu := roof_bound hr hm he (2*Fintype.card I)
  unfold Pier.fee gain
  rw [energy,sub_add_cancel]
  exact mul_le_mul_of_nonneg_right hu (add_nonneg (sum_nonneg fun _ _ => slip_nn ..)
    (energy_nn ..))


end
end Linnik2.Mast

end

/- MastRain -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

abbrev verts (I : Type*) [Fintype I] := Fintype.card (Vertex I)

def rain (I : Type*) [Fintype I] (C : ℝ) (m d : ℕ) :=
  (verts I:ℝ)^2 + checks I * (roof C m ^ (2*verts I*checks I) * (d+1:ℝ))

def paths (v : I → ℕ) (M d : ℕ) (i : I) := beam M d (v i)

lemma recoil_roof [DecidableEq I] (hr : Recip C) (hm : 2 ≤ m)
    (hk : 0 < k) (hd : 0 < d) (ht : k ≤ M)
    (hv : ∀ i, 0 < v i) (hu : ∀ i, v i*2 ≤ k)
    (W : ℕ) (v₁ : I → Fin M) :
    (𝔼 z, recoil (Ram.extra (hub W k) (hub W m))
      (-vertex (paths v M d) z v₁)) ≤ rain I C m d / k := by
  let : NeZero M := ⟨(hk.trans_le ht).ne'⟩
  let S := Ram.extra (hub W k) (hub W m)
  have hS : ∀ p ∈ S, Far k p := fun _ hp => extra_far hp
  let j := 2*verts I*checks I
  have he : 0 ≤ energy j S * ((d+1:ℝ)/k) := mul_nonneg (energy_nn ..) (by positivity)
  refine (recoil_avg hk hS (fun i => order_thin (hv i) (hu i) hS hd ht j) v₁ he).trans ?_
  have hh : energy j S ≤ roof C m ^ j := (sub_le_self _ zero_le_one).trans
    (roof_bound (W:=W) hr hm (filter_subset ..) j)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ (d+1:ℝ)/k by positivity))
    (Nat.cast_nonneg _))).trans_eq ?_
  unfold rain j verts
  ring


end
end Linnik2.Mast

end

/- MastSigned -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

def spin (u : I → Bool) := ∏ i, weigh (u i)
def readAt (W N : ℕ) (u : I → Bool) (i : I) := Pier.select W N (u i)
def zig (W N : ℕ) (s : I → ℤ) (x : ℤ) := ∏ i, (Strong.stamp N (x+s i) - Strong.stamp W (x+s i))

lemma spin_sum (I : Type*) [Fintype I] [Nonempty I] [DecidableEq I] : ∑ u : I → Bool, spin u = 0 := by
  have h := Fintype.prod_sum (fun _ : I => fun v : Bool => weigh v)
  simpa [Fintype.sum_bool,weigh,spin] using h.symm

lemma spin_abs (u : I → Bool) : |spin u| = 1 := by
  rw [spin,abs_prod]
  have h (v : Bool) : |weigh v| = 1 := by cases v <;> simp [weigh]
  simp only [h,prod_const_one]

lemma zig_expand [DecidableEq I] (W N : ℕ) (s : I → ℤ) (x : ℤ) :
    zig W N s x = ∑ u : I → Bool, spin u * Pier.frame (fun _ => 1) (readAt W N u) s x := by
  simp_rw [zig,sign_term W N]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => by rw [prod_mul_distrib,Pier.frame,one_mul];rfl

lemma zig_mean [Nonempty I] [DecidableEq I] [NeZero X] (s : I → ℤ) (W N : ℕ) :
    Ram.avg X (zig W N s) = ∑ u : I → Bool, spin u *
      (Ram.avg X (Pier.frame (fun _ => 1) (readAt W N u) s) -
       Ram.avg W (Pier.frame (fun _ => 1) (fun _ => W) s)) := by
  simp only [mul_sub,sum_sub_distrib,←sum_mul,spin_sum,zero_mul,sub_zero]
  simp only [to_expect (X:=X),zig_expand,expect_sum_comm,←mul_expect]


end
end Linnik2.Mast

end

/- MastZig -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

variable [NeZero X] [NeZero W]

lemma zig_bound [Nonempty I] [DecidableEq I] (hw : W ∣ N) (hx : N ∣ X) (s : I → ℤ) :
    |Ram.avg X (zig W N s)| ≤ (Fintype.card (I → Bool):ℝ) * Pier.fee W N s := by
  have ht (t : I → Bool) (i : I) : W ∣ readAt W N t i ∧ readAt W N t i ∣ N := by
    unfold readAt Pier.select
    split
    · exact ⟨hw,dvd_refl _⟩
    exact ⟨dvd_refl _,hw⟩
  have hc : Ram.Cycle W (fun _ => 1) := fun _ _ _ => rfl
  rw [zig_mean s]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h (t : I → Bool) := frame_error hc (fun _ => by norm_num) hw hx
    (fun e => (ht t e).1) (fun e => (ht t e).2) s
  simp only [abs_mul,spin_abs,one_mul]
  refine (sum_le_sum fun t _ => h t).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

def unitMask (W X : ℕ) : ZMod X → ℝ := fun x => Strong.stamp W x.val

omit [NeZero W] in
lemma unit_move (hw : W ∣ X) (x : ZMod X) (r : ℤ) :
    unitMask W X (x + r) = Strong.stamp W ((x.val:ℤ)+r) := by
  have h := ((stamp_cycle W).extend hw).val ((x.val:ℤ)+r)
  simpa only [unitMask,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val] using h


end
end Linnik2.Mast

end

/- MastVolume -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

variable [DecidableEq I] {b₁ : I → J → ℤ} {z₁ v₁ : I → J}

def asZ (X : ℕ) (b : I → J → ℤ) (i : I) (j : J) : ZMod X := (b i j : ZMod X)

omit [Fintype J] in
lemma corner_zig [NeZero X] (hw : W ∣ N) (hx : N ∣ X) (b : I → J → ℤ)
    (x : ZMod X) (z v : I → J) :
    corners univ (fun t => (unitMask N X - unitMask W X) (x-GridCS.offset (asZ X b) t)) z v =
      zig W N (-vertex b z v) x.val := by
  rw [corners,zig,←prod_attach]
  refine prod_congr rfl fun i _ => ?_
  have he : x-GridCS.offset (asZ X b) (mix i.val z v) =
      x + ((-vertex b z v i : ℤ) : ZMod X) := by
    simp only [GridCS.offset,vertex,asZ,Int.cast_neg,Int.cast_sum,sub_eq_add_neg]
  rw [Pi.sub_apply,he,unit_move hx,unit_move (hw.trans hx),Pi.neg_apply]

theorem volume_zig [NeZero X] (hw : W ∣ N) (hx : N ∣ X) (b : I → J → ℤ) :
    volume (asZ X b) (unitMask N X-unitMask W X) =
      𝔼 v, 𝔼 z, Ram.avg X (zig W N (-vertex b z v)) := by
  unfold GridCS.volume
  rw [expect_comm]
  refine expect_congr rfl fun v _ => ?_
  rw [expect_comm]
  simp only [corner_zig hw hx,to_expect]


end
end Linnik2.Mast

end

/- MastBudget -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

def tab (I : Type*) [Fintype I] [DecidableEq I] (C : ℝ) (m d : ℕ) :=
    (Fintype.card (Vertex I → Bool):ℝ) * (roof C m ^ (2*verts I) * rain I C m d)

lemma hub_volume [DecidableEq I] [NeZero X] (hr : Recip C) (hm : 2 ≤ m)
    (hk : 0 < k) (hd : 0 < d) (ht : k ≤ M)
    (hv : ∀ i, 0 < v i) (hu : ∀ i, v i*2 ≤ k) (hl : k ≤ m) (hw : W ∣ X) :
    GridCS.volume (asZ X (paths v M d)) (unitMask (hub W m) X-unitMask (hub W k) X) ≤
      tab I C m d / k := by
  let : Nonempty (Vertex I) := ⟨⟨∅,by simp⟩⟩
  let : NeZero (hub W k) := ⟨(hub_pos W k).ne'⟩
  let : NeZero M := ⟨(hk.trans_le ht).ne'⟩
  have h₁ := hub_chain W hl
  have h₂ := (hub_div W m).trans hw
  rw [volume_zig h₁ h₂]
  refine expect_le univ_nonempty fun a _ => ?_
  refine le_trans (expect_le_expect fun z _ => (le_abs_self _).trans
    ((zig_bound (X:=X) h₁ h₂ (-vertex (paths v M d) z a)).trans
      (mul_le_mul_of_nonneg_left (fee_roof hr hm hl W _) (Nat.cast_nonneg _)))) ?_
  rw [←mul_expect,←mul_expect,tab,mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (recoil_roof hr hm hk hd ht hv hu W a)
    (pow_nonneg (roof_pos hm C).le _)) (Nat.cast_nonneg _)


end
end Linnik2.Mast

end

/- MastDecay -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

def strideBase (I : Type*) [Fintype I] : ℕ := 2^(2^Fintype.card I+1)

lemma strideBase_big (I : Type*) [Fintype I] : 1 < strideBase I :=
  one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)

lemma roof_pow (r n : ℕ) (C : ℝ) :
    roof C (r^n) = (n:ℝ) * roof C r := by
  simp only [roof,Nat.cast_pow,log_pow]
  ring

lemma roof_decay (C : ℝ) (r j : ℕ) :
    Tendsto (fun n : ℕ => roof C (r^(n+1))^j / 2^n) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt j
    (by norm_num : (1:ℝ)<2)).comp (tendsto_add_atTop_nat 1)).mul_const (2*roof C r^j)
  rw [zero_mul] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_def,roof_pow,mul_pow]
  ring


end
end Linnik2.Mast

end

/- MastCost -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

lemma tab_decay (I : Type*) [Fintype I] [DecidableEq I] (C : ℝ) (r d : ℕ) :
    Tendsto (fun n : ℕ => tab I C (r^(n+1)) d / 2^n) atTop (𝓝 0) := by
  let p := 2*verts I
  let q := p*checks I
  have h := ((roof_decay C r p).mul_const ((verts I:ℝ)^2) |>.add
    ((roof_decay C r (p+q)).mul_const ((checks I:ℝ)*(d+1:ℝ)))).const_mul
      (Fintype.card (Vertex I → Bool):ℝ)
  rw [zero_mul,zero_mul,zero_add,mul_zero] at h
  refine h.congr fun n => ?_
  simp only [pow_add _ p q]
  unfold tab rain
  change _ * (roof C (r^(n+1)) ^ p / 2^n * _ +
    roof C (r^(n+1)) ^ p * roof C (r^(n+1)) ^ q / 2^n * _) = _
  dsimp only [p,q]
  ring

lemma ray_cost (I : Type*) [Fintype I] [DecidableEq I] (C : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, tab I C (strideBase I ^(n+1)) d / strideBase I ^n ≤
      ((2:ℝ)⁻¹^n)^(2^Fintype.card I) := by
  filter_upwards [(tab_decay I C (strideBase I) d).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  have e := (div_le_iff₀ (by positivity)).mp hn
  rw [one_mul] at e
  rw [div_le_iff₀ (by exact_mod_cast pow_pos (zero_lt_one.trans (strideBase_big I)) n :
    (0:ℝ) < strideBase I ^n)]
  refine e.trans_eq ?_
  generalize a : 2 ^ Fintype.card I = b
  rw [strideBase,a,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_pow,←mul_assoc,inv_pow,
      inv_pow,←pow_mul,←pow_mul,mul_comm n b,inv_mul_cancel₀ (by positivity),one_mul]


end
end Linnik2.Mast

end

/- MastStep -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

variable [DecidableEq I] [Nonempty I] [NeZero X]
open Model Skew.Band.Mean

lemma unit_step (hr : Recip C) (hd : 0 < d)
    (hv : ∀ i, 0 < v i) (hu : ∀ i, v i*2 ≤ strideBase I ^n)
    (hw : W ∣ X) (hm : strideBase I ^n ≤ span d X)
    (ht : tab I C (strideBase I ^(n+1)) d / strideBase I ^n ≤
      ((2:ℝ)⁻¹^n)^(2^Fintype.card I))
    (u : I → ZMod X → ℝ) (hb : ∀ i x, |u i x| ≤ 1) :
    |𝔼 x, (unitMask (hub W (strideBase I ^(n+1))) X x -
      unitMask (hub W (strideBase I ^n)) X x) * ∏ i, shift (ray X d (v i)) (u i) x| ≤
        (2:ℝ)⁻¹^n := by
  have hp := strideBase_big I
  have he : 0 < strideBase I ^n := pow_pos (zero_lt_one.trans hp) _
  let : NeZero (span d X) := ⟨(he.trans_le hm).ne'⟩
  have hk := Nat.pow_le_pow_right hp.le (Nat.le_succ n)
  have hl : 2 ≤ strideBase I ^(n+1) := (show 2 ≤ strideBase I from hp).trans (Nat.le_self_pow (Nat.succ_ne_zero n) (strideBase I))
  have hh := GridCS.root (by positivity : (0:ℝ) ≤ (2:ℝ)⁻¹^n)
    ((hub_volume hr hl he hd hm hv hu hk hw).trans (by rw [Nat.cast_pow]; exact ht)) u hb
  have e : asZ X (paths v (span d X) d) = fun i => ray X d (v i) := by
    funext i t
    simp only [asZ,paths,beam,ray,Int.cast_natCast]
  rw [e] at hh
  exact hh


end
end Linnik2.Mast

end

/- MastChain -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}

lemma telescope {u : ℕ → ℝ} (h : n ≤ m)
    (hu : ∀ j, n ≤ j → j < m → |u (j+1)-u j| ≤ (2:ℝ)⁻¹^j) :
    |u m-u n| ≤ 2*(2:ℝ)⁻¹^n - 2*(2:ℝ)⁻¹^m := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    refine (abs_sub_le _ (u m) _).trans ((add_le_add (hu m h (by omega))
      (ih (fun j h₁ hj => hu j h₁ (by omega)))).trans_eq ?_)
    rw [pow_succ]
    ring

lemma final_unit (W k : ℕ) (hk : W ≤ k) : unitMask (hub W k) X = unitMask W X := by
  funext x
  simp only [unitMask,Strong.stamp,hub_final W hk]


end
end Linnik2.Mast

end

/- MastWheel -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean

variable [DecidableEq I] [Nonempty I]

theorem wheel_bound (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ W : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], W ∣ X →
      ∀ v : I → ℕ, (∀ i, 0 < v i) → (∀ i, v i*2 ≤ strideBase I ^n) →
      ∀ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) →
      |𝔼 x, (unitMask W X x-unitMask (hub W (strideBase I ^n)) X x) *
          ∏ i, shift (ray X d (v i)) (u i) x| ≤ 2*(2:ℝ)⁻¹^n := by
  obtain ⟨C,hr⟩ := recip
  obtain ⟨n₀,h⟩ := eventually_atTop.1 (ray_cost I C d)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  intro W
  obtain ⟨m,hm,hw⟩ := ((eventually_ge_atTop n).and
    ((tendsto_pow_atTop_atTop_of_one_lt (strideBase_big I)).eventually
      (eventually_ge_atTop W))).exists
  filter_upwards [(span_grows hd).eventually_ge_atTop (strideBase I ^m)] with X hX
  intro _ he v hv hu u hb
  let g := fun x => ∏ i, shift (ray X d (v i)) (u i) x
  let l (j : ℕ) := 𝔼 x, unitMask (hub W (strideBase I ^j)) X x * g x
  have h₀ (j : ℕ) (hj : n ≤ j) (ht : j < m) :
      |l (j+1)-l j| ≤ (2:ℝ)⁻¹^j := by
    have h₁ := Nat.pow_le_pow_right (strideBase_big I).le hj
    have h₂ := (Nat.pow_le_pow_right (strideBase_big I).le ht.le).trans hX
    simp only [l,←expect_sub_distrib,←sub_mul]
    exact unit_step hr hd hv (fun i => (hu i).trans h₁) he h₂ (h _ (hn.trans hj)) u hb
  have h₁ := (telescope hm h₀).trans (sub_le_self _ (by positivity))
  simp only [l,final_unit W _ hw,←expect_sub_distrib,←sub_mul] at h₁
  exact h₁


end
end Linnik2.Mast

end

/- MastControl -/
section
namespace Linnik2.Mast
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean

lemma size_hub (hr : Recip C) (hm : 2 ≤ m) (W : ℕ) (x : ZMod X) :
    unitMask (hub W m) X x ≤ roof C m ^ 2 := by
  rw [unitMask,stamp_natural (hub_pos W m)]
  split
  · refine le_trans ?_ (roof_bound (W:=W) hr hm (Subset.refl _) 2)
    rw [Nat.cast_ofNat,mul_sum,exp_sum]
    apply prod_le_prod₀ (fun p he => zero_le_one.trans
      (factor_bounds (Nat.prime_of_mem_primeFactors he).two_le).1)
    intro p he
    have hp := Nat.prime_of_mem_primeFactors he
    rw [←div_eq_mul_inv]
    exact factor_cap hp.two_le le_rfl (Nat.cast_pos.mpr hp.pos)
  exact sq_nonneg _

lemma level_size (I : Type*) [Fintype I] (hr : Recip C) (hn : 0 < n) (W : ℕ) (x : ZMod X) :
    unitMask (hub W (strideBase I ^n)) X x ≤ (n:ℝ)^2 * roof C (strideBase I)^2 := by
  have hh := (show 2 ≤ strideBase I from strideBase_big I).trans
    (Nat.le_self_pow hn.ne' _)
  simpa only [roof_pow,mul_pow] using size_hub hr hh W x

lemma level_raw (m : ℕ) (x : ZMod X) : unitMask (wheel m.factorial) X x = wheelRaw m X x := by
  rw [unitMask,stamp_natural (wheel_pos (Nat.factorial_pos m))]
  rfl


end
end Linnik2.Mast

end

/- MoorWalk -/
section
namespace Linnik2.Moor
open Finset Real Filter Function Model
open scoped BigOperators Topology Classical
noncomputable section

variable {G : Type*} {U : Set (G → ℝ)} {f g z w p : G → ℝ}
variable {A B C D ε η δ R L t s : ℝ} {n m K : ℕ}

inductive Walk (U : Set (G → ℝ)) (δ : ℝ) : ℕ → (G → ℝ) → Prop where
  | nil : Walk U δ 0 0
  | add {n : ℕ} {f g : G → ℝ} {c : ℝ} :
    Walk U δ n f → g ∈ U → |c| = δ → Walk U δ (n+1) (f + c • g)

variable [Fintype G]

lemma size_one (g : G → ℝ) : wsize 1 g = size g := by simp [wsize,size]

lemma profits (p f g : G → ℝ) (hg : size g ≤ 1) (hh : δ < |pair (p-f) g|)
    (hd : 0 < δ) :
    ∃ t : ℝ, |t| = δ ∧ profit p 1 f + δ^2 ≤ profit p 1 (f+t • g) := by
  have hs := mul_le_mul_of_nonneg_left hg (sq_nonneg δ)
  rcases lt_abs.mp hh with h|h
  · refine ⟨δ,abs_of_pos hd,?_⟩
    rw [change_profit,one_mul,size_one]
    linarith only [hs,mul_lt_mul_of_pos_left h hd]
  · refine ⟨-δ,(abs_neg δ).trans (abs_of_pos hd),?_⟩
    rw [change_profit,one_mul,size_one]
    linarith only [hs,mul_lt_mul_of_pos_left h hd]

def Reward (U : Set (G → ℝ)) (p : G → ℝ) (δ : ℝ) (K : ℕ) (A : ℝ) :=
  ∀ n : ℕ, n ≤ K → ∀ f, Walk U δ n f → profit p 1 f + size f/2 ≤ A


end
end Linnik2.Moor

end

/- MoorPrice -/
section
namespace Linnik2.Moor
open Finset Real Filter Function Model
open scoped BigOperators Topology Classical
noncomputable section

variable {G : Type*} {U : Set (G → ℝ)} {f g z w p : G → ℝ}
variable {A B C D ε η δ R L t s : ℝ} {n m K : ℕ}

variable [Fintype G]

lemma tally (hm : mass p ≤ 3) (ha : 0 ≤ A) (hd : ∀ i, |p i| ≤ A * w i)
    (hw : wsize w f ≤ C) : pair p f ^ 2 ≤ 3*A*C := by
  refine (weighted p f).trans ?_
  rw [mul_assoc]
  refine mul_le_mul hm ?_ (expect_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw ha)
  rw [wsize,mul_expect]
  exact expect_le_expect fun i _ => (mul_le_mul_of_nonneg_right (hd i)
    (sq_nonneg (f i))).trans_eq (mul_assoc ..)

lemma score {a b : ℝ} (h : a^2 ≤ B * (b+1)) (hb : 0 < B) :
    2*a - b + b/2 ≤ 2*B + 1 := by
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [h,hb,sq_nonneg (a-2*B)]

lemma price (hm : mass p ≤ 3) (ha : 0 < A) (hd : ∀ i, |p i| ≤ A * w i)
    (hb : 0 < B) (hw : wsize w f ≤ B * (size f+1)) :
    profit p 1 f + size f/2 ≤ 2*(3*A*B)+1 := by
  rw [profit,size_one]
  exact score ((tally hm ha.le hd hw).trans_eq (mul_assoc _ _ _).symm) (by positivity)


end
end Linnik2.Moor

end

/- MoorBlock -/
section
namespace Linnik2.Moor
open Finset Real Filter Function Model
open scoped BigOperators Topology Classical
noncomputable section

variable {G : Type*} {U : Set (G → ℝ)} {f g z w p : G → ℝ}
variable {A B C D ε η δ R L t s : ℝ} {n m K : ℕ}

variable [Fintype G]

lemma Walk.read (hf : Walk U δ n f)
    (hh : ∀ g ∈ U, |pair p g| ≤ ε) : |pair p f| ≤ n*δ*ε := by
  induction hf with
  | nil => simp [pair]
  | @add n F g c hF hg hc ih =>
    have he : pair p (F+c • g) = pair p F + c*pair p g := by
      rw [←pair_right]
      simp only [pair,Pi.add_apply,mul_add,expect_add_distrib]
    rw [he,Nat.cast_succ,add_mul,one_mul,add_mul]
    refine (abs_add_le ..).trans (add_le_add ih ?_)
    rw [abs_mul,hc]
    exact mul_le_mul_of_nonneg_left (hh g hg) (hc ▸ abs_nonneg c)

lemma braid (p f g : G → ℝ) : pair (p*f) g = pair p (f*g) :=
  expect_congr rfl fun _ _ => mul_assoc ..

def Block (U : Set (G → ℝ)) (w : G → ℝ) (ε : ℝ) :=
  ∀ f ∈ U, ∀ g ∈ U, |pair w (f*g)| ≤ ε

theorem Block.read (h : Block U w ε) (hf : Walk U δ n f) :
    |wsize w f| ≤ (n*δ)^2*ε := by
  have ht (g : G → ℝ) (hg : g ∈ U) : |pair (w*f) g| ≤ n*δ*ε := by
    rw [braid,mul_comm f,←braid]
    exact hf.read (fun z hz => by rw [braid];exact h g hg z hz)
  have e := hf.read ht
  rw [←mul_assoc,←sq] at e
  rw [braid] at e
  simpa only [pair,wsize,Pi.mul_apply,sq] using e


end
end Linnik2.Moor

end

/- MoorReward -/
section
namespace Linnik2.Moor
open Finset Real Filter Function Model
open scoped BigOperators Topology Classical
noncomputable section

variable {G : Type*} {U : Set (G → ℝ)} {f g z w p : G → ℝ}
variable {A B C D ε η δ R L t s : ℝ} {n m K : ℕ}

variable [Fintype G]

lemma Block.cap (h : Block U (w-z) ε) (hf : Walk U δ n f) (hz : ∀ i, z i ≤ B) :
    wsize w f ≤ B * size f + (n*δ)^2*ε := by
  have h₁ := (abs_le.mp (h.read hf)).2
  have h₂ : wsize z f ≤ B * size f := by
    rw [size,wsize,mul_expect]
    exact expect_le_expect fun i _ => mul_le_mul_of_nonneg_right (hz i) (sq_nonneg (f i))
  rw [wsize] at h₁
  simp only [Pi.sub_apply,sub_mul,expect_sub_distrib] at h₁
  change wsize w f - wsize z f ≤ _ at h₁
  linarith only [h₁,h₂]

theorem Block.reward (h : Block U (w-z) ε) (hz : ∀ i, z i ≤ B) (hb : 1 ≤ B)
    (hm : mass p ≤ 3) (ha : 0 < A) (hd : ∀ i, |p i| ≤ A * w i)
    (hδ : 0 ≤ δ) (he : 0 ≤ ε) (ht : (K*δ)^2*ε ≤ 1) :
    Reward U p δ K (2*(3*A*B)+1) := by
  intro n hn f hf
  have hl := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n*δ)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ) 2) he).trans ht
  exact price hm ha hd (zero_lt_one.trans_le hb) ((h.cap hf hz).trans <| by
    rw [mul_add,mul_one]
    exact add_le_add le_rfl (hl.trans hb))


end
end Linnik2.Moor

end

/- MoorFind -/
section
namespace Linnik2.Moor
open Finset Real Filter Function Model
open scoped BigOperators Topology Classical
noncomputable section

variable {G : Type*} {U : Set (G → ℝ)} {f g z w p : G → ℝ}
variable {A B C D ε η δ R L t s : ℝ} {n m K : ℕ}

variable [Fintype G]

def Replica (U : Set (G → ℝ)) (p : G → ℝ) (δ A : ℝ) :=
  ∃ f, size f ≤ A ∧ ∀ g ∈ U, |pair (p-f) g| ≤ δ

lemma Reward.near (hr : Reward U p δ K A) (h : A < K * δ^2)
    (hs : ∀ g ∈ U, size g ≤ 1) (hd : 0 < δ) :
    Replica U p δ (2*A) := by
  unfold Replica
  by_contra! he
  have hw (n : ℕ) (hn : n ≤ K) : ∃ f, Walk U δ n f ∧ n*δ^2 ≤ profit p 1 f := by
    induction n with
    | zero => exact ⟨0,Walk.nil,by simp [profit,pair,wsize]⟩
    | succ n ih =>
      have hj := Nat.le_of_succ_le hn
      obtain ⟨f,hf,hp⟩ := ih hj
      have ht : size f ≤ 2*A := by
        linarith only [hr n hj f hf,(show 0 ≤ profit p 1 f from (by positivity : (0:ℝ) ≤ n*δ^2).trans hp)]
      obtain ⟨g,hg,hy⟩ := he f ht
      obtain ⟨c,hc,hg'⟩ := profits p f g (hs g hg) hy hd
      refine ⟨_,Walk.add hf hg hc,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add hp le_rfl).trans hg'
  obtain ⟨f,hf,hp⟩ := hw K le_rfl
  linarith only [hp,h,hr K le_rfl f hf,size_nn f]


end
end Linnik2.Moor

end

/- MoorScale -/
section
namespace Linnik2.Moor
open Finset Real Filter Function Model
open scoped BigOperators Topology Classical
noncomputable section

variable {G : Type*} {U : Set (G → ℝ)} {f g z w p : G → ℝ}
variable {A B C D ε η δ R L t s : ℝ} {n m K : ℕ}

lemma net_error (n : ℕ) :
    ((↑((2:ℕ)^(3*n)) : ℝ)*((2:ℝ)⁻¹^n))^2*((2:ℝ)⁻¹^(4*n)) = 1 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul,pow_mul,←mul_pow,←pow_mul,mul_comm n, pow_mul,
    ←mul_pow]
  norm_num

lemma net_growth (n : ℕ) :
    (↑((2:ℕ)^(3*n)) : ℝ)*((2:ℝ)⁻¹^n)^2 = 2^n := by
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul,←pow_mul (2:ℝ)⁻¹,mul_comm n,pow_mul (2:ℝ)⁻¹,←mul_pow]
  norm_num

theorem block_limit (A B : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2*(3*A*(B*(n:ℝ)^2))+1 < 2^n := by
  have ht (k : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)
  have hu := ((ht 2).const_mul (2*(3*A*B))).add (ht 0)
  rw [mul_zero,zero_add] at hu
  filter_upwards [hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  change 2*(3*A*B)*((n:ℝ)^2/2^n) + (n:ℝ)^0/2^n < 1 at hn
  rw [pow_zero,←mul_div_assoc,←add_div,div_lt_iff₀ (by positivity),one_mul] at hn
  linarith only [hn]


end
end Linnik2.Moor

end

/- MoorResult -/
section
namespace Linnik2.Moor
open Finset Real Filter Function Model
open scoped BigOperators Topology Classical
noncomputable section

variable {G : Type*} {U : Set (G → ℝ)} {f g z w p : G → ℝ}
variable {A B C D ε η δ R L t s : ℝ} {n m K : ℕ}

variable [Fintype G]

lemma Block.replica (h : Block U (w-z) ((2:ℝ)⁻¹^(4*n)))
    (hz : ∀ i, z i ≤ B*(n:ℝ)^2) (hb : 1 ≤ B)
    (hm : mass p ≤ 3) (ha : 0 < A) (hd : ∀ i, |p i| ≤ A * w i)
    (hn : 1 ≤ n) (he : 2*(3*A*(B*(n:ℝ)^2))+1 < 2^n)
    (hs : ∀ g ∈ U, size g ≤ 1) :
    Replica U p ((2:ℝ)⁻¹^n) ((12*A*B+2)*(n:ℝ)^2) := by
  have hi := one_le_pow₀ (Nat.one_le_cast.mpr hn : (1:ℝ) ≤ n) (n:=2)
  have hj := h.reward hz (one_le_mul_of_one_le_of_one_le hb hi) hm ha hd
    (by positivity) (by positivity) (net_error n).le
  obtain ⟨f,hf,hp⟩ := hj.near (he.trans_eq (net_growth n).symm) hs (by positivity)
  exact ⟨f,by linarith only [hi,hf],hp⟩


end
end Linnik2.Moor

end

/- MarinaProbes -/
section
namespace Linnik2.Marina
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean Mast
variable {P₀ : Setting} {Y : Stream} {a₁ : I → Fin k → ℕ}

def row (I : Type*) [Fintype I] (X d k b : ℕ) : Set (ZMod X → ℝ) :=
  {f | ∃ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) ∧ (∀ i j, a i j ≤ b) ∧
    ∃ u : I → ZMod X → ℝ, (∀ i x, |u i x| ≤ 1) ∧ f = weave d a u}

lemma row_cap [NeZero (span d X)] (hf : f ∈ row I X d k b) : f ∈ Cube (ZMod X) 1 := by
  obtain ⟨a,_,_,u,hu,rfl⟩ := hf
  exact weave_bound a hu

lemma row_size [NeZero X] [NeZero (span d X)] (f : ZMod X → ℝ) (hf : f ∈ row I X d k b) :
    size f ≤ 1 := expect_le univ_nonempty fun x _ =>
  (sq_le_sq.mpr (by simpa only [abs_one] using cube.mp (row_cap hf) x :
    |f x| ≤ |(1:ℝ)|)).trans_eq (one_pow 2)

lemma row_pair (hf : f ∈ row I X d k b) (hg : g ∈ row I X d k b) :
    f*g ∈ row (Bool × I) X d k b := by
  obtain ⟨a,ha,hb,u,hu,rfl⟩ := hf
  obtain ⟨c,hc,he,v,hv,rfl⟩ := hg
  let T (p : Bool × I) := if p.1 then a p.2 else c p.2
  let U (p : Bool × I) := if p.1 then u p.2 else v p.2
  refine ⟨T,fun p i => ?_,fun p i => ?_,U,fun p x => ?_,?_⟩
  · unfold T;split;exact ha ..;exact hc ..
  · unfold T;split;exact hb ..;exact he ..
  · unfold U;split;exact hu ..;exact hv ..
  funext x
  simp only [Pi.mul_apply,weave,Fintype.prod_prod_type,Fintype.prod_bool,T,U,↓reduceIte,
    Bool.false_eq_true]


end
end Linnik2.Marina

end

/- MarinaSmall -/
section
namespace Linnik2.Marina
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean Mast
variable {P₀ : Setting} {Y : Stream} {a₁ : I → Fin k → ℕ}

theorem coarse [DecidableEq I] [Nonempty I] (hd : 0 < d) (b k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ W : ℕ, ∀ᶠ X : ℕ in atTop, ∀ [NeZero X], W ∣ X →
      ∀ f ∈ row I X d (k+1) b, |pair
        (unitMask W X-unitMask (hub W (strideBase I ^t)) X) f| ≤ 2*(2:ℝ)⁻¹^t := by
  filter_upwards [wheel_bound I hd,
    (tendsto_pow_atTop_atTop_of_one_lt (strideBase_big I)).eventually
      (eventually_ge_atTop (b*2))] with t ht hb
  intro W
  filter_upwards [ht W,(span_grows hd).eventually_ge_atTop 1] with X hx hX
  intro _ hw f hf
  let : NeZero (span d X) := ⟨(Nat.succ_le_iff.mp hX).ne'⟩
  obtain ⟨a,ha,ha',u,hu,rfl⟩ := hf
  have h := hx hw (fun i => a i 0) (fun i => ha i 0) (fun i =>
    (Nat.mul_le_mul_right 2 (ha' i 0)).trans hb)
    (fun i => fullTest X d (fun j : Fin k => a i j.succ) (u i))
    (fun i => fullTest_bound _ (hu i))
  simp only [Model.pair,Pi.sub_apply,weave,full_head]
  exact h


end
end Linnik2.Marina

end

/- MarinaNarrow -/
section
namespace Linnik2.Marina
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean Mast
variable {P₀ : Setting} {Y : Stream} {a₁ : I → Fin k → ℕ}

lemma narrow_read [DecidableEq I] [Nonempty I] (hs : Serves I Y)
    (hd : 0 < d) (hk : 2*exponent (Vertex I) < k) (b : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ f ∈ row I (wheel n.factorial*N) d k b,
        |pair (Y n N - omegaW n.factorial) f| ≤ ε := by
  filter_upwards [hs.adjusted hd hk he,eventually_ge_atTop b] with n ht hb
  filter_upwards [ht] with N h
  intro _ f hf
  obtain ⟨a,ha,ha',u,hu,rfl⟩ := hf
  have hp := h a ha (fun i j => (ha' i j).trans hb) u hu 1
    (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
  simpa only [Pi.one_apply,one_mul,Model.pair,weave,Pi.sub_apply] using hp

lemma factor_budget (ht : 2 ≤ t) :
    2*((2:ℝ)⁻¹^(6*t)) + 2*(2*(2:ℝ)⁻¹^(6*t)) ≤ (2:ℝ)⁻¹^(4*t) := by
  have h : (2:ℝ)⁻¹^(2*t) ≤ ((2:ℝ)⁻¹)^4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [show 6*t = 2*t+4*t by omega,pow_add]
  linarith only [mul_le_mul_of_nonneg_right h
    (by positivity : (0:ℝ) ≤ (2:ℝ)⁻¹^(4*t)),show (0:ℝ) ≤ (2:ℝ)⁻¹^(4*t) by positivity]


end
end Linnik2.Marina

end

/- MarinaBlock -/
section
namespace Linnik2.Marina
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean Mast
variable {P₀ : Setting} {Y : Stream} {a₁ : I → Fin k → ℕ}

def sector (I : Type*) [Fintype I] (W X t : ℕ) :=
  unitMask (hub W (strideBase (Bool × I) ^(6*t))) X

def upper (I : Type*) [Fintype I] (C : ℝ) :=
  1+72*roof C (strideBase (Bool × I))^2

lemma upper_ge (I : Type*) [Fintype I] (C : ℝ) : 1 ≤ upper I C := by
  unfold upper
  exact le_add_of_nonneg_right (by positivity)

lemma sector_bound (I : Type*) [Fintype I] (hr : Recip C) (ht : 1 ≤ t) (W : ℕ) (x : ZMod X) :
    (sector I W X t+sector I W X t) x ≤ upper I C*(t:ℝ)^2 := by
  have h := level_size (Bool × I) hr (by omega : 0 < 6*t) W x
  push_cast at h
  rw [Pi.add_apply,upper,sector]
  linarith only [h,sq_nonneg (t:ℝ)]

lemma combined [NeZero X] {u : ZMod X → ℝ} (ht : 2 ≤ t)
    (hy : |Model.pair (u-g) f| ≤ 2*(2:ℝ)⁻¹^(6*t))
    (hz : |Model.pair (g-z) f| ≤ 2*(2:ℝ)⁻¹^(6*t)) :
    |Model.pair (u+g-(z+z)) f| ≤ (2:ℝ)⁻¹^(4*t) := by
  simp only [Model.pair,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,
    expect_sub_distrib,expect_add_distrib,abs_le] at *
  constructor <;> linarith only [hy,hz,factor_budget ht]


end
end Linnik2.Marina

end

/- MarinaDouble -/
section
namespace Linnik2.Marina
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean Mast
variable {P₀ : Setting} {Y : Stream} {a₁ : I → Fin k → ℕ}

theorem doubled [DecidableEq I] [Nonempty I] (hs : Serves (Bool × I) Y)
    (hd : 0 < d) (hk : 2*exponent (Vertex (Bool × I)) < k+1) (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      let z := sector I (wheel n.factorial) (wheel n.factorial*N) t
      Moor.Block (row I (wheel n.factorial*N) d (k+1) b)
        (Y n N+omegaW n.factorial-(z+z)) ((2:ℝ)⁻¹^(4*t)) := by
  filter_upwards [(dilation (show 0 < 6 by decide)).eventually
    (coarse (I:=Bool × I) hd b k),eventually_ge_atTop 2] with t ht ht'
  filter_upwards [narrow_read hs hd hk b
    (by positivity : 0 < 2*(2:ℝ)⁻¹^(6*t))] with n hn
  filter_upwards [hn,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    (ht (wheel n.factorial))] with N h₁ h₂
  intro _
  dsimp only
  intro f hf g hg
  have hx := row_pair hf hg
  have hf' := h₂ (dvd_mul_right _ _) _ hx
  rw [show unitMask (wheel n.factorial) (wheel n.factorial*N) = omegaW n.factorial from
    funext fun x => (level_raw n x).trans (wheelRaw_eq x)] at hf'
  exact combined ht' (h₁ _ hx) hf'


end
end Linnik2.Marina

end

/- MarinaWide -/
section
namespace Linnik2.Marina
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean Mast
variable {P₀ : Setting} {Y : Stream} {a₁ : I → Fin k → ℕ}

lemma ample_read [DecidableEq I] (hj : P₀.first ≤ j) (hs : Serves I (P₀.narrow j)) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x : Dom n N,
      |P₀.wide n N x-omegaW n.factorial x| ≤
        (1+Setting.fee j)*(P₀.narrow j n N x+omegaW n.factorial x) := by
  filter_upwards [(P₀.linear Unit).nn,hs.nn] with n h₁ h₂
  filter_upwards [h₁,h₂,P₀.wide_le hj n] with N hw hn ht
  intro _ x
  have hp : 0 ≤ omegaW n.factorial x := scale_nn ..
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (hw x),abs_of_nonneg hp]
  linarith only [ht x,hn x,mul_nonneg (Setting.fee_pos j).le hp]


end
end Linnik2.Marina

end

/- MarinaResult -/
section
namespace Linnik2.Marina
open Finset Real Filter Function Wheel Sieve Sieve.Shell Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong Cubes.Full.Strong.Origin
open scoped BigOperators Topology Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h w q l H p W : ℕ} {f g z : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ} {v : I → ℕ} {s : I → ℤ} {F : ℤ → ℝ}
variable {S T : Finset ℕ}
open Pier GridCS
variable {a u t y M P : ℕ}
open Model Skew.Band.Mean Mast
variable {P₀ : Setting} {Y : Stream} {a₁ : I → Fin k → ℕ}

theorem replica [DecidableEq I] [Nonempty I] (p : Setting) (hd : 0 < d)
    (hk : 2*exponent (Vertex (Bool × I)) < k+1) (b : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Moor.Replica (row I (wheel n.factorial*N) d (k+1) b)
        (p.wide n N-omegaW n.factorial) ((2:ℝ)⁻¹^t) (D*(t:ℝ)^2) := by
  obtain ⟨j,hj,hs⟩ := (p.arbitrary (Bool × I)).exists
  obtain ⟨C,hr⟩ := recip
  have ha : 0 < 1+Setting.fee j := add_pos zero_lt_one (Setting.fee_pos j)
  have hb := upper_ge I C
  refine ⟨12*(1+Setting.fee j)*upper I C+2,by positivity,?_⟩
  filter_upwards [doubled hs hd hk b,Moor.block_limit (1+Setting.fee j) (upper I C),
    eventually_ge_atTop 1] with t ht hδ h₁
  filter_upwards [ht,(p.linear Unit).mass_bound,ample_read hj hs] with n hn hm hl
  filter_upwards [hn,hm,hl,(dilation (wheel_pos (Nat.factorial_pos n))).eventually
    ((span_grows hd).eventually_ge_atTop 1)] with N he hₘ hₗ hS
  intro _
  let : NeZero (span d (wheel n.factorial*N)) := ⟨by omega⟩
  exact he.replica (sector_bound I hr h₁ _) hb hₘ ha hₗ h₁ hδ row_size


end
end Linnik2.Marina

end

/- InletDrift -/
section
namespace Linnik2.Inlet
open Finset Real Filter Function Wheel Sieve Cubes Cubes.AP Cubes.Full Cubes.Full.Half Cubes.Full.Strong
open scoped BigOperators Topology Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]
variable {X d b k n N m j r h t q l H p W : ℕ} {f g z v : ZMod X → ℝ}
variable {A B C D ε η δ R L : ℝ}
open Pier GridCS Model Skew.Band.Mean Mast Marina Spectral
variable {P₀ : Setting} {Y : Stream} {U : Set (ZMod X → ℝ)}

def Stable (U : Set (ZMod X → ℝ)) : Prop :=
  ∀ f ∈ U, ∀ y : ZMod X, (fun x => f (x+y)) ∈ U

lemma row_stable (I : Type*) [Fintype I] (X d k b : ℕ) : Stable (row I X d k b) := by
  intro f hf y
  obtain ⟨a,ha,hb,u,hu,rfl⟩ := hf
  refine ⟨a,ha,hb,(fun i x => u i (x+y)),fun i _ => hu i _,?_⟩
  funext x
  simp only [weave,full_move]

variable [NeZero X]

def Near (U : Set (ZMod X → ℝ)) (g : ZMod X → ℝ) (ε : ℝ) :=
  ∀ f ∈ U, |pair g f| ≤ ε

lemma shift_pair (v : I → ZMod X) (g f : ZMod X → ℝ) :
    pair (shift v g) f = 𝔼 i, pair g (fun x => f (x+(-v) i)) := by
  rw [pair_symm,pair_adj]
  simp only [pair,shift_at,mul_expect]
  rw [expect_comm]

lemma Near.drift [Nonempty I] (he : Near U g ε) (hu : Stable U) (v : I → ZMod X) :
    Near U (shift v g) ε := by
  intro f hf
  rw [shift_pair]
  exact (abs_expect_le univ _).trans (expect_le univ_nonempty fun i _ =>
    he _ (hu f hf _))


end
end Linnik2.Inlet

end
