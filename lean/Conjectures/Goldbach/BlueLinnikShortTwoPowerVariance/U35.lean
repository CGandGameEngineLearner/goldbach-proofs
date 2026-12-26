import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U34
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger035 for the common LinnikFiveUnconditional environment.

/- MeshVariation -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {K : Type*} [Fintype K] [Nonempty K] [Nonempty J] {e : K → J}

def Near (e : K → J) (ε : ℝ) :=
  ∀ f : J → ℝ, (∀ j, |f j| ≤ 1) → |(𝔼 j, f j) - (𝔼 l, f (e l))| ≤ ε

def mixAt (e : K → J) (s : Finset I) (t : I → J × K) (i : I) :=
  if i ∈ s then e (t i).2 else (t i).1

omit [Fintype I] in
lemma Near.fixed (he : Near e ε) (f : (I → J) → ℝ) (hf : ∀ t, |f t| ≤ 1)
    (s : Finset I) (i : I) (hi : i ∉ s) (t : I → J × K) :
    |(𝔼 z, f (mixAt e s (update t i z))) -
      (𝔼 z, f (mixAt e (insert i s) (update t i z)))| ≤ ε := by
  have h (z : J × K) : mixAt e s (update t i z) = update (mixAt e s t) i z.1 := by
    funext l
    by_cases hx : l = i
    · simp [hx,mixAt,hi]
    · simp [mixAt,update_of_ne hx]
  have g (z : J × K) :
      mixAt e (insert i s) (update t i z) = update (mixAt e s t) i (e z.2) := by
    funext l
    by_cases hx : l = i
    · simp [hx,mixAt]
    · simp [mixAt,hx]
  simp only [pair_average,h,g,expect_const univ_nonempty]
  exact he (fun j => f (update (mixAt e s t) i j)) (fun _ => hf _)

lemma Near.mixed (he : Near e ε) (f : (I → J) → ℝ) (hf : ∀ t, |f t| ≤ 1)
    (s : Finset I) :
    |(𝔼 t, f (mixAt e ∅ t)) - (𝔼 t, f (mixAt e s t))| ≤ s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add ih ?_)
    rw [GridCS.resample i,GridCS.resample i (fun t => f (mixAt e (insert i s) t)),
      ←expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty (fun t _ => he.fixed f hf s i hi t))

lemma Near.array (he : Near e ε) (I : Type*) [Fintype I] [DecidableEq I] :
    Near (fun t : I → K => (e ∘ t)) (Fintype.card I * ε) := by
  intro f hf
  let q := Equiv.arrowProdEquivProdArrow I (fun _ => J) (fun _ => K)
  have ha (g : (I → J × K) → ℝ) :
      (𝔼 t, g t) = 𝔼 u, 𝔼 v, g (q.symm (u,v)) :=
    (Fintype.expect_equiv q.symm (fun p => g (q.symm p)) g (fun _ => rfl)).symm.trans
      (pair_average (fun p => g (q.symm p)))
  have h₁ (u : I → J) (v : I → K) : mixAt e ∅ (q.symm (u,v)) = u :=
    funext fun i => by simp only [mixAt,notMem_empty,↓reduceIte]; rfl
  have h₂ (u : I → J) (v : I → K) : mixAt e univ (q.symm (u,v)) = e ∘ v :=
    funext fun i => by simp only [mixAt,mem_univ,↓reduceIte]; rfl
  have H := he.mixed f hf univ
  rw [ha,ha (fun t => f (mixAt e univ t))] at H
  simpa only [h₁,h₂,expect_const univ_nonempty,card_univ] using H


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshLength -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

lemma near_prefix [NeZero m] [NeZero M] (hm : m ≤ M)
    (hd : 2 * (↑(M-m:ℕ):ℝ) * 1 ≤ ε * M) :
    Near (Fin.castLE hm) ε := by
  intro f hf
  let g : ℕ → ℝ := fun j => f (Fin.ofNat M j)
  have h₁ (j : Fin M) : g j.val = f j := by
    unfold g
    rw [show Fin.ofNat M j.val = j by ext; exact Nat.mod_eq_of_lt j.isLt]
  have h₂ (j : Fin m) : g j.val = f (Fin.castLE hm j) := h₁ (Fin.castLE hm j)
  simpa only [h₁,h₂] using prefix_delta g (fun _ => hf _) hm hd

def cut (hm : m ≤ M) (z : WordSpace m k) := Fin.castLE hm ∘ z

lemma rows_near (I : Type*) [Fintype I] [DecidableEq I] (k : ℕ)
    (hd : 0 < d) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ hm : span (d*b) X*b ≤ span d X,
      Near (fun t : I → WordSpace (span (d*b) X*b) k => cut hm ∘ t) ε := by
  let D := (Fintype.card I:ℝ) * k
  have hD : 0 ≤ D := by unfold D; positivity
  let δ := ε/(D+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (span_grows hd)
  filter_upwards [(span_grows (Nat.mul_pos hd hb)).eventually_ge_atTop 1,
    (span_grows hd).eventually_ge_atTop 1,ht.eventually_ge_atTop (2*b/δ)]
    with X ha hm hc
  let : NeZero (span (d*b) X*b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let : NeZero (span d X) := ⟨Nat.ne_of_gt hm⟩
  obtain ⟨hu,hl⟩ := stride_compare hd hb X
  have hv : 2 * (↑(span d X-span (d*b) X*b:ℕ):ℝ)*1 ≤ δ*(span d X:ℝ) := by
    have e : 2*(b:ℝ) ≤ (span d X:ℝ)*δ := (div_le_iff₀ hδ).mp hc
    rw [mul_one,mul_comm δ]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) zero_le_two).trans e
  have H := ((near_prefix hu hv).array (Fin k)).array I
  rw [Fintype.card_fin,←mul_assoc] at H
  refine ⟨hu,?_⟩
  intro f hf
  exact (H f hf).trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (show (0:ℝ) ≤ 1 from zero_le_one)) hδ.le).trans_eq (mul_div_cancel₀ ε (by positivity)))


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshCut -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {a : I → Fin k → ℕ}
variable {u : I → ZMod X → (I → WordSpace M k) → ℝ}

def trim (h₀ : m ≤ M) (u : I → ZMod X → (I → WordSpace M k) → ℝ)
    (i : I) (x : ZMod X) (t : I → WordSpace m k) := u i x (cut h₀ ∘ t)

omit [Fintype I] [DecidableEq I] in
lemma Ready.trim (hu : Ready (columns _ _ d a) u) (h₀ : m ≤ M) :
    Ready (columns _ _ d a) (Mesh.trim h₀ u) := by
  refine ⟨?_,fun _ _ _ => hu.2 _ _ _⟩
  intro i x y t s hz he
  exact hu.1 i x y _ _ (fun j hj => congrArg (cut h₀) (hz j hj)) he

lemma Ready.change (hu : Ready (columns _ _ d a) u) (h₀ : m ≤ M)
    (hh : Near (fun t : I → WordSpace m k => cut h₀ ∘ t) ε)
    (hf : f ∈ Cube (ZMod X) 1) (x : ZMod X) :
    |(f*observe u) x - (f*observe (Mesh.trim h₀ u)) x| ≤ ε := by
  rw [Pi.mul_apply,Pi.mul_apply,←mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hf x)).trans ?_
  refine hh (fun t => ∏ i, u i x t) fun t => ?_
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hu.2 i _ _)


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshDeep -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

def Clipped (I : Type*) [Fintype I] [DecidableEq I] (n N d k : ℕ) [NeZero N]
    (w : Dom n N → ℝ) (ε : ℝ) :=
  ∀ a : I → Fin k → ℕ, (∀ i j, 0 < a i j) → (∀ i j, a i j ≤ n) →
    ∀ u : I → Dom n N → (I → WordSpace (span d (wheel n.factorial*N)) k) → ℝ,
      Ready (columns _ _ d a) u →
      ∀ v ∈ Cube (Dom n N) 1, Invariant (wheel n.factorial) v →
        |pair w (v * observe u)| ≤ ε

theorem deep [Nonempty I] (hY : Serves I Y) (hd : 0 < d)
    (hk : 2*exponent (Vertex I) < k) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Clipped I n N d k (Y n N - omegaW n.factorial) ε := by
  filter_upwards [hY.volume k hk _ (pow_pos (half_pos he) (2^Fintype.card I)),
    hY.mass_bound,eventually_ge_atTop d] with n hn hw hl
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hd hl
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos n : 0 < d*b)
  let : NeZero b := ⟨hb'.ne'⟩
  have hc := rows_near I k hd hb' (show 0 < ε/6 by positivity)
  rw [←hb] at hc
  have hp := Nat.factorial_pos n
  have h₀ := wheel_pos hp
  filter_upwards [hn,hw,span_fit I h₀ hp (n*2^n.factorial) k,(dilation h₀).eventually hc]
    with N hV hm hg hX
  intro _ a ha ha' u hu v hv hi
  obtain ⟨m,hx⟩ := hX
  have h₁ := price_sup hm (hu.change m hx hv)
  obtain ⟨V,hV',hV''⟩ := hV
  rw [hV'] at h₁ ⊢
  have h₂ := (hu.trim m).wheel hb.symm hp hV'' (half_pos he).le hg.2
    (valid_multi hd hb.symm a ha ha') hv hi
  exact h₁.trans ((add_le_add h₂ le_rfl).trans_eq (by ring))


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshSeries -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {G : Type} [AddCommGroup G]
variable {U V : (G → ℝ) → (G → ℝ)} {A L : ℝ}

def Series (U : (G → ℝ) → (G → ℝ)) (A : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℝ) (t : ι → G),
    ∑ i, |b i| ≤ A ∧ ∀ f x, U f x = ∑ i, b i * f (x + t i)

lemma Series.basic (G : Type) [AddCommGroup G] : Series (id : (G → ℝ) → G → ℝ) 1 :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => 0,by simp,by simp⟩

lemma Series.zero (G : Type) [AddCommGroup G] : Series (fun _ : G → ℝ => (0 : G → ℝ)) 0 :=
  ⟨Unit,inferInstance,fun _ => 0,fun _ => 0,by simp,by simp⟩

lemma Series.shift (J : Type) [Fintype J] [Nonempty J] (a : J → G) :
    Series (Model.shift a) 1 := by
  refine ⟨J,inferInstance,fun _ => (↑(Fintype.card J):ℝ)⁻¹,a,?_,?_⟩
  · simp [mul_inv_cancel₀,(show (Fintype.card J:ℝ) ≠ 0 by positivity)]
  intro f x
  rw [Model.shift_at,Fintype.expect_eq_sum_div_card,div_eq_mul_inv,←mul_sum,mul_comm]

lemma Series.plus (hu : Series U A) (hv : Series V L) :
    Series (fun f => U f + V f) (A+L) := by
  obtain ⟨ι,hι,b,t,hb,ht⟩ := hu
  obtain ⟨κ,hκ,c,s,hc,hs⟩ := hv
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim b c,Sum.elim t s,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    exact add_le_add hb hc
  intro f x
  simp only [Fintype.sum_sum_type,Pi.add_apply,ht,hs,Sum.elim_inl,Sum.elim_inr]

lemma Series.neg (hu : Series U A) : Series (fun f => -U f) A := by
  obtain ⟨ι,hι,b,t,hb,ht⟩ := hu
  exact ⟨ι,hι,-b,t,by simpa,fun f x => by simp [ht]⟩


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshSeriesOp -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {G : Type} [AddCommGroup G]
variable {U V : (G → ℝ) → (G → ℝ)} {A L : ℝ}

lemma Series.nn (hu : Series U A) : 0 ≤ A := by
  obtain ⟨_,_,_,_,hb,_⟩ := hu
  exact (sum_nonneg fun _ _ => abs_nonneg _).trans hb

lemma Series.raiseTo (hu : Series U A) (h : A ≤ L) : Series U L := by
  obtain ⟨ι,hι,b,t,hb,ht⟩ := hu
  exact ⟨ι,hι,b,t,hb.trans h,ht⟩

lemma Series.sub (hu : Series U A) (hv : Series V L) :
    Series (fun f => U f - V f) (A+L) := by
  simpa only [sub_eq_add_neg] using hu.plus hv.neg

lemma Series.comp (hu : Series U A) (hv : Series V L) :
    Series (fun f => U (V f)) (A*L) := by
  have hA := hu.nn
  obtain ⟨ι,hι,b,t,hb,ht⟩ := hu
  obtain ⟨κ,hκ,c,s,hc,hs⟩ := hv
  refine ⟨ι × κ,inferInstance,fun i => b i.1 * c i.2,fun i => t i.1 + s i.2,?_,?_⟩
  · simp only [Fintype.sum_prod_type,abs_mul,←mul_sum,←sum_mul]
    exact mul_le_mul hb hc (by positivity) hA
  intro f x
  simp only [ht,hs,Fintype.sum_prod_type,mul_sum,mul_assoc,add_assoc]

lemma Series.cube (hu : Series U A) {f : G → ℝ} (hf : f ∈ Model.Cube G R) :
    U f ∈ Model.Cube G (A*R) := by
  obtain ⟨ι,hι,b,t,hb,ht⟩ := hu
  refine Model.cube.mpr fun x => ?_
  rw [ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb ((abs_nonneg _).trans (Model.cube.mp hf x)))
  rw [sum_mul]
  exact sum_le_sum fun _ _ => by rw [abs_mul]; gcongr; exact Model.cube.mp hf _


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshMatch -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {G : Type} [AddCommGroup G]
variable {U V : (G → ℝ) → (G → ℝ)} {A L : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {a : ι → G} {w v u : G → ℝ}

def Match (a : ι → G) (w v : G → ℝ) :=
  (∀ x, 0 ≤ w x) ∧ (∀ x, 0 ≤ v x) ∧ ∀ x j, v (x+a j) = w x

def miss (a : ι → G) (f : G → ℝ) := f - shift (-a) (shift a f)

omit [Fintype ι] [Nonempty ι] in
lemma Match.rev (hv : Match a w v) : Match (-a) v w := by
  refine ⟨hv.2.1,hv.1,fun x j => ?_⟩
  rw [←hv.2.2 _ j,Pi.neg_apply,neg_add_cancel_right]

lemma Match.bias (hv : Match a w v) : shift a v = w := by
  funext x
  simp only [shift_at,hv.2.2,expect_const univ_nonempty]

omit [Nonempty ι] in
lemma Match.product (hv : Match a w v) (g : G → ℝ) : shift a (v*g) = w * shift a g := by
  funext x
  simp only [shift_at,Pi.mul_apply,hv.2.2,mul_expect]

variable [Fintype G]

lemma Match.rebate (hv : Match a w v) (g : G → ℝ) :
    wsize w (shift a g) ≤ wsize v g := hv.rev.bias ▸ shift_energy a hv.1 g

lemma Match.less (hv : Match a w v) (g : G → ℝ) :
    wsize v (miss a g) + wsize w (shift a g) ≤ wsize v g := by
  let s := shift a g
  have h : Model.pair g (v*shift (-a) s) = wsize w s := by
    rw [←hv.rev.product,pair_adj,neg_neg]
    change Model.pair (w*s) s = _
    simp only [Model.pair,wsize,Pi.mul_apply,sq,mul_assoc]
  have e : wsize v (miss a g) =
      wsize v g + wsize v (shift (-a) s) - 2*Model.pair g (v*shift (-a) s) := by
    simp only [wsize,miss,s,Model.pair,Pi.sub_apply,Pi.mul_apply,←expect_add_distrib,mul_expect,
      ←expect_sub_distrib]
    refine expect_congr rfl fun x _ => ?_
    ring
  rw [e,h]
  change _ + wsize w s ≤ _
  linarith only [hv.rev.rebate s]

lemma Match.mono (hv : Match a w v) (g : G → ℝ) :
    wsize w (shift a (miss a g)) ≤ wsize w (shift a g) := by
  have h : shift a (miss a g) = miss (-a) (shift a g) := by
    simp only [miss,neg_neg,map_sub]
  rw [h]
  exact (le_add_of_nonneg_right (wsize_nn hv.2.1 _)).trans (hv.rev.less _)

lemma Match.pay (hv : Match a w v) (g : G → ℝ) (m : ℕ) :
    wsize v ((miss a)^[m] g) + m*wsize w (shift a ((miss a)^[m] g)) ≤ wsize v g := by
  induction m with
  | zero => simp
  | succ m ih =>
    let p := (miss a)^[m] g
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul]
    change wsize v (miss a p) + _ ≤ _
    have hj := mul_le_mul_of_nonneg_left (hv.mono p) (Nat.cast_nonneg m (α:=ℝ))
    rw [add_comm ((m:ℝ)*_),←add_assoc]
    exact (add_le_add ((add_le_add le_rfl (hv.mono p)).trans (hv.less p)) hj).trans ih


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshRepair -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {G : Type} [AddCommGroup G]
variable {U V : (G → ℝ) → (G → ℝ)} {A L : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {a : ι → G} {w v u : G → ℝ}

lemma Series.miss_pow (a : ι → G) (m : ℕ) :
    Series ((miss a)^[m]) (2^m) := by
  induction m with
  | zero => rw [pow_zero]; exact basic G
  | succ m ih =>
    have hs := (basic G).sub ((Series.shift _ (-a)).comp (Series.shift _ a))
    rw [one_mul,one_add_one_eq_two] at hs
    rw [pow_succ',Function.iterate_succ']
    exact hs.comp ih

lemma repair (a : ι → G) (m : ℕ) :
    ∃ U, Series U (2^m-1) ∧ ∀ g, g-shift a (U g) = (miss a)^[m] g := by
  induction m with
  | zero =>
    rw [pow_zero,sub_self]
    exact ⟨_,Series.zero G,fun g => by simp⟩
  | succ m ih =>
    obtain ⟨U,hU,he⟩ := ih
    have hu := hU.plus ((Series.shift _ (-a)).comp (Series.miss_pow a m))
    rw [one_mul,show (2:ℝ)^m-1+2^m=2^(m+1)-1 by ring] at hu
    refine ⟨_,hu,?_⟩
    intro g
    rw [map_add,←sub_sub,he,Function.iterate_succ_apply',shift_cross]
    rfl

variable [Fintype G]

omit [Fintype G] in
lemma Match.next (hv : Match a w v) : Match a v (shift (-a) v) := by
  refine ⟨hv.2.1,shift_positive _ hv.2.1,?_⟩
  intro x j
  have he (i : ι) : v (x + a j + (-a) i) = v x := by
    simp only [Pi.neg_apply,add_right_comm x (a j),hv.2.2]
    rw [←hv.2.2 _ i,neg_add_cancel_right]
  simp only [shift_at,he,expect_const univ_nonempty]

lemma Match.rate (hv : Match a w v) (hm : (𝔼 x, w x) ≤ 1)
    {g : G → ℝ} (hg : g ∈ Cube G R) (hl : R^2 < m*ε) (he : 0 < ε) :
    wsize w (shift a ((miss a)^[m] g)) ≤ ε := by
  have hn := pos_of_mul_pos_left ((sq_nonneg R).trans_lt hl) he.le
  apply le_of_mul_le_mul_left _ hn
  have h₁ := (le_add_of_nonneg_left (wsize_nn hv.2.1 _)).trans (hv.pay g m)
  have h₂ := wsize_bounded hv.2.1 hg
  have hb : (𝔼 x, v x) ≤ 1 := by rwa [←shift_avg a,hv.bias]
  exact h₁.trans (h₂.trans ((mul_le_of_le_one_left (sq_nonneg R) hb).trans hl.le))


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshUniform -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {a : ι → ZMod X} {w v u : ZMod X → ℝ}

def Reach (a : ι → ZMod X) [NeZero X] (k : ℕ) (R ε A : ℝ) :=
  ∃ U, Series U A ∧ ∀ w v, Match a w v → (𝔼 x, w x) ≤ 1 →
    ∀ g ∈ Cube (ZMod X) R, wsize w (shift a g - (shift a)^[k+1] (U g)) ≤ ε

lemma Reach.lift [NeZero X] {A : ℝ} (ht : Reach a k ((2^m-1)*R) (ε/4) A)
    (hl : R^2 < m*(ε/4)) (he : 0 < ε) :
    Reach a (k+1) R ε (A*(2^m-1)) := by
  obtain ⟨V,hV,hv⟩ := ht
  obtain ⟨U,hU,hU'⟩ := repair a m
  refine ⟨_,hV.comp hU,?_⟩
  intro w v hw hw₀ g hg
  have h₁ : wsize w (shift a g - shift a (shift a (U g))) ≤ ε/4 := by
    rw [←map_sub,hU']
    exact hw.rate hw₀ hg hl (by positivity)
  have h₂ := hv _ _ hw.next (by rwa [←shift_avg a,hw.bias]) _ (hU.cube hg)
  have h₃ := (hw.rebate _).trans h₂
  rw [map_sub] at h₃
  rw [Function.iterate_succ_apply']
  refine (wsize_path hw.1 _ (shift a (shift a (U g))) _).trans ?_
  linarith only [h₁,h₃]

theorem uniform (k : ℕ) (R : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {X : ℕ} [NeZero X] {ι : Type} [Fintype ι] [Nonempty ι]
      (a : ι → ZMod X), Reach a k R ε A := by
  induction k generalizing ε R with
  | zero =>
    refine ⟨1,zero_le_one,?_⟩
    intro X _ ι _ _ a
    exact ⟨_,Series.basic _,fun _ _ _ _ _ _ => by simpa [wsize] using he.le⟩
  | succ k ih =>
    obtain ⟨m,hm⟩ := exists_nat_gt (R^2/(ε/4))
    obtain ⟨A,hA,hv⟩ := ih ((2^m-1)*R) (show 0 < ε/4 by positivity)
    have hg : 0 ≤ (2:ℝ)^m-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    refine ⟨_,mul_nonneg hA hg,?_⟩
    intro X _ ι _ _ a
    exact (hv a).lift ((div_lt_iff₀ (by positivity)).mp hm) he


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshRay -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {A : ℝ}

lemma ray_add (q X h : ℕ) (i : Fin (span q.factorial X)) :
    ray X q.factorial h i = (wheel q.factorial:ZMod X) *
      (↑(AP.atom q.factorial (h*2) i.val) : ZMod X) + ↑(h*2:ℕ) := by
  have e := atom_eq q.factorial (show 2 ∣ h*2 from dvd_mul_left _ _) i.val
  rw [ray,pow_succ,mul_comm _ 2,←mul_assoc,←e,Nat.cast_add,Nat.cast_mul (wheel q.factorial)]

lemma match_ray [NeZero X] (hq : wheel q.factorial ∣ X) (h : ℕ) :
    Match (ray X q.factorial h) (wheelRaw q X) (fun x => wheelRaw q X (x-↑(h*2:ℕ))) := by
  refine ⟨raw_nn _ _,fun _ => raw_nn _ _ _,fun x i => ?_⟩
  simp only [ray_add,←add_assoc,add_sub_cancel_right]
  exact raw_inv hq _ _

def Approx (a : J → ZMod X) (w : ZMod X → ℝ) [NeZero X] (k : ℕ) (A ε : ℝ) :=
  ∃ U, Series U A ∧ ∀ f ∈ Cube (ZMod X) 1, wsize w (shift a f-(shift a)^[k] (U f)) ≤ ε

lemma get_approx (hk : 0 < k) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (X q h : ℕ) [NeZero X] [NeZero (span q.factorial X)],
      wheel q.factorial ∣ X → Approx (ray X q.factorial h) (wheelRaw q X) k A ε := by
  obtain ⟨A,hA,hu⟩ := uniform (k-1) 1 he
  refine ⟨A,hA,?_⟩
  intro X q h _ _ hq
  obtain ⟨U,hU,h⟩ := hu (ray X q.factorial h)
  rw [Nat.sub_add_cancel hk] at h
  exact ⟨U,hU,h _ _ (match_ray hq _) (raw_mean hq).le⟩


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshBuild -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {A L : ℝ} {U : (ZMod X → ℝ) → (ZMod X → ℝ)}
variable {ι : Type} [Fintype ι] {a : ι → ZMod X}

omit [Fintype ι] in
lemma build_sum (b : ι → ℝ) {u : ι → ZMod X → ℝ}
    (hu : ∀ i, Built n d h k l (u i) A) (s : Finset ι) :
    Built n d h k l (fun x => ∑ i ∈ s, b i * u i x) ((∑ i ∈ s, |b i|)*A) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,zero_mul]
    exact Reef.free _ _ _ _ _ le_rfl
  | @insert i s hi ih =>
    simp only [sum_insert hi,add_mul]
    exact (Built.scale (b i) (hu i)).plus ih

lemma Series.on_build (hs : Series U L) (hf : Built n d h k l f A) :
    Built n d h k l (U f) (L*A) := by
  obtain ⟨ι,hι,b,t,hb,ht⟩ := hs
  rw [show U f = _ from funext (ht f)]
  have h₀ := build_sum b (fun i => Shoal.translate hf le_rfl (t i)) univ
  exact Reef.raise h₀ (mul_le_mul_of_nonneg_right hb hf.nn)

lemma build_shift [Nonempty ι] (a : ι → ZMod X)
    (hf : Built n d h k l f A) : Built n d h k l (shift a f) A := by
  simpa only [one_mul] using (Series.shift _ a).on_build hf

lemma build_error [Nonempty ι] (a : ι → ZMod X) (m : ℕ)
    (hs : Series U L) (hf : Built n d h k l f 1) :
    Built n d h k l (shift a f-(shift a)^[m] (U f)) (1+L) := by
  have he : Built n d h k l ((shift a)^[m] (U f)) L := by
    induction m with
    | zero => simpa only [iterate_zero_apply,mul_one] using hs.on_build hf
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact build_shift _ ih
  have hp := (build_shift a hf).plus (Built.scale (-1) he)
  simpa only [neg_one_smul,←sub_eq_add_neg,abs_neg,abs_one,one_mul] using hp

lemma build_widen (hf : Built q d h k l f A) (hq : q ≤ n) :
    Built n d h k l f A := by
  simpa only [show moveBy 0 f = f from funext fun x => by simp [moveBy] ] using
    Shoal.translate hf hq 0

lemma build_degree [NeZero (span d X)] (hf : Built n d h k l f A) (hl : l ≤ m) :
    Built n d h k m f A := by
  induction m,hl using Nat.le_induction with
  | base => exact hf
  | succ m _ ih => simpa only [one_mul] using (Reef.thin_one n k h).attach ih


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshCharge -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l i j : ℕ} {A L : ℝ} {U : (ZMod X → ℝ) → (ZMod X → ℝ)}
variable {u v p z w χ : ZMod X → ℝ} [NeZero X]

lemma abs_pair (hP : Model.mass p ≤ 3) (hχ : χ ∈ Cube (ZMod X) 1) (f : ZMod X → ℝ) :
    |pair p (χ*f)|^2 ≤ 3*wsize (fun x => |p x|) f := by
  let z := fun x => |p x|
  have h : |pair p (χ*f)| ≤ pair (z*1) (fun x => |f x|) := by
    refine (abs_expect_le _ _).trans (expect_le_expect fun x _ => ?_)
    simp only [Pi.mul_apply,Pi.one_apply,mul_one,abs_mul,z]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (cube.mp hχ x))
      (abs_nonneg _)
  have hz : ∀ x, 0 ≤ z x := fun _ => abs_nonneg _
  have ha := (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (wcs hz _ _)
  have hm : wsize z 1 ≤ 3 := by simpa only [wsize,Model.mass,z,Pi.one_apply,one_pow,mul_one] using hP
  simpa only [wsize,sq_abs] using ha.trans (mul_le_mul_of_nonneg_right hm (wsize_nn hz _))

structure Pays (n q d h k l : ℕ) (D δ : ℝ) (p z v w : ZMod X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  nn : ∀ x, 0 ≤ v x
  upper : ∀ x, p x ≤ D*z x
  total : Model.mass (p-v) ≤ 3
  change : Bill n d h k l (z-v) δ
  back : Bill q d h k l (v-w) δ
  earlier : q ≤ n

theorem Pays.limit (hp : Pays n q d h k l D δ p z v w) (hD : 0 ≤ D)
    (hf : Built q d h k l f A) (ht : wsize w f ≤ η)
    (hu : A^2 * δ ≤ η) (hχ : χ ∈ Cube (ZMod X) 1) :
    |pair (p-v) (χ*f)|^2 ≤ 9*(D+1)*η := by
  have hx : wsize (fun x => |(p-v) x|) f ≤ wsize p f + wsize v f := by
    rw [wsize,wsize,wsize,←expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    rw [Pi.sub_apply,←add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [abs_of_nonneg (hp.pos x),abs_of_nonneg (hp.nn x)] using abs_sub (p x) (v x)
  have hv := hp.back.square hf
  have hz := hp.change.square (build_widen hf hp.earlier)
  have ht₀ : 0 ≤ η := by linarith only [wsize_nn hp.nn f,hv,hu,ht]
  have h₁ : wsize z f ≤ 3*η := by linarith only [hz,hv,hu,ht]
  have h₂ := (wmono hp.upper f).trans (mul_le_mul_of_nonneg_left h₁ hD)
  exact (abs_pair hp.total hχ f).trans (by linarith only [h₂,hx,hv,hu,ht,ht₀])


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshIssued -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l i j : ℕ} {A L : ℝ} {p : Setting}
variable {F H : Dom n N → ℝ}

lemma bill_input [NeZero l] (hY : Serves (Bool × Fin l) Y)
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Bill n d h k l (Y n N - omegaW n.factorial) ε := by
  filter_upwards [hY.adjusted hd hk he,eventually_ge_atTop h] with n hn ht
  filter_upwards [hn] with N hN
  intro _ χ hχ hχ' u hu
  exact hN (fun _ _ => h) (fun _ _ => hh) (fun _ _ => ht) u
    (fun i => cube.mp (hu i)) _ hχ hχ'

theorem issued [NeZero l] [Nonempty I] (hi : Serves I (p.narrow i))
    (hj : Serves (Bool × Fin l) (p.narrow j)) (hij : i ≤ j)
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k)
    (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Pays n q d h k l (Setting.fee j) ε (p.narrow i n N) (p.narrow j n N)
        (omegaW n.factorial) (wheelRaw q _) := by
  filter_upwards [Shoal.stack_change (I:=Bool × Fin l) hd (Nat.zero_lt_of_lt hk) hh he] with q hq
  filter_upwards [bill_input hj hd hh hk he,hi.nn,hi.mass_bound,eventually_ge_atTop q]
    with n hc hp hm hn
  have hdil := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hc,hp,hm,p.narrow_le hij n,hdil.eventually (hq n hn)] with N hN hu hL hz ht
  intro _
  refine ⟨hu,fun _ => scale_nn _ _,hz,hL,hN,?_,hn⟩
  have hr : wheel n.factorial ∣ wheel n.factorial*N := dvd_mul_right _ _
  have hb := (ht hr).bill (show Invariant (wheel q.factorial) (1 : Dom n N → ℝ)
    from fun _ _ => rfl)
  have hq' := (wheel_chain hn).trans hr
  have hx : wheelRaw n (wheel n.factorial*N) = omegaW (N:=N) n.factorial := funext wheelRaw_eq
  simpa only [mul_one,Shoal.weight,Pi.one_apply,abs_one,raw_mean hq',one_mul,hx] using hb


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshSwap -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l i j : ℕ} {A L : ℝ} {p : Setting}
variable {F H : Dom n N → ℝ}

def Swap (q d h k l m : ℕ) (A ε : ℝ) (z : ZMod X → ℝ) [NeZero X] :=
  ∀ b : ℕ, ∃ U, Series U A ∧
    ∀ f, Built q d h k l f 1 → ∀ χ ∈ Cube (ZMod X) 1,
      |pair z (χ*(shift (ray _ q.factorial b) f -
        (shift (ray _ q.factorial b))^[m] (U f)))| ≤ ε

variable {v w u z : ZMod X → ℝ}

lemma Pays.swap [NeZero X] [NeZero (span d X)] [NeZero (span q.factorial X)]
    (hp : Pays n q d h k l D δ v w u (wheelRaw q X))
    (hc : ∀ b, Approx (ray X q.factorial b) (wheelRaw q X) m A η)
    (hD : 0 ≤ D) (he : 0 < ε) (ht : (1+A)^2*δ ≤ η) (hx : 9*(D+1)*η ≤ ε^2) :
    Swap q d h k l m A ε (v-u) := by
  intro b
  obtain ⟨U,hU,hy⟩ := hc b
  refine ⟨U,hU,?_⟩
  intro f hf χ hχ
  apply le_of_pow_le_pow_left₀ (n:=2) two_ne_zero he.le
  exact (hp.limit hD (build_error _ _ hU hf) (hy f hf.cap) ht hχ).trans hx

theorem ready_swap [NeZero l] [Nonempty I] (hi : Serves I (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k)
    (hm : 0 < m) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Swap q d h k l m A ε (p.narrow i n N - omegaW n.factorial) := by
  obtain ⟨j,⟨_,hj⟩,hij⟩ :=
    ((p.arbitrary (Bool × Fin l)).and (eventually_ge_atTop i)).exists
  have hg := Setting.fee_pos j
  let η := ε^2 / (9*(Setting.fee j+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A,hA,ha⟩ := get_approx hm hη
  let δ := η/(1+A)^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [issued hi hj hij hd hh hk hδ] with q hq
  filter_upwards [hq,eventually_ge_atTop q] with n h' hn
  have hy := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [h',hy.eventually ((span_grows hd).eventually_ge_atTop 1),
    hy.eventually ((span_grows (Nat.factorial_pos q)).eventually_ge_atTop 1)] with N hN h₁ h₂
  intro _
  let : NeZero (span d (wheel n.factorial*N)) := ⟨Nat.ne_of_gt h₁⟩
  let : NeZero (span q.factorial (wheel n.factorial*N)) := ⟨Nat.ne_of_gt h₂⟩
  exact (Pays.swap hN (fun b => ha _ q b ((wheel_chain hn).trans (dvd_mul_right _ _)))
    hg.le he (mul_div_cancel₀ _ (by positivity)).le (mul_div_cancel₀ _ (by positivity)).le)


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshReplace -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {G : Type} [AddCommGroup G] {A L : ℝ}
variable {K : Type*} [Fintype K] [Nonempty K] [Nonempty J]
variable {a : I → J → G} {c : I → K → G} {F : (I → G) → ℝ}

def Replaces (a : I → J → G) (c : I → K → G) (F : (I → G) → ℝ) (A ε : ℝ) :=
  ∀ i : I, ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℝ) (s : ι → G),
    ∑ l, |b l| ≤ A ∧ ∀ t : I → G,
      |(𝔼 z, F (update t i (t i+a i z))) -
        ∑ l, b l * (𝔼 y, F (update t i ((t i+s l)+c i y)))| ≤ ε

def read (a : I → J → G) (F : (I → G) → ℝ) (t : I → G) :=
  𝔼 z : I → J, F (fun i => t i + a i (z i))

lemma read_at (a : I → J → G) (F : (I → G) → ℝ) (t : I → G) (i : I) :
    read a F t = 𝔼 z : I → J, 𝔼 y,
      F (update (fun j => t j + a j (z j)) i (t i+a i y)) := by
  unfold read
  rw [GridCS.resample i]
  refine expect_congr rfl fun z _ => expect_congr rfl fun y _ => congrArg F ?_
  funext j
  by_cases h : j=i <;> simp [h]

def mixed (a : I → J → G) (c : I → K → G) (s : Finset I) (i : I) (z : J × K) :=
  if i ∈ s then a i z.1 else c i z.2

lemma read_insert (s : Finset I) (a : I → J → G) (c : I → K → G) (F : (I → G) → ℝ)
    (t : I → G) (i : I) :
    read (mixed a c (insert i s)) F t = 𝔼 z : I → J × K, 𝔼 y : J,
      F (update (fun j => t j + mixed a c s j (z j)) i (t i+a i y)) := by
  rw [read_at _ _ _ i]
  refine expect_congr rfl fun z _ => ?_
  rw [pair_average]
  refine expect_congr rfl fun y _ => ?_
  rw [←expect_const (univ_nonempty (α:=K)) (F _)]
  refine expect_congr rfl fun p _ => congrArg F ?_
  funext j
  by_cases h : j=i <;> simp [h,mixed]


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshAdjust -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {G : Type} [AddCommGroup G] {A L : ℝ}
variable {K : Type*} [Fintype K] [Nonempty K] [Nonempty J]
variable {a : I → J → G} {c : I → K → G} {F : (I → G) → ℝ}

lemma read_other (s : Finset I) (a : I → J → G) (c : I → K → G) (F : (I → G) → ℝ)
    (t : I → G) (i : I) (hi : i ∉ s) (g : G) :
    read (mixed a c s) F (update t i (t i+g)) = 𝔼 z : I → J × K, 𝔼 y : K,
      F (update (fun j => t j + mixed a c s j (z j)) i (t i+g+c i y)) := by
  rw [read_at _ _ _ i]
  refine expect_congr rfl fun z _ => ?_
  rw [pair_average,expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [←expect_const (univ_nonempty (α:=J)) (F _)]
  refine expect_congr rfl fun p _ => congrArg F ?_
  funext j
  by_cases h : j=i <;> simp [h,mixed,hi]

lemma Replaces.adjust (hh : Replaces a c F A ε) (s : Finset I) (i : I) (hi : i ∉ s) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℝ) (u : ι → G),
    ∑ l, |b l| ≤ A ∧ ∀ t : I → G,
      |read (mixed a c (insert i s)) F t -
        ∑ l, b l * read (mixed a c s) F (update t i (t i+u l))| ≤ ε := by
  obtain ⟨ι,hι,b,u,hb,hu⟩ := hh i
  refine ⟨ι,hι,b,u,hb,?_⟩
  intro t
  simp only [read_insert,read_other s a c F t i hi,mul_expect,←expect_sum_comm,
    ←expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro z _
  have H := hu (update (fun j => t j + mixed a c s j (z j)) i (t i))
  simpa only [update_self,update_idem,mul_expect,←expect_sum_comm] using H

lemma Replaces.add_one (hh : Replaces a c F A ε) (s : Finset I) (i : I) (hi : i ∉ s)
    (hL : 0 ≤ L) (hb : ∀ t, |read (mixed a c s) F t| ≤ L) (t : I → G) :
    |read (mixed a c (insert i s)) F t| ≤ ε + A*L := by
  obtain ⟨ι,hι,b,u,hb',hu⟩ := hh.adjust s i hi
  have h := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans (hu t))
  refine h.trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb' hL)
  rw [sum_mul]
  exact sum_le_sum fun _ _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshEnds -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {G : Type} [AddCommGroup G] {A L : ℝ}
variable {K : Type*} [Fintype K] [Nonempty K] [Nonempty J]
variable {a : I → J → G} {c : I → K → G} {F : (I → G) → ℝ}

omit [Nonempty J] [Nonempty K] in
lemma both_blocks (f : (I → J × K) → ℝ) :
    (𝔼 z, f z) = 𝔼 y : I → J, 𝔼 z : I → K, f (fun i => (y i,z i)) := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => J) (fun _ => K)
  exact (Fintype.expect_equiv e.symm (fun p => f (e.symm p)) f (fun _ => rfl)).symm.trans
    (pair_average (fun p => f (e.symm p)))

omit [Nonempty K] in
lemma read_empty (a : I → J → G) (c : I → K → G) (F : (I → G) → ℝ) (t : I → G) :
    read (mixed a c ∅) F t = read c F t := by
  rw [read,both_blocks]
  simp only [mixed,notMem_empty,↓reduceIte,expect_const univ_nonempty]
  rfl

omit [Nonempty J] in
lemma read_full (a : I → J → G) (c : I → K → G) (F : (I → G) → ℝ) (t : I → G) :
    read (mixed a c univ) F t = read a F t := by
  rw [read,both_blocks]
  simp only [mixed,mem_univ,↓reduceIte,expect_const univ_nonempty]
  rfl


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshPlan -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {ok : ℝ → ℝ → Prop}

def Works (s : Finset I) (L ε : ℝ) (P : Finset (ℝ × ℝ)) :=
  ∀ {G : Type} [AddCommGroup G] {J K : Type} [Fintype J] [Fintype K] [Nonempty J] [Nonempty K]
    (a : I → J → G) (c : I → K → G) (F : (I → G) → ℝ),
      (∀ t, |read c F t| ≤ L) → (∀ p ∈ P, Replaces a c F p.1 p.2) →
      ∀ t, |read (mixed a c s) F t| ≤ ε

lemma plan (s : Finset I) (h : ∀ ε, 0 < ε → ∃ A, 0 ≤ A ∧ ok A ε)
    (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∃ P : Finset (ℝ × ℝ), (∀ p ∈ P, ok p.1 p.2) ∧ Works s L ε P := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨ε,he,∅,by simp,?_⟩
    intro G _ J K _ _ _ _ a c F hF _ t
    rw [read_empty]
    exact hF t
  | @insert i s hi ih =>
    obtain ⟨A,hA,hok⟩ := h _ (half_pos he)
    let δ := ε/2/(A+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨L,hL,P,hP,hW⟩ := ih hδ
    refine ⟨L,hL,insert (A,ε/2) P,?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact hok
      · exact hP _ hp
    intro G _ J K _ _ _ _ a c F hF H t
    have hh := hW a c F hF (fun p hp => H p (mem_insert_of_mem hp))
    have ha : Replaces a c F A (ε/2) := H _ (mem_insert_self _ _)
    have hx : A * δ ≤ ε/2 := (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq (mul_div_cancel₀ _ (by positivity))
    exact (ha.add_one s i hi hδ.le hh t).trans ((add_le_add le_rfl hx).trans_eq (add_halves _))


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshForm -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {A : ℝ} {b₀ : I → ℕ}
variable {W₀ : ZMod X → (I → ZMod X) → ℝ} {p : ZMod X → ℝ}

def Form (q d h k l : ℕ) (W : ZMod X → (I → ZMod X) → ℝ) :=
  (∃ u : I → ZMod X → (I → ZMod X) → ℝ,
    Ready (fun _ => id) u ∧ ∃ v ∈ Cube (ZMod X) 1, Invariant (wheel q.factorial) v ∧
      ∀ x t, W x t = v x * ∏ i, u i x t) ∧
  ∀ t i, ∃ χ ∈ Cube (ZMod X) 1, ∃ f, Built q d h k l f 1 ∧
    ∀ x y, W x (update t i (t i+y)) = χ x * f (x+y)

def score [NeZero X] (p : ZMod X → ℝ) (W : ZMod X → (I → ZMod X) → ℝ)
    (t : I → ZMod X) := Model.pair p (fun x => W x t)

variable [NeZero X]

omit [Fintype J] [NeZero X] in
lemma Form.labels (hW : Form q d h k l W₀) (a : I → J → ZMod X) (t : I → ZMod X) :
    ∃ u, Ready a u ∧ ∃ w ∈ Cube (ZMod X) 1, Invariant (wheel q.factorial) w ∧
      ∀ x z, W₀ x (fun i => t i+a i (z i)) = w x * ∏ i, u i x z := by
  obtain ⟨v,hv,w,hw,hw',h⟩ := hW.1
  refine ⟨fun i x z => v i x (fun j => t j + a j (z j)),⟨?_,fun _ _ _ => hv.2 _ _ _⟩,
    w,hw,hw',fun _ _ => h _ _⟩
  intro i x y z z' hz he
  apply hv.1 i _ _ _ _ (fun j hj => by rw [hz j hj])
  simp only [id_eq,←add_assoc,add_right_comm _ (t i),he]

lemma Form.bound {p : Dom n N → ℝ}
    {W₀ : Dom n N → (I → Dom n N) → ℝ}
    (hW : Form q d h k l W₀) (hqn : q ≤ n) (hc : Clipped I n N q.factorial m p ε)
    (hb : ∀ i, 0 < b₀ i) (ht : ∀ i, b₀ i ≤ n) (t : I → Dom n N) :
    |read (fun i => steps _ q.factorial m (b₀ i)) (score p W₀) t| ≤ ε := by
  obtain ⟨u,hu,w,hw,hw',hv⟩ := hW.labels (fun i => steps _ q.factorial m (b₀ i)) t
  have H := hc (fun i _ => b₀ i) (fun i _ => hb i) (fun i _ => ht i) _ hu w hw
    (inv_widen (wheel_chain hqn) hw')
  simp only [read,score,Model.pair,hv]
  rw [expect_comm]
  simpa only [Model.pair,observe,Pi.mul_apply,mul_expect] using H


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshCell -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {A : ℝ} {b₀ : I → ℕ}
variable {W₀ : ZMod X → (I → ZMod X) → ℝ} {p χ : ZMod X → ℝ} [NeZero X]
variable {i : I} {t : I → ZMod X}

omit [Fintype I] in
lemma cell (hf : ∀ x y, W₀ x (update t i (t i+y)) = χ x * f (x+y))
    (p : ZMod X → ℝ) (a : J → ZMod X) :
    (𝔼 z, score p W₀ (update t i (t i + a z))) = pair p (χ * shift a f) := by
  simp only [score,pair,hf,Pi.mul_apply,shift_at,mul_expect]
  rw [expect_comm]

omit [Fintype I] in
lemma cell_add (hf : ∀ x y, W₀ x (update t i (t i+y)) = χ x * f (x+y))
    (p : ZMod X → ℝ) (a : J → ZMod X) (s : ZMod X) :
    (𝔼 z, score p W₀ (update t i (t i + s + a z))) =
      pair p (χ * shift a (moveBy s f)) := by
  simp only [add_assoc]
  rw [cell hf p (fun z => s+a z)]
  have he : shift (fun z => s+a z) f = shift a (moveBy s f) := by
    funext x
    simp only [moveBy,shift_at,add_assoc,add_comm s]
  rw [he]

omit [Fintype I] in
lemma cell_sum {ι : Type} [Fintype ι] {U : (ZMod X → ℝ) → ZMod X → ℝ}
    (hf : ∀ x y, W₀ x (update t i (t i+y)) = χ x * f (x+y))
    (p : ZMod X → ℝ) (a : J → ZMod X) (b : ι → ℝ) (s : ι → ZMod X)
    (hu : ∀ f x, U f x = ∑ j, b j * f (x+s j)) :
    (∑ j, b j * (𝔼 z, score p W₀ (update t i (t i+s j+a z)))) =
      pair p (χ * shift a (U f)) := by
  simp only [cell_add hf p a,pair,Pi.mul_apply,shift_at,moveBy,hu,mul_expect,expect_sum_comm,
    mul_sum,mul_left_comm]

lemma Form.replaces (hW : Form q d h k l W₀)
    (hp : Swap q d h k l m A ε p) (b₀ : I → ℕ) :
    Replaces (fun i => ray X q.factorial (b₀ i)) (fun i => steps X q.factorial m (b₀ i))
      (score p W₀) A ε := by
  intro i
  obtain ⟨U,⟨ι,hι,b,s,hb,hs⟩,hu⟩ := hp (b₀ i)
  refine ⟨ι,hι,b,s,hb,?_⟩
  intro t
  obtain ⟨χ,hχ,f,hf,hf'⟩ := hW.2 t i
  rw [cell hf',cell_sum hf' p _ b s hs]
  have he := hu f hf χ hχ
  rw [←ray_step,mul_sub,pair_symm,pair_sub,pair_symm _ p,pair_symm _ p] at he
  exact he


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshSpan -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l i j : ℕ} {A L : ℝ} {p : Setting}
variable {F H : Dom n N → ℝ}

def Short (I : Type*) [Fintype I] [DecidableEq I] (q n d h k l : ℕ)
    (z : ZMod X → ℝ) [NeZero X] (ε : ℝ) :=
  ∀ b : I → ℕ, (∀ i, 0 < b i) → (∀ i, b i ≤ n) →
    ∀ W : ZMod X → (I → ZMod X) → ℝ, Form q d h k l W →
      ∀ t, |read (fun i => ray X q.factorial (b i)) (score z W) t| ≤ ε

def Stock (p : Setting) (i d h k l m : ℕ) (A ε : ℝ) :=
  ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ [NeZero N], Swap q d h k l m A ε (p.narrow i n N - omegaW n.factorial)

theorem short [NeZero l] [Nonempty I] (hi : Serves I (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k)
    (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Short I q n d h k l (p.narrow i n N - omegaW n.factorial) ε := by
  let m := 2*exponent (Vertex I)+1
  have h : ∀ ε, 0 < ε → ∃ A, 0 ≤ A ∧ Stock p i d h k l m A ε :=
    fun _ H => ready_swap hi hd hh hk (Nat.succ_pos _) H
  obtain ⟨L,hL,P,hP,hW⟩ := plan (univ : Finset I) h he
  unfold Stock at hP
  filter_upwards [(eventually_all_finset P).mpr hP] with q hq
  have h₀ := Nat.factorial_pos q
  filter_upwards [(eventually_all_finset P).mpr hq,
    deep hi h₀ (Nat.lt_succ_self _) hL,eventually_ge_atTop q] with n hn hc hqn
  have hs := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [(eventually_all_finset P).mpr hn,hc,hs.eventually
    ((span_grows h₀).eventually_ge_atTop 1)] with N hm hx hS
  intro _ b hb ht W hF t
  let : NeZero (span q.factorial (wheel n.factorial*N)) := ⟨Nat.ne_of_gt hS⟩
  have H := hW (fun i => ray _ q.factorial (b i)) _ _
    (hF.bound hqn hx hb ht) (fun v hv => hF.replaces (hm v hv) b) t
  rwa [read_full] at H


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshReslice -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {a : I → ℕ}

lemma pattern_mean (F : (I → Fin (M*b)) → ℝ) :
    (𝔼 z, F z) = 𝔼 t : I → Fin b, 𝔼 u : I → Fin M,
      F (fun i => finProdFinEquiv (u i, t i)) := by
  let e := Equiv.piCongrRight (fun _ : I =>
    ((Equiv.prodComm (Fin b) (Fin M)).trans finProdFinEquiv))
  exact (Fintype.expect_equiv e (fun z => F (e z)) F (fun _ => rfl)).symm.trans
    (both_blocks _)

lemma ray_subdivide (X : ℕ) (hs : 0 < s) (hb : 0 < b) (a : I → ℕ)
    (F : (I → ZMod X) → ℝ) (t : I → ZMod X) :
    (𝔼 z : I → Fin (span (s*b) X*b),
      F (fun i => t i + ray X s (a i) (Fin.castLE (stride_compare hs hb X).1 (z i)))) =
      𝔼 r : I → Fin b, read (fun i => ray X (s*b) (a i*2^(s*(r i).val))) F t := by
  rw [pattern_mean]
  refine expect_congr rfl fun r _ => expect_congr rfl fun u _ => congrArg F ?_
  funext i
  congr 1
  change (↑(a i*2^(s*((r i).val+b*(u i).val)+1) : ℕ) : ZMod X) = _
  rw [mul_add,←mul_assoc s b,add_assoc,pow_add,←mul_assoc]
  rfl

lemma slice_near (I : Type*) [Fintype I] [DecidableEq I] (hs : 0 < s) (hb : 0 < b)
    (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Near (fun t : I → Fin (span (s*b) X*b) =>
      Fin.castLE (stride_compare hs hb X).1 ∘ t) ε := by
  filter_upwards [rows_near I 1 hs hb he] with X hX
  obtain ⟨hm,hy⟩ := hX
  let e (n : ℕ) : (I → WordSpace n 1) ≃ (I → Fin n) :=
    Equiv.piCongrRight (fun _ => Equiv.funUnique (Fin 1) (Fin n))
  intro f hf
  have hx := hy (fun t => f (e _ t)) (fun _ => hf _)
  rw [←Fintype.expect_equiv (e _) _ f (fun _ => rfl)]
  exact hx.trans' (le_of_eq (by
    congr 2
    exact (Fintype.expect_equiv (e _) _ _ fun _ => rfl).symm))


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshDivide -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {A : ℝ} {b₀ : I → ℕ}
variable {W₀ : ZMod X → (I → ZMod X) → ℝ} {p χ : ZMod X → ℝ} [NeZero X]
variable {i : I} {t : I → ZMod X}

variable {a : I → ℕ} {K : Type*} [Fintype K] {e : K → J}

omit [NeZero X] in
lemma Form.bound_abs (hW : Form q d h k l W₀) (x : ZMod X) (t : I → ZMod X) :
    |W₀ x t| ≤ 1 := by
  obtain ⟨u,hu,w,hw,_,hx⟩ := hW.1
  rw [hx,abs_mul,abs_prod]
  exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _) (cube.mp hw x)).trans
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hu.2 i _ _))

lemma Near.change (hh : Near e (ε/6)) (hM : Model.mass p ≤ 3) (hW : Form q d h k l W₀)
    (a : J → I → ZMod X) :
    |𝔼 j, score p W₀ (a j)| ≤ |𝔼 j, score p W₀ (a (e j))| + 3*(ε/6) := by
  have hx (x : ZMod X) := hh (fun j => W₀ x (a j)) (fun _ => hW.bound_abs _ _)
  have ht := price_sup hM (z:=fun x => 𝔼 j, W₀ x (a j))
    (t:=fun x => 𝔼 j, W₀ x (a (e j))) hx
  simp only [score,Model.pair]
  rw [expect_comm,expect_comm (s:=univ (α:=K))]
  simpa only [mul_expect] using ht

lemma Short.full [NeZero b] (hs : 0 < s) (hb : 0 < b) (hq : s*b=q.factorial)
    (hSmall : Short I q n d h k l p (ε/2)) (ha : ∀ i, 0 < a i)
    (hcap : ∀ i, a i*2^q.factorial ≤ n) (hM : Model.mass p ≤ 3)
    (hc : Near (fun z : I → Fin (span (s*b) X*b) =>
      Fin.castLE (stride_compare hs hb X).1 ∘ z) (ε/6))
    (hW : Form q d h k l W₀) (t : I → ZMod X) :
    |read (fun i => ray X s (a i)) (score p W₀) t| ≤ ε := by
  have H := hc.change hM hW (fun z i => t i + ray X s (a i) (z i))
  simp only [Function.comp_apply] at H
  rw [ray_subdivide X hs hb a (score p W₀) t,hq] at H
  refine H.trans ((add_le_add ?_ le_rfl).trans_eq
    (show ε/2 + 3*(ε/6) = ε by ring))
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
  intro r _
  refine hSmall _ (fun i => Nat.mul_pos (ha i) (by positivity)) (fun i => ?_) _ hW _
  have hx := Nat.mul_lt_mul_of_pos_left (r i).isLt hs
  rw [hq] at hx
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hx.le)).trans (hcap i)


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshFull -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l i j : ℕ} {A L : ℝ} {p : Setting}
variable {F H : Dom n N → ℝ}

variable {a : I → ℕ}

theorem full [NeZero l] [Nonempty I] (hi : Serves I (p.narrow i))
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k)
    (he : 0 < ε) (hs : 0 < s) (ha : ∀ i, 0 < a i) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], ∀ W : Dom n N → (I → Dom n N) → ℝ, Form q d h k l W →
      ∀ t, |read (fun i => ray _ s (a i))
        (score (p.narrow i n N - omegaW n.factorial) W) t| ≤ ε := by
  filter_upwards [short hi hd hh hk (half_pos he),eventually_ge_atTop s] with q hq hs'
  obtain ⟨b,hb⟩ := Nat.dvd_factorial hs hs'
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.factorial_pos q : 0 < s*b)
  let : NeZero b := ⟨hb'.ne'⟩
  have hc : ∀ᶠ n : ℕ in atTop, ∀ j, a j*2^q.factorial ≤ n :=
    eventually_all.mpr fun j => eventually_ge_atTop _
  filter_upwards [hq,hi.mass_bound,hc] with n hn hm hcap
  have hD := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,hm,hD.eventually (slice_near I hs hb' (show 0 < ε/6 by positivity))]
    with N hN hM hT
  intro _ W hW t
  exact Short.full hs hb' hb.symm hN ha hcap hM hT hW t


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshFacet -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {W₀ : ZMod X → (I → ZMod X) → ℝ} {w χ : ZMod X → ℝ}
variable {S : Finset I} {i : I} {t : I → ZMod X}

def spot (S : Finset I) (x : ZMod X) (t : I → ZMod X) := x + ∑ i ∈ S, t i

omit [Fintype I] in
lemma spot_same {x y : ZMod X} {t' : I → ZMod X} (hi : i ∈ S)
    (h : ∀ j, j ≠ i → t j = t' j) (he : x+t i = y+t' i) :
    spot S x t = spot S y t' := by
  have h' : ∑ j ∈ S.erase i, t j = ∑ j ∈ S.erase i, t' j :=
    sum_congr rfl fun _ hj => h _ (mem_erase.mp hj).1
  rw [spot,spot,←add_sum_erase _ _ hi,←add_sum_erase _ t' hi,←add_assoc,←add_assoc,he,h']

omit [Fintype I] in
lemma spot_add (hi : i ∈ S) (x y : ZMod X) (t : I → ZMod X) :
    spot S x (update t i (t i+y)) = x+y+∑ j ∈ S, t j :=
  spot_same hi (fun _ hj => update_of_ne hj _ _) (by rw [update_self]; abel)

omit [Fintype I] in
lemma spot_skip (hi : i ∉ S) (x y : ZMod X) (t : I → ZMod X) :
    spot S x (update t i (t i+y)) = spot S x t := by
  unfold spot
  exact congrArg _ (sum_congr rfl fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _)

lemma add_view (hW : Form q d h k l W₀) (hi : i ∈ S) (hf : f ∈ Cube _ 1) :
    ∃ u, Ready (fun _ => id) u ∧ ∃ v ∈ Cube (ZMod X) 1, Invariant (wheel q.factorial) v ∧
      ∀ x t, f (spot S x t) * W₀ x t = v x * ∏ j, u j x t := by
  obtain ⟨u,hu,v,hv,hv',h⟩ := hW.1
  refine ⟨fun j x t => (if j=i then f (spot S x t) else 1) * u j x t,⟨?_,?_⟩,v,hv,hv',?_⟩
  · intro j x y t t' ht he
    dsimp only [id_eq] at he ⊢
    rw [hu.1 j x y t t' ht he]
    by_cases hj : j=i
    · subst j
      rw [spot_same hi ht he]
    simp [hj]
  · intro j x t
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hu.2 _ _ _)
    split
    · exact cube.mp hf _
    exact abs_one.le
  intro x t
  rw [h,prod_mul_distrib,prod_ite_eq',ite_eq_left (mem_univ i),mul_left_comm]


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshInsert -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {W₀ : ZMod X → (I → ZMod X) → ℝ} {w χ : ZMod X → ℝ}
variable {S : Finset I} {i : I} {t : I → ZMod X}

variable [NeZero (span d X)]

lemma plain (hw : w ∈ Cube _ 1) (hi : Invariant (wheel q.factorial) w) :
    Form q d h k l (fun x (_ : I → ZMod X) => w x) := by
  constructor
  · refine ⟨fun _ _ _ => 1,⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ => abs_one.le⟩,
      w,hw,hi,fun x t => ?_⟩
    simp
  exact fun _ _ => ⟨w,hw,1,(Reef.panel_one q k h l).1,fun _ _ => (mul_one _).symm⟩

lemma Form.insert (hW : Form q d h k l W₀) (hS : S.Nonempty) (hf : Reef.Thin d h k q f) :
    Form q d h k (l+1) (fun x t => f (spot S x t) * W₀ x t) := by
  have h₀ := (hf.stack (show 0 < 1 by decide)).bound
  refine ⟨add_view hW hS.choose_spec h₀,?_⟩
  intro t i
  obtain ⟨χ,hχ,g,hg,hg'⟩ := hW.2 t i
  by_cases hi : i ∈ S
  · refine ⟨χ,hχ,_,(hf.back (∑ j ∈ S, t j)).attach hg,?_⟩
    intro x y
    simp only [spot_add hi,hg',Pi.mul_apply,moveBy,mul_left_comm]
  refine ⟨_,Reef.mul_cube (f:=fun x => f (spot S x t)) (cube.mpr fun _ => cube.mp h₀ _) hχ,
    g,build_degree hg (Nat.le_succ _),?_⟩
  intro x y
  simp only [spot_skip hi,hg',Pi.mul_apply,mul_assoc]


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshVertices -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {W₀ : ZMod X → (I → ZMod X) → ℝ} {w χ : ZMod X → ℝ}
variable {S : Finset I} {i : I} {t : I → ZMod X}

variable {E : Finset J} {U : J → Finset I} {v : J → ZMod X → ℝ}
variable [NeZero (span d X)]

def vertices (w : ZMod X → ℝ) (E : Finset J) (U : J → Finset I) (v : J → ZMod X → ℝ)
    (x : ZMod X) (t : I → ZMod X) :=
  w x * ∏ j ∈ E, v j (spot (U j) x t)

omit [Fintype J] in
lemma layout (hw : w ∈ Cube _ 1) (hi : Invariant (wheel q.factorial) w)
    (hU : ∀ j ∈ E, (U j).Nonempty) (hv : ∀ j ∈ E, Reef.Thin d h k q (v j)) :
    Form q d h k E.card (vertices w E U v) := by
  induction E using Finset.induction_on with
  | empty =>
    unfold vertices
    simp only [prod_empty,mul_one]
    exact plain hw hi
  | @insert j s hj ih =>
    have H := ih (fun i h => hU i (mem_insert_of_mem h)) (fun i h => hv i (mem_insert_of_mem h))
    rw [card_insert_of_notMem hj]
    have he : vertices w (insert j s) U v =
        fun x t => v j (spot (U j) x t) * vertices w s U v x t := by
      funext x t
      rw [vertices,prod_insert hj,mul_left_comm,vertices]
    rw [he]
    exact H.insert (hU j (mem_insert_self ..)) (hv j (mem_insert_self ..))

lemma Form.degree (hW : Form q d h k l W₀) (hl : l ≤ m) : Form q d h k m W₀ := by
  refine ⟨hW.1,fun t i => ?_⟩
  obtain ⟨u,hu,f,hf,h⟩ := hW.2 t i
  exact ⟨u,hu,f,build_degree hf hl,h⟩


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshPrimeSet -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins Linnik2.Cubes.AP
open scoped BigOperators Topology Classical
noncomputable section
variable {S : Band} {L t j k K y z : ℕ} {δ ε : ℝ}

def firstPrimes (S : Band) (j y : ℕ) := (front (partition S y) j univ).image S.num

lemma exterior (hs : ∀ p, S.num p ≤ y) {p : ℕ} (hp : p ∈ firstPrimes S j y) :
    p ∈ primes y ∧ exp (log y/2^j) < p := by
  obtain ⟨p,h₀,rfl⟩ := mem_image.mp hp
  have h := inside (S.prime p).one_lt (hs p)
  have h₁ : (place y (S.num p)).val < j := (mem_filter.mp h₀).2
  have h₂ := h.2.trans_le (Nat.pow_le_pow_right (S.prime p).pos
    (Nat.pow_le_pow_right (by decide : 0 < 2) h₁))
  refine ⟨in_primes.mpr ⟨S.prime p,Nat.cast_le.mpr (hs p)⟩,?_⟩
  have ht := log_lt_log (Nat.cast_pos.mpr ((S.prime p).pos.trans_le (hs p))) (Nat.cast_lt.mpr h₂)
  rw [Nat.cast_pow,log_pow,Nat.cast_pow,Nat.cast_ofNat] at ht
  rw [←exp_log (Nat.cast_pos.mpr (S.prime p).pos),exp_lt_exp]
  exact (div_lt_iff₀' (by positivity)).mpr ht

lemma united (hs : ∀ p, S.num p ≤ y) (hy : 1 < y) (j : ℕ) :
    euler (firstPrimes S j y) * euler (primes (exp (log y/2^j))) ≤ euler (primes y) := by
  have ha : Disjoint (firstPrimes S j y) (primes (exp (log y/2^j))) :=
    disjoint_left.mpr fun _ h g => (exterior hs h).2.not_ge (in_primes.mp g).2
  have hw : exp (log y/2^j) ≤ y := by
    apply (le_of_le_of_eq _ (exp_log (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hy))))
    exact exp_le_exp.mpr (div_le_self (log_natCast_nonneg y) (one_le_pow₀ (by norm_num)))
  rw [euler,euler,euler,←prod_union ha]
  refine prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
  · intro p hp
    rcases mem_union.mp hp with h|h
    · exact (exterior hs h).1
    exact in_primes.mpr ⟨(in_primes.mp h).1,(in_primes.mp h).2.trans hw⟩
  · intro p hp
    rcases mem_union.mp hp with h|h
    · exact zero_le_one.trans (factor_bounds (in_primes.mp (exterior hs h).1).1.two_le).1
    exact zero_le_one.trans (factor_bounds (in_primes.mp h).1.two_le).1
  exact fun _ hp _ => (factor_bounds (in_primes.mp hp).1.two_le).1


end
end Linnik2.Sieve.Shell.Hybrid

end

/- MeshMertens -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins Linnik2.Cubes.AP
open scoped BigOperators Topology Classical
noncomputable section
variable {S : Band} {L t j k K y z : ℕ} {δ ε : ℝ}

theorem prime_ratio (j : ℕ) (hδ : 1 < δ) :
    ∀ᶠ y : ℕ in atTop, ∀ S : Band, (∀ p, S.num p ≤ y) →
      euler (firstPrimes S j y) ≤ δ * 2^j := by
  have a := (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  have hp : (0:ℝ) < 2^j := by positivity
  let t (y : ℕ) := exp (log y / 2^j)
  have ht : Tendsto t atTop atTop := tendsto_exp_atTop.comp
    ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const hp)
  have hl := half_pos (log_pos hδ)
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_gt_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (a.eventually (lt_mem_nhds (neg_lt_zero.mpr hl))),
    ht.eventually (a.eventually (gt_mem_nhds hl))] with y hy hc h₁ h₂
  intro S hs
  have hy' : (1:ℝ) < y := by exact_mod_cast hy
  have he := united hs hy j
  have hp' : 0 < euler (primes (t y)) :=
    zero_lt_one.trans_le (one_le_prod₀ fun _ h => (factor_bounds (in_primes.mp h).1.two_le).1)
  apply le_of_mul_le_mul_right _ hp'
  apply he.trans
  rw [euler_exact hc,euler_exact hy',show log (t y) = log y/2^j from log_exp _]
  have hw : exp (eulerMascheroniConstant-Mertens.E₃ y) ≤
      δ*exp (eulerMascheroniConstant-Mertens.E₃ (t y)) := by
    rw [←exp_log (zero_lt_one.trans hδ),←exp_add,exp_le_exp]
    linarith only [show -(log δ/2) < Mertens.E₃ y from h₁,
      show Mertens.E₃ (t y) < log δ/2 from h₂]
  exact (mul_le_mul_of_nonneg_right hw (log_nonneg hy'.le)).trans_eq (by field_simp)


end
end Linnik2.Sieve.Shell.Hybrid

end

/- MeshTariff -/
section
namespace Linnik2.Sieve.Shell.Hybrid
open Finset Real Filter Bins Linnik2.Cubes.AP
open scoped BigOperators Topology Classical
noncomputable section
variable {S : Band} {L t j k K y z : ℕ} {δ ε : ℝ}

lemma head_mass (S : Band) (y K k j : ℕ) :
    price S (short S.num (partition S y) k y K j) ≤ euler (firstPrimes S j y) := by
  have hn (p : S.Idx) : 0 ≤ S.muler p := zero_le_one.trans (S.law.lo p)
  refine le_trans (sum_le_sum_of_subset_of_nonneg prefix_inside
    (fun _ _ _ => prod_nonneg fun p _ => mul_nonneg (hn p) rate_nn)) ?_
  rw [full_mass S.law,euler,firstPrimes,prod_image
    (show Set.InjOn S.num _ from fun _ _ _ _ he => Subtype.ext he)]
  exact le_rfl

lemma price_ratio (hkj : k ≤ j) (hδ : 1 < δ) (K : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ S : Band, (∀ p, S.num p ≤ y) →
      price S (Hybrid.total S y K k) ≤ δ * 2^j * price S (rest S y K j) := by
  filter_upwards [prime_ratio j hδ] with y hy
  intro S hs
  have h := (head_mass S y K k j).trans (hy S hs)
  have hr : 0 ≤ price S (rest S y K j) :=
    zero_le_one.trans (mass_lower S.law (tail_zero S y K j))
  unfold Hybrid.total price mass diag
  rw [factored hkj]
  exact mul_le_mul_of_nonneg_right h hr


end
end Linnik2.Sieve.Shell.Hybrid

end

/- MeshPrice -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell

variable {j : ℕ} {p : Setting}

theorem tariff (hj : p.first ≤ j) (hδ : 1 < δ) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ x,
      P (wheel n.factorial*N) x ≤ 4.001 * (δ * 2^j) * p.narrow j n N x := by
  let B := n.factorial
  have hb := Nat.factorial_pos n
  have hw := wheel_pos hb
  let : NeZero (wheel B) := ⟨hw.ne'⟩
  have hd := zero_lt_one.trans hδ
  filter_upwards [p.height hb,p.prime_dom n,
    broad_grows.eventually (Hybrid.price_ratio hj hδ p.width)] with N h hp hr
  intro _ x
  obtain ⟨⟨r,t⟩,rfl⟩ := (classes (wheel B) N).surjective x
  let y := broadY N
  by_cases h₀ : (r.val+wheel B*t.val).Prime ∧ limit (wheel B*N) < r.val+wheel B*t.val
  · refine (hp _).trans ?_
    rw [mul_assoc 4.001]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    change rebase B (lattice B y (p.firstPart (band B y) y) N) (embed (wheel B) r.val t) ≤
      _ * rebase B (lattice B y (p.leftPart j (band B y) y) N) (embed (wheel B) r.val t)
    have hs : y < r.val+wheel B*t.val := h.2.2.2.2.1.trans_lt h₀.2
    rw [rebase,lift_embed _ r.isLt,rebase,lift_embed _ r.isLt,mul_left_comm (δ * 2^j),
      Setting.prime_lattice p.firstPart h₀.1 hs,Setting.prime_lattice (p.leftPart j) h₀.1 hs]
    exact mul_le_mul_of_nonneg_left (hr (band B y) fun _ => top _) (scale_nn ..)
  change P _ (embed (wheel B) r.val t) ≤ _
  rw [P,prime,embed_id r.isLt,ite_eq_right h₀]
  refine mul_nonneg (by positivity) ?_
  change 0 ≤ rebase B (lattice B y (p.leftPart j (band B y) y) N) (embed (wheel B) r.val t)
  rw [rebase,lift_embed _ r.isLt]
  exact mul_nonneg (scale_nn ..) (div_nonneg (sq_nonneg _)
    (zero_le_one.trans (mass_lower (band ..).law (Hybrid.tail_zero ..))))


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshIndex -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell

variable {i j : ℕ}

lemma scale_log (D : ℝ) (hD : 1 < D) (hu : D ≤ 2^r) :
    ∃ t : ℕ, t ≤ r ∧ D ≤ 2^t ∧ (2:ℝ)^t ≤ 2*D := by
  have ex : ∃ t : ℕ, D ≤ 2^t := ⟨r,hu⟩
  let t := Nat.find ex
  have hh : D ≤ 2^t := Nat.find_spec ex
  refine ⟨t,Nat.find_min' ex hu,hh,?_⟩
  have hp : t ≠ 0 := by intro h; rw [h,pow_zero] at hh; exact hD.not_ge hh
  have he : (2:ℝ)^(t-1) < D := lt_of_not_ge (Nat.find_min ex (show t-1 < t by omega))
  rw [show t=t-1+1 by omega,pow_succ']
  exact mul_le_mul_of_nonneg_left he.le zero_le_two

def rateCost (p : Setting) (r : ℕ) := 65*(p.width:ℝ)*r^2*2^r

lemma budget_depth (p : Setting) (hr : 4 ≤ r) (ht : i ≤ r)
    (hl : 8*(p.width:ℝ)*r^2 ≤ 2^i) :
    0.24996*((p.width:ℝ)*Bins.carry (r+i))*(2*(2:ℝ)^r) ≤ 0.99994 := by
  have h : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hm : (↑(r+i):ℝ) ≤ 2*r := by exact_mod_cast (show r+i ≤ 2*r by omega)
  have hx : (↑(r+i):ℝ)^2 + 5*↑(r+i) + 8 ≤ 7*r^2 := by
    have h₁ := pow_le_pow_left₀ (by positivity) hm 2
    nlinarith only [h₁,hm,h,show (0:ℝ) ≤ (r-4)*(r-4) from mul_self_nonneg _]
  have hw : 0 ≤ (p.width:ℝ) := Nat.cast_nonneg _
  unfold Bins.carry
  rw [pow_add]
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_left hx hw,show (0:ℝ) < 2^i by positivity]


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshCard -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell

theorem choose_index (p : Setting) :
    ∀ᶠ r : ℕ in atTop, ∃ j, p.first ≤ j ∧ Serves (Fin r) (p.narrow j) ∧
      4.001 * (1.01 * (2:ℝ)^j) ≤ rateCost p r := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1:ℝ) < 2)).const_mul (8*(p.width:ℝ))
  rw [mul_zero] at h
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop p.first,
    h.eventually (ge_mem_nhds zero_lt_one)] with r hr hr' hh
  have hl : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hw : (1:ℝ) ≤ p.width := by exact_mod_cast p.pos
  have he : 1 < 8*(p.width:ℝ)*r^2 := by
    have h₁ := mul_le_mul hw (pow_le_pow_left₀ (by norm_num) hl 2) (by norm_num) (by positivity)
    linarith only [h₁]
  change (8*(p.width:ℝ)) * ((r:ℝ)^2/2^r) ≤ 1 at hh
  rw [←mul_div_assoc,div_le_one (by positivity)] at hh
  obtain ⟨i,hi,hl,hu⟩ := scale_log _ he hh
  have hj := hr'.trans (Nat.le_add_right r i)
  refine ⟨r+i,hj,(p.fit_tail hj).serves ?_,?_⟩
  · have hc : Fintype.card (Slot (Vertex (Fin r))) = 2*2^r := by
      simp only [Slot,Vertex,Fintype.card_prod,Fintype.card_coe,card_powerset,card_univ,
        Fintype.card_fin,Fintype.card_bool]
      exact Nat.mul_comm ..
    rw [hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact budget_depth p hr hi hl
  rw [pow_add,rateCost]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^r),
    show (0:ℝ) ≤ (p.width:ℝ)*r^2*2^r by positivity]


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshBlend -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {W₀ : ZMod X → (I → ZMod X) → ℝ}
variable {A : ℝ} {z p : ZMod X → ℝ}

inductive Blend (q d h k l : ℕ) :
    (ZMod X → (I → ZMod X) → ℝ) → ℝ → Prop
  | basic {W : ZMod X → (I → ZMod X) → ℝ} (hW : Form q d h k l W) : Blend q d h k l W 1
  | plus {F G : ZMod X → (I → ZMod X) → ℝ} {a b : ℝ} (hF : Blend q d h k l F a) (hG : Blend q d h k l G b) :
      Blend q d h k l (F+G) (a+b)
  | scale {F : ZMod X → (I → ZMod X) → ℝ} {a : ℝ} (s : ℝ) (hF : Blend q d h k l F a) :
      Blend q d h k l (s • F) (|s| * a)

variable [NeZero X]

lemma Blend.accept (hW : Blend q d h k l W₀ A) (a : I → J → ZMod X)
    (t : I → ZMod X) (ht : ∀ V, Form q d h k l V → |read a (score p V) t| ≤ ε) :
    |read a (score p W₀) t| ≤ A*ε := by
  induction hW with
  | basic h => rw [one_mul]; exact ht _ h
  | @plus F G a₁ b _ _ ih ih' =>
    have he : read a (score p (F+G)) t = read a (score p F) t + read a (score p G) t := by
      simp only [read,score,pair,Pi.add_apply,mul_add,expect_add_distrib]
    rw [he,add_mul]
    exact (abs_add_le ..).trans (add_le_add ih ih')
  | @scale F a' s h ih =>
    have he : read a (score p (s • F)) t = s * read a (score p F) t := by
      simp only [read,score,pair,Pi.smul_apply,smul_eq_mul,mul_expect,mul_left_comm]
    rw [he,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)

lemma major (hp : ∀ x, p x ≤ D*z x) (hW : ∀ x t, 0 ≤ W₀ x t)
    (a : I → J → ZMod X) (t : I → ZMod X) :
    read a (score p W₀) t ≤ D * read a (score z W₀) t := by
  simp only [read,score,pair,mul_expect]
  refine expect_le_expect fun _ _ => expect_le_expect fun x _ => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hp x) (hW x _)


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshCompare -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ} {W₀ : ZMod X → (I → ZMod X) → ℝ}
variable {A : ℝ} {z p : ZMod X → ℝ}

variable [NeZero X] {u : ZMod X → ℝ} {D₀ : ℝ}

lemma compare (hp : ∀ x, p x ≤ D*z x) (hz : ∀ x, 0 ≤ z x)
    (hW : ∀ x t, 0 ≤ W₀ x t) (hd : 0 ≤ D₀) (hd' : D ≤ D₀)
    (a : I → J → ZMod X) (t : I → ZMod X)
    (h : |read a (score (z-u) W₀) t| ≤ ε) :
    read a (score p W₀) t ≤ D₀ * (read a (score u W₀) t + ε) := by
  apply (major (fun x => (hp x).trans (mul_le_mul_of_nonneg_right hd' (hz x))) hW a t).trans
  refine mul_le_mul_of_nonneg_left ?_ hd
  simp only [read,score,pair_sub,expect_sub_distrib] at h
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

def Rule (I : Type*) [Fintype I] [DecidableEq I] (q n N d h k l : ℕ) [NeZero N]
    (a : I → ℕ) (s : ℕ) (D ε : ℝ) :=
  ∀ (W : Dom n N → (I → Dom n N) → ℝ) A, Blend q d h k l W A → (∀ x t, 0 ≤ W x t) →
    ∀ t, read (fun i => ray _ s (a i)) (score (P _) W) t ≤
      D * (read (fun i => ray _ s (a i)) (score (omegaW n.factorial) W) t + A*ε)

variable {j : ℕ} {p₀ : Setting} {a : I → ℕ}

theorem rule [NeZero l] [Nonempty I] (hj : p₀.first ≤ j) (hi : Serves I (p₀.narrow j))
    (hδ : 1 < δ) (hD : 4.001 * (δ * 2^j) ≤ D)
    (hd : 0 < d) (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k)
    (he : 0 < ε) (hs : 0 < s) (ha : ∀ i, 0 < a i) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N], Rule I q n N d h k l a s D ε := by
  have hD' : 0 ≤ D := le_trans (by have := zero_lt_one.trans hδ; positivity) hD
  filter_upwards [full hi hd hh hk he hs ha] with q hq
  filter_upwards [hq,hi.nn] with n hn hn'
  filter_upwards [hn,hn',tariff hj hδ n] with N hN hz hp
  intro _ W A hW hw t
  exact compare hp hz hw hD' hD _ _ (hW.accept _ _ (fun V hV => hN V hV t))


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- MeshResult -/
section
namespace Linnik2.Cubes.Full.Half.Mesh
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)

variable {l : ℕ}

theorem estimate (p : Setting) :
    ∀ᶠ r : ℕ in atTop, ∀ d h k l s : ℕ, ∀ [NeZero l],
      0 < d → 0 < h → 2*exponent (Vertex (Bool × Fin l)) < k → 0 < s →
      ∀ a : Fin r → ℕ, (∀ i, 0 < a i) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
        Rule (Fin r) q n N d h k l a s (rateCost p r) ε := by
  filter_upwards [choose_index p,eventually_ge_atTop 1] with r hr h₀
  let : NeZero r := ⟨Nat.ne_of_gt h₀⟩
  obtain ⟨j,hj,hp,hu⟩ := hr
  intro d h k l s _ hd hh hk hs a ha ε he
  exact rule hj hp (by norm_num) hu hd hh hk he hs ha

theorem decay (p : Setting) {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < 1/2) :
    Tendsto (fun r : ℕ => rateCost p r * ρ^r) atTop (𝓝 0) := by
  have ht : 1 < (2*ρ)⁻¹ := (one_lt_inv₀ (by positivity)).mpr (by linarith)
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 2 ht).const_mul (65*(p.width:ℝ))
  simp only [mul_zero,inv_pow,div_inv_eq_mul,mul_pow] at hh
  simpa only [rateCost,mul_assoc] using hh


end
end Linnik2.Cubes.Full.Half.Mesh

end

/- GulfRepeat -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

variable {l : ℕ} {z : ZMod X → ℝ} {a : J → ZMod X}

def spread (f : ZMod X → ℝ) (S : Finset I) (x : ZMod X) (t : I → ZMod X) :=
  ∏ i ∈ S, f (x+t i)

lemma spread_form [NeZero (span d X)] (hf : Reef.Thin d h k q f)
    (S : Finset I) : Form q d h k S.card (spread f S) := by
  have H := layout (w:=(1:ZMod X → ℝ)) (U:=fun i : I => ({i}:Finset I))
    (v:=fun _ => f) (cube.mpr fun _ => abs_one.le) (fun _ _ => rfl)
    (E:=S) (fun i _ => singleton_nonempty i) (fun _ _ => hf)
  unfold Mesh.vertices at H
  unfold spread
  simpa only [spot,sum_singleton,Pi.one_apply,one_mul] using H

lemma moment [NeZero X] [Nonempty J] (S : Finset I) (a : J → ZMod X) (z f : ZMod X → ℝ) :
    Mesh.read (fun _ => a) (score z (spread f S)) 0 = pair z ((shift a f)^S.card) := by
  simp only [Mesh.read,score,Model.pair,spread,Pi.zero_apply,zero_add]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [←mul_expect,sample_prod (fun _ j => f (x+a j)),prod_const,Pi.pow_apply,shift_at]


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfLaw -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

variable {i l : ℕ} {p : Setting} {z : ZMod X → ℝ}

def Close [NeZero X] (r : ℕ) (z f : ZMod X → ℝ) (δ : ℝ) :=
  ∀ i : ℕ, i ≤ r → |pair z (f^i)| ≤ δ

variable {a : ℕ}

theorem close [NeZero r] (hi : Serves (Fin r) (p.narrow i)) (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × Fin r)) < k) (he : 0 < ε) (hs : 0 < s)
    (ha : 0 < a) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ f : Dom n N → ℝ, Reef.Thin d h k q f →
        Close r (p.narrow i n N - omegaW n.factorial) (shift (ray _ s a) f) ε := by
  filter_upwards [Mesh.full hi hd hh hk he hs (fun _ => ha)] with q hq
  filter_upwards [hq] with n hn
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,ht.eventually ((span_grows hd).eventually_ge_atTop 1),
    ht.eventually ((span_grows hs).eventually_ge_atTop 1)] with N hN hX hY
  intro _ f hf j hj
  let : NeZero (span d (wheel n.factorial*N)) := ⟨Nat.ne_of_gt hX⟩
  let : NeZero (span s (wheel n.factorial*N)) := ⟨Nat.ne_of_gt hY⟩
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show j ≤ (univ : Finset (Fin r)).card by
    rw [card_univ,Fintype.card_fin]; exact hj)
  rw [←hS,←moment S (ray _ s a)]
  exact hN _ ((spread_form hf S).degree (hS.trans_le hj)) 0


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfFilter -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

open Polynomial Polynomial.Chebyshev
variable {α β τ x : ℝ} {Q : ℝ[X]}

def coord (β x : ℝ) := (1+β-2*x)/(1-β)

def redirect (β : ℝ) := Polynomial.C (1-β)⁻¹ *
  (Polynomial.C (1+β) - Polynomial.C (2:ℝ)*Polynomial.X)

def shield (β : ℝ) (m : ℕ) : ℝ[X] := 1 + (Chebyshev.T ℝ m).comp (redirect β)

lemma redirect_eval (β x : ℝ) : (redirect β).eval x = coord β x := by
  simp only [redirect,coord,eval_mul,eval_sub,eval_C,eval_X,div_eq_inv_mul]

lemma eval_shield (β x : ℝ) (m : ℕ) :
    (shield β m).eval x = 1 + (Chebyshev.T ℝ m).eval (coord β x) := by
  rw [shield,eval_add,eval_one,eval_comp,redirect_eval]

lemma shield_degree (β : ℝ) (m : ℕ) : (shield β m).natDegree ≤ m := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  rw [natDegree_comp,natDegree_eq_of_degree_eq_some (degree_T ..),Int.natAbs_natCast]
  have hr : (redirect β).natDegree ≤ 1 := by
    refine (natDegree_C_mul_le ..).trans (natDegree_sub_le .. |>.trans (max_le (by simp) ?_))
    exact (natDegree_C_mul_le ..).trans natDegree_X.le
  simpa only [mul_one] using Nat.mul_le_mul_left m hr

lemma shield_width (hb : β < 1) (h : x ≤ 1) (m : ℕ) :
    0 ≤ (shield β m).eval x ∧ (β ≤ x → (shield β m).eval x ≤ 2) := by
  have hp := sub_pos.mpr hb
  have hy : -1 ≤ coord β x := (le_div_iff₀ hp).mpr (by linarith)
  have hz : β ≤ x → coord β x ≤ 1 := fun a => (div_le_iff₀ hp).mpr (by linarith)
  rw [eval_shield]
  by_cases hx : coord β x ≤ 1
  · have hh := eval_T_real_mem_Icc (m:ℤ) (Set.mem_Icc.mpr ⟨hy,hx⟩)
    exact ⟨by linarith only [hh.1],fun _ => by linarith only [hh.2]⟩
  exact ⟨by linarith only [one_le_eval_T_real (m:ℤ) (le_of_not_ge hx)],
    fun h' => False.elim (hx (hz h'))⟩


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfRise -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

open Polynomial Polynomial.Chebyshev
variable {α β τ x : ℝ} {Q : ℝ[X]}

def speed (β α : ℝ) := exp (arcosh (coord β α))

lemma speed_gt (hb : β < 1) (hg : 1+8*α < 9*β) : 2 < speed β α := by
  have he : 5/4 < coord β α := (lt_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)
  have hp : 0 < coord β α := by linarith only [he]
  have hc : cosh (log 2) = 5/4 := by rw [cosh_log (by norm_num)]; norm_num
  have hh := (arcosh_lt_arcosh (by norm_num : (0:ℝ) < 5/4) hp).mpr he
  rw [←hc,arcosh_cosh (log_nonneg (by norm_num))] at hh
  exact (log_lt_iff_lt_exp (by norm_num)).mp hh

lemma shield_high (hb : β < 1) (hg : 1+8*α < 9*β) (hx : x ≤ α) (m : ℕ) :
    (speed β α)^m/2 ≤ (shield β m).eval x := by
  have hα : 1 < coord β α := (lt_div_iff₀ (sub_pos.mpr hb)).mpr (by linarith)
  have he : coord β α ≤ coord β x := div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hb).le
  have ht := (arcosh_le_arcosh (zero_lt_one.trans hα)
    ((zero_lt_one.trans hα).trans_le he)).mpr he
  have hz := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m))
  rw [eval_shield,←cosh_arcosh (hα.le.trans he),T_real_cosh,Int.cast_natCast,cosh_eq,
    speed,←exp_nat_mul]
  linarith only [hz,exp_pos (-(m*arcosh (coord β x)))]


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfBasis -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

open Polynomial Polynomial.Chebyshev
variable {α β τ x : ℝ} {Q : ℝ[X]}

variable [NeZero X] {z : ZMod X → ℝ}

def toll (Q : ℝ[X]) := ∑ i ∈ range (Q.natDegree+1), |Q.coeff i|

lemma toll_pos (Q : ℝ[X]) : 0 ≤ toll Q := sum_nonneg (fun _ _ => abs_nonneg _)

lemma toll_cap (hx : |x| ≤ 1) (Q : ℝ[X]) : Q.eval x ≤ toll Q := by
  rw [eval_eq_sum_range,toll]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

lemma Close.polynomial (hc : Close r z f δ) (hq : Q.natDegree ≤ r) :
    |pair z (fun x => Q.eval (f x))| ≤ toll Q*δ := by
  have he : pair z (fun x => Q.eval (f x)) =
      ∑ i ∈ range (Q.natDegree+1), Q.coeff i * pair z (f^i) := by
    simp only [pair,eval_eq_sum_range,mul_sum,expect_sum_comm,mul_expect,Pi.pow_apply,
      mul_left_comm]
  rw [he,toll,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc i (Nat.le_of_lt_succ (mem_range.mp hi) |>.trans hq))
    (abs_nonneg _)


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfScale -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

open Polynomial Polynomial.Chebyshev
variable {α β τ x : ℝ} {Q : ℝ[X]}

variable [NeZero X] {z w p : ZMod X → ℝ}

def low (f : ZMod X → ℝ) (α : ℝ) (x : ZMod X) : ℝ := if f x ≤ α then 1 else 0

lemma lower (hb : β < 1) (hg : 1+8*α < 9*β) (hf : f ∈ Cube _ 1) (r : ℕ)
    (hp : ∀ x, 0 ≤ p x) :
    (speed β α)^r/2 * pair p (low f α) ≤ pair p (fun x => (shield β r).eval (f x)) := by
  rw [pair,pair,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hp x)
  unfold low
  split
  · next h => rw [mul_one]; exact shield_high hb hg h _
  rw [mul_zero]
  exact (shield_width hb ((le_abs_self _).trans (cube.mp hf x)) _).1

lemma upper (hb : β < 1) (hf : f ∈ Cube _ 1) (r : ℕ)
    (hw : ∀ x, 0 ≤ w x) (hw' : (𝔼 x, w x) = 1) :
    pair w (fun x => (shield β r).eval (f x)) ≤ 2 + toll (shield β r)*pair w (low f β) := by
  have he : 2 + toll (shield β r)*pair w (low f β) =
      𝔼 x, w x * (2 + toll (shield β r)*low f β x) := by
    simp only [pair,mul_add,mul_left_comm _ (toll _) (low ..),expect_add_distrib,←mul_expect,
      ←expect_mul,hw',one_mul]
  rw [he]
  refine expect_le_expect fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x)
  unfold low
  split
  · rw [mul_one]
    exact (toll_cap (cube.mp hf x) _).trans (le_add_of_nonneg_left zero_le_two)
  next h =>
    rw [mul_zero,add_zero]
    exact (shield_width hb ((le_abs_self _).trans (cube.mp hf x)) _).2 (le_of_not_ge h)


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfBridge -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

open Polynomial Polynomial.Chebyshev
variable {α β τ x : ℝ} {Q : ℝ[X]}

variable [NeZero X] {z w p : ZMod X → ℝ}

lemma bridge (hb : β < 1) (hg : 1+8*α < 9*β) (hf : f ∈ Cube _ 1)
    (hp : ∀ x, 0 ≤ p x) (hd : ∀ x, p x ≤ D*z x) (hD : 0 ≤ D)
    (hw : ∀ x, 0 ≤ w x) (hw' : (𝔼 x, w x) = 1)
    (hc : Close r (z-w) f δ) (ht : pair w (low f β) ≤ δ)
    (hz : toll (shield β r)*δ ≤ 1) :
    pair p (low f α) ≤ 8*(D * (speed β α)⁻¹^r) := by
  let v := fun x => (shield β r).eval (f x)
  have hv (x) : 0 ≤ v x := (shield_width hb ((le_abs_self _).trans (cube.mp hf x)) r).1
  have hm : pair p v ≤ D*pair z v := by
    rw [pair,pair,mul_expect]
    refine expect_le_expect fun x _ => ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd x) (hv x)
  have hu := upper hb hf r hw hw'
  have he := hc.polynomial (shield_degree β r)
  rw [pair_sub] at he
  have hl : pair z v ≤ 4 := by
    unfold v
    linarith only [hu,hz,(abs_le.mp he).2,mul_le_mul_of_nonneg_left ht (toll_pos (shield β r))]
  have h := (lower hb hg hf r hp).trans
    (hm.trans (mul_le_mul_of_nonneg_left hl hD))
  have h₀ : 0 < speed β α := exp_pos _
  rw [inv_pow,←div_eq_mul_inv,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h]

lemma cheap (p : Setting) (hb : β < 1) (hg : 1+8*α < 9*β) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, 8*(rateCost p r * (speed β α)⁻¹^r) ≤ ε := by
  have hp : 0 < (speed β α)⁻¹ := inv_pos.mpr (exp_pos _)
  have ht : (speed β α)⁻¹ < 1/2 := by
    rw [←one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (speed_gt hb hg)
  have h := (Mesh.decay p hp ht).const_mul (8:ℝ)
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds he)


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfSlices -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

variable {l : ℕ} {S : Finset I} {i : I} {t : I → ZMod X}
variable [NeZero (span d X)]

omit [Fintype I] in
lemma spread_slice (hf : Built q d h k l f 1) (t : I → ZMod X) (i : I) (S : Finset I) :
    ∃ χ ∈ Cube (ZMod X) 1, ∃ g, Built q d h k l g 1 ∧
      ∀ x y, spread f S x (update t i (t i+y)) = χ x * g (x+y) := by
  have hu (A : Finset I) : (fun x => spread f A x t) ∈ Cube (ZMod X) 1 := by
    refine cube.mpr fun x => ?_
    rw [spread,abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => cube.mp hf.cap _)
  by_cases hi : i ∈ S
  · refine ⟨_,hu (S.erase i),_,Shoal.translate hf le_rfl (t i),?_⟩
    intro x y
    rw [spread,←mul_prod_erase _ _ hi,mul_comm]
    refine congrArg₂ (· * ·) (prod_congr rfl ?_) ?_
    · intro j hj
      simp only [update_of_ne (mem_erase.mp hj).1]
    rw [update_self,moveBy]
    congr 1
    abel
  refine ⟨_,hu S,1,(Reef.panel_one q k h l).1,?_⟩
  intro x y
  rw [Pi.one_apply,mul_one]
  exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]

lemma spread_built (hf : Built q d h k l f 1) (S : Finset I) :
    Form q d h k l (spread f S) := by
  let u := fun (i : I) (x : ZMod X) (t : I → ZMod X) =>
    if i ∈ S then f (x+t i) else 1
  refine ⟨⟨u,⟨?_,?_⟩,1,cube.mpr (fun _ => abs_one.le),fun _ _ => rfl,?_⟩,
    fun t i => spread_slice hf t i S⟩
  · intro i x y t s _ he
    dsimp only [u,id_eq] at he ⊢
    rw [he]
  · intro i x t
    unfold u
    split
    · exact cube.mp hf.cap _
    exact abs_one.le
  intro x t
  simp only [u,Pi.one_apply,one_mul,←prod_filter,show univ.filter (· ∈ S) = S by ext; simp,spread]


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfPower -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

variable {i l a : ℕ} {A : ℝ} {p : Setting} {z : ZMod X → ℝ}

theorem tight [NeZero l] [NeZero r] (hi : Serves (Fin r) (p.narrow i)) (hd : 0 < d) (hh : 0 < h)
    (hk : 2*exponent (Vertex (Bool × Fin l)) < k) (he : 0 < ε) (hs : 0 < s)
    (ha : 0 < a) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ f : Dom n N → ℝ, Built q d h k l f 1 →
        Close r (p.narrow i n N - omegaW n.factorial) (shift (ray _ s a) f) ε := by
  filter_upwards [Mesh.full hi hd hh hk he hs (fun _ => ha)] with q hq
  filter_upwards [hq] with n hn
  have ht := dilation (wheel_pos (Nat.factorial_pos n))
  filter_upwards [hn,ht.eventually ((span_grows hd).eventually_ge_atTop 1),
    ht.eventually ((span_grows hs).eventually_ge_atTop 1)] with N hN hX hY
  intro _ f hf j hj
  let : NeZero (span d (wheel n.factorial*N)) := ⟨Nat.ne_of_gt hX⟩
  let : NeZero (span s (wheel n.factorial*N)) := ⟨Nat.ne_of_gt hY⟩
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show j ≤ (univ : Finset (Fin r)).card by
    rw [card_univ,Fintype.card_fin]; exact hj)
  rw [←hS,←moment S (ray _ s a)]
  exact hN _ (spread_built hf S) 0

lemma Close.scale [NeZero X] (hc : Close r z f (δ/A^r)) (hA : 1 ≤ A) :
    Close r z (A • f) δ := by
  intro j hj
  have hp := zero_lt_one.trans_le hA
  have he : (A • f)^j = A^j • (f^j) := by
    funext x
    simp only [Pi.pow_apply,Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [he,pair_right,abs_mul,abs_of_pos (pow_pos hp j)]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hj)
    (abs_nonneg (pair z (f^j)))
  exact h.trans ((mul_le_mul_of_nonneg_left (hc j hj) (pow_pos hp r).le).trans_eq
    (mul_div_cancel₀ δ (pow_pos hp r).ne'))

theorem power [NeZero l] [NeZero r] (hi : Serves (Fin r) (p.narrow i)) (hd : 0 < d)
    (hh : 0 < h) (hk : 2*exponent (Vertex (Bool × Fin l)) < k) (he : 0 < ε)
    (hs : 0 < s) (ha : 0 < a) (hA : 1 ≤ A) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ f : Dom n N → ℝ, Built q d h k l f A →
        Close r (p.narrow i n N - omegaW n.factorial) (shift (ray _ s a) f) ε := by
  have hp := zero_lt_one.trans_le hA
  filter_upwards [tight hi hd hh hk (div_pos he (pow_pos hp r)) hs ha] with q hq
  filter_upwards [hq] with n hn
  filter_upwards [hn] with N hN
  intro _ f hf
  have ht := Built.scale A⁻¹ hf
  rw [abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'] at ht
  have hc := (hN _ ht).scale hA
  rwa [map_smul,smul_inv_smul₀ hp.ne'] at hc


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- GulfResult -/
section
namespace Linnik2.Cubes.Full.Half.Gulf
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Linnik2.Skew.Band.Mean
variable {I : Type*} [Fintype I] [DecidableEq I] {M m n N B z y : ℕ} [NeZero N]
variable {J : Type*} [Fintype J] {W C r : ℕ} {σ R : ℝ}
variable {X T k h d b : ℕ} {f g : ZMod X → ℝ} {ε : ℝ}
variable {q s : ℕ} {D η δ : ℝ} {Y : Stream}
open Sieve.Shell (exponent)
open Mesh

variable {i l a : ℕ} {A : ℝ} {p : Setting} {z : ZMod X → ℝ}

variable {α β : ℝ}

def Protect (α β ε δ : ℝ) :=
  ∀ (d h l k s a : ℕ) [NeZero l], 0 < d → 0 < h →
    2*exponent (Vertex (Bool × Fin l)) < k → 0 < s → 0 < a → ∀ A, 1 ≤ A →
    ∀ᶠ q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ∀ f : Dom n N → ℝ, Built q d h k l f A →
      let g := shift (ray _ s a) f
      g ∈ Cube _ 1 → pair (omegaW n.factorial) (low g β) ≤ δ →
      pair (P _) (low g α) ≤ ε

theorem force (hb : β < 1) (hg : 1+8*α < 9*β) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ Protect α β ε δ := by
  obtain ⟨p⟩ := choose_setting
  obtain ⟨r,⟨i,hi,hu,hD⟩,hR,hp⟩ :=
    ((choose_index p).and ((cheap p hb hg he).and (eventually_ge_atTop 1))).exists
  let : NeZero r := ⟨Nat.ne_of_gt hp⟩
  let δ := 1/(1+toll (shield β r))
  have ht := toll_pos (shield β r)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h₀ : toll (shield β r)*δ ≤ 1 := by
    unfold δ
    rw [←mul_div_assoc,mul_one]
    exact div_le_one (by positivity) |>.mpr (le_add_of_nonneg_left zero_le_one)
  refine ⟨δ,hδ,?_⟩
  intro d h l k s a _ hd hh hk hs ha A hA
  filter_upwards [power hu hd hh hk hδ hs ha hA] with q hq
  filter_upwards [hq,hu.nn] with n hn hn'
  filter_upwards [hn,hn',tariff hi (by norm_num : (1:ℝ)<1.01) n] with N hN hz hN'
  intro _ f hf g hc hx
  have hl (x : Dom n N) := (hN' x).trans (mul_le_mul_of_nonneg_right hD (hz x))
  exact (bridge hb hg hc (fun x => (P_range x).1) hl
    (by unfold rateCost; positivity) (fun x => scale_nn _ _) (wheel_mean (Nat.factorial_pos n))
    (hN _ hf) hx h₀).trans hR

theorem ninth (hb : β < 1) (hb' : 1/9 < β) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ Protect 0 β ε δ := force hb (by linarith) he


end
end Linnik2.Cubes.Full.Half.Gulf

end

/- BirchRank -/
section
namespace Linnik2.Birch
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band.Crown.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

abbrev Ticket := ℕ × Finset ℕ

structure Pass where
  valid : ℕ → Prop
  tag : ℕ → Ticket
  check : Ticket → ℕ → Prop

variable {r : Pass} {V : Finset Ticket}

def accepted (r : Pass) (V : Finset Ticket) (d l : ℕ) : Prop :=
  r.valid d ∧ r.tag d ∈ V ∧ r.check (r.tag d) l

structure Rated (r : Pass) (V : Finset Ticket) (S : ℕ) (u : ℝ → ℝ) : Prop where
  size : 2 ≤ S
  bd : ∀ x, |u x| ≤ 1
  zero : ∀ x, 1 ≤ x → u x = 0
  match_sq : ∀ d l : ℕ, Squarefree (d*l) →
    u (log ↑(d*l) / log S) = if accepted r V d l then 1 else 0

def first (r : Pass) (s : ℕ) (i : Ticket) (d : ℕ) : ℝ :=
  if (s.Coprime d ∧ r.valid d) ∧ r.tag d = i then divwt d else 0

def last (r : Pass) (s : ℕ) (i : Ticket) (l : ℕ) : ℝ :=
  if s.Coprime l ∧ r.check i (l*s) then divwt l else 0

theorem split_slot (r : Pass) (V : Finset Ticket) (s d l : ℕ) :
    (∑ i ∈ V, first r s i d * last r s i l) =
      if (s.Coprime d ∧ s.Coprime l) ∧ accepted r V d (l*s) then
        divwt d * divwt l else 0 := by
  simp only [first,ite_and,ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq,last]
  unfold accepted
  split_ifs <;> first | rfl | exact mul_zero _ | tauto

theorem Rated.split (hr : Rated r V S u) (l : ℕ) (hc : d.Coprime l) :
    coef u S (d*l) = ∑ s ∈ Icc 1 S, factor s *
      ∑ i ∈ V, first r s i d * last r s i l := by
  rw [coef_mul u S hc,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [split_slot]
  by_cases hs : s.Coprime d ∧ s.Coprime l
  · rw [ite_eq_left hs,ite_and,ite_eq_left hs,← Nat.cast_mul,← Nat.cast_mul]
    have ht := (Nat.coprime_mul_iff_right.mpr hs).symm
    by_cases hs' : Squarefree s
    · by_cases hdl : Squarefree (d*l)
      · have e := (Nat.squarefree_mul ht).mpr ⟨hdl,hs'⟩
        rw [Nat.mul_assoc] at e
        rw [Nat.mul_assoc d l s, hr.match_sq d (l*s) e]
        split <;> ring
      · rw [← divwt_mul hc]
        simp [divwt,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hdl]
    · simp [factor,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs']
  · simp [hs]

end
end Linnik2.Birch

end

/- BirchSplit -/
section
namespace Linnik2.Birch
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Crown.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

/- Adapted from BlueLinnikSubpowerTripleVariance.SievePair. -/
private def tripleBox (R S : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 (R*S) ×ˢ Icc 1 R ×ˢ Icc 1 S

private def testWt (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) (z : ℕ × ℕ × ℕ) : ℂ :=
  if z.2.1.Coprime z.2.2 then (α z.1:ℂ) * P z.1 (z.2.1*z.2.2) else 0

private theorem testChange (f : ℕ → ℝ) (u : ℝ → ℝ) {R S : ℕ} (hS : 2 ≤ S)
    (hu : ∀ x : ℝ, 1 ≤ x → u x = 0) (α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    bilinear (R*S) α (prodCoef R S f (coef u S)) P =
      ∑ z ∈ tripleBox R S, testWt α P z *
        ((f z.2.1:ℂ) * ∑ g ∈ z.2.1.divisors, (coef u S (g*z.2.2):ℂ)) := by
  unfold bilinear tripleBox testWt
  simp only [sum_product]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_assoc (α q:ℂ), ← mul_sum]
  rw [prod_reindex R S f (coef u S) (fun _ hd => coef_zero u hS hu hd)
    (fun _ hd => coef_of_not_squarefree u S hd) (P q)]
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split <;> ring

variable {r : Pass} {V : Finset Ticket}

def front (r : Pass) (f : ℕ → ℝ) (s : ℕ) (i : Ticket) (a : ℕ) : ℂ :=
  (f a:ℂ) * ∑ d ∈ a.divisors, (first r s i d:ℂ)

def back (r : Pass) (s : ℕ) (i : Ticket) (l : ℕ) : ℂ := (last r s i l:ℂ)

lemma Rated.join (hr : Rated r V S u) (f : ℕ → ℝ) {a l : ℕ} (ha : a.Coprime l) :
    (f a:ℂ) * (∑ d ∈ a.divisors, (coef u S (d*l):ℂ)) =
      ∑ s ∈ Icc 1 S, (factor s:ℂ) *
        ∑ i ∈ V, front r f s i a * back r s i l := by
  simp only [front,back,mul_sum,sum_mul]
  rw [show (∑ s ∈ Icc 1 S, ∑ i ∈ V, ∑ d ∈ a.divisors,
          (factor s:ℂ)*((f a:ℂ)*(first r s i d:ℂ)*(last r s i l:ℂ))) =
      (∑ d ∈ a.divisors, ∑ s ∈ Icc 1 S, ∑ i ∈ V,
          (factor s:ℂ)*((f a:ℂ)*(first r s i d:ℂ)*(last r s i l:ℂ))) by
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [hr.split l (ha.of_dvd_left (Nat.dvd_of_mem_divisors hd))]
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Rated.separate (hr : Rated r V S u) (R : ℕ) (f α : ℕ → ℝ) (P : ℕ → ℕ → ℂ) :
    bilinear (R*S) α (prodCoef R S f (coef u S)) P =
      ∑ s ∈ Icc 1 S, (factor s:ℂ) * ∑ i ∈ V,
        masked P (R*S) R S (fun q => (α q:ℂ)) (front r f s i) (back r s i) := by
  rw [testChange f u hr.size hr.zero]
  calc
    _ = ∑ z ∈ tripleBox R S, ∑ s ∈ Icc 1 S, (factor s:ℂ) * ∑ i ∈ V,
        testWt α P z * (front r f s i z.2.1 * back r s i z.2.2) := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z.2.1.Coprime z.2.2
      · rw [hr.join f hz]
        simp only [mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · have ht : testWt α P z = 0 := by simp [testWt,hz]
        simp only [ht,zero_mul,mul_zero,sum_const_zero]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sum,sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold tripleBox testWt masked
      simp only [sum_product]
      refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => sum_congr rfl fun l _ => ?_
      split <;> ring

end
end Linnik2.Birch

end

/- BirchBound -/
section
namespace Linnik2.Birch
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Crown.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {r : Pass} {V : Finset Ticket} {f : ℕ → ℝ}

lemma bounded_front (H : Budget R B) (hf : ∀ a ∈ Icc 1 R, |f a| ≤ B^8)
    (r : Pass) (s : ℕ) (i : Ticket) {a : ℕ} (ha : a ∈ Icc 1 R) :
    ‖front r f s i a‖ ≤ B^10 := by
  have hB := zero_le_one.trans H.one
  have he : (∑ g ∈ a.divisors, ‖(first r s i g:ℂ)‖) ≤ B^2 := calc
    _ ≤ ∑ _g ∈ a.divisors, B := by
      refine sum_le_sum fun g hg => ?_
      have hd := Nat.dvd_of_mem_divisors hg
      have hp := (mem_Icc.mp ha).1
      have hg' := Nat.pos_of_dvd_of_pos hd hp
      rw [Complex.norm_real,Real.norm_eq_abs,first]
      split
      · exact (cost_divwt hg').trans
          (H.short (mem_Icc.mpr ⟨hg', (Nat.le_of_dvd hp hd).trans (mem_Icc.mp ha).2⟩))
      · rwa [abs_zero]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, sq]
      exact mul_le_mul_of_nonneg_right (H.short ha) hB
  rw [front,norm_mul,Complex.norm_real,Real.norm_eq_abs,show (10:ℕ) = 8+2 from rfl,pow_add]
  exact mul_le_mul (hf a ha) ((norm_sum_le _ _).trans he) (norm_nonneg _) (by positivity)

lemma bounded_back (H : Budget S B) (r : Pass) (s : ℕ) (i : Ticket) {l : ℕ} (hl : l ∈ Icc 1 S) :
    ‖back r s i l‖ ≤ B := by
  rw [back,Complex.norm_real,Real.norm_eq_abs,last]
  split
  · exact (cost_divwt (mem_Icc.mp hl).1).trans (H.short hl)
  · rw [abs_zero]
    exact zero_le_one.trans H.one

lemma Rated.bound (hr : Rated r V S u) (H : Budget X B) (hR : R ≤ X)
    (hS : S ≤ X) (hl : R*S ≤ X)
    (hf : ∀ a ∈ Icc 1 R, |f a| ≤ B^8)
    {P : ℕ → ℕ → ℂ} (hy : 0 ≤ Y)
    (hs : ∀ α β γ : ℕ → ℂ, (∀ q ∈ Icc 1 (R*S), ‖α q‖ ≤ B^13) →
      (∀ a ∈ Icc 1 R, ‖β a‖ ≤ B^10) → (∀ l ∈ Icc 1 S, ‖γ l‖ ≤ B) →
      ‖masked P (R*S) R S α β γ‖ ≤ B^13*B^10*B*Y) :
    let α := prodCoef R S f (coef u S)
    ‖bilinear (R*S) α α P‖ ≤ (V.card:ℝ) * B^26 * Y := by
  intro α
  have hB := zero_le_one.trans H.one
  have hα (q : ℕ) (hq : q ∈ Icc 1 (R*S)) : ‖(α q:ℂ)‖ ≤ B^13 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact prod_cost H (Icc_subset_Icc le_rfl hl hq) hf
      (fun _ hh => (H.smaller hS).coefficient hr.bd hh)
  rw [show bilinear (R*S) α α P = _ from hr.separate R f α P]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ Icc 1 S, |factor s| * ∑ _i ∈ V, B^13*B^10*B*Y := by
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      exact hs _ _ _ hα (fun _ ha => bounded_front (H.smaller hR) hf r s i ha)
        (fun _ hb => bounded_back (H.smaller hS) r s i hb)
    _ ≤ B^2 * ((V.card:ℝ) * (B^13*B^10*B*Y)) := by
      rw [← sum_mul,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (H.smaller hS).mass (by positivity)
    _ = _ := by ring


end
end Linnik2.Birch

end

/- BirchGap -/
section
namespace Linnik2.Birch
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Crown.Mean
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {r : Pass} {V : Finset Ticket} {f : ℕ → ℝ}

theorem gapSum {V : Finset Ticket} (hV : V.Nonempty) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R S T : ℕ} {r : Pass}
      {u : ℝ → ℝ} {L : ℤ → ℝ},
      1 ≤ R → High.Admits X h (R*S) R S →
      Rated r V S u →
      (∀ {B : ℝ}, Budget X B → ShortPoly R (B^8) L) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      let V : ℤ → ℝ := L * fun n => Bsum u S n.natAbs
      ‖gap w X T h V V‖ ≤ C*(X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨K,hK,hk⟩ := High.uniform_both w hw
  obtain ⟨D,hD,hd⟩ := budget_exists (0.000001/26) (by norm_num)
  have hd' := zero_lt_one.trans_le hD
  have hv : 0 < V.card := card_pos.mpr hV
  refine ⟨(V.card:ℝ)*D^26*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 2] with X e hx
  intro h R S T r u L hR hs hr hb hT hm V
  have hX : 1 ≤ X := by omega
  have hB := hd X hx
  let B := D*(X:ℝ)^((0.000001:ℝ)/26)
  have hbp : 0 < B := zero_lt_one.trans_le hB.one
  have hS := hr.size
  have hL : R*S ≤ X := hs.elim (fun x => x.left) (fun x => x.left)
  have h₁ := (Nat.le_mul_of_pos_right R (by omega : 0 < S)).trans hL
  have h₂ := (Nat.le_mul_of_pos_left S hR).trans hL
  obtain ⟨f,ef,hf⟩ := hb hB
  let α := prodCoef R S f (coef u S)
  have eq : V = series (R*S) α := by
    funext n
    unfold V α
    rw [Pi.mul_apply,ef,prod_series,bsum_series _ hr.size hr.zero]
  have ee : bilinear (R*S) α α (ShiftSum.err w X h) = gap w X T h V V := by
    rw [lift w hw hX hT (fun d hd' => hm d (Icc_subset_Icc le_rfl hL hd')) h,eq]
    rfl
  rw [← ee]
  have hK' : 0 ≤ K*(X:ℝ)^(0.999997:ℝ) := by positivity
  refine (hr.bound hB h₁ h₂ hL hf hK'
    (High.rescale (e hs) (by positivity) (by positivity) hbp.le)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
    show (0.000001/26:ℝ)*(↑(26:ℕ):ℝ) = 0.000001 by norm_num]
  rw [show (0.999998:ℝ) = 0.000001 + 0.999997 by norm_num,
    Real.rpow_add (by positivity : (0:ℝ) < X)]
  ring


end
end Linnik2.Birch

end

/- BirchTwin -/
section
namespace Linnik2.Birch
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg fourth)
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {V F G : ℤ → ℝ} {U : Finset Ticket}

def Twin (X : ℕ) (V : ℤ → ℝ) : Prop :=
  ∃ R F G, 2 ≤ R ∧ R ≤ limit X ∧ R*R ≤ length X ∧ Controlled R F ∧ Controlled R G ∧ normalize X (F*G) = V

def Square (U : Finset Ticket) (X : ℕ) (V : ℤ → ℝ) : Prop :=
  Twin X V ∧ ∃ (R S : ℕ) (r : Pass) (u : ℝ → ℝ) (L : ℤ → ℝ),
    1 ≤ R ∧ Rated r U S u ∧
    (∀ {h : ℤ}, GoodStep X h → High.Admits X h (R*S) R S) ∧
    (∀ {B : ℝ}, Budget X B → ShortPoly R (B^8) L) ∧
    normalize X (L * fun n => Bsum u S n.natAbs) = V

lemma Square.twin (hv : Square U X V) : Twin X V := hv.1

lemma product_control (H : Budget X B) (hR : 2 ≤ R) (hS : 2 ≤ S)
    (hm : R*S ≤ X) (hf : Controlled R F) (hg : Controlled S G) :
    ShortPoly (R*S) (B^8) (F*G) := by
  have hr := (Nat.le_mul_of_pos_right R (show 0 < S by omega)).trans hm
  have hs := (Nat.le_mul_of_pos_left S (show 0 < R by omega)).trans hm
  obtain ⟨α,rfl,hα⟩ := hf.short (H.smaller hr) hR
  obtain ⟨β,rfl,hβ⟩ := hg.short (H.smaller hs) hS
  refine ⟨prodCoef R S α β,funext fun n => ?_,fun _ hq => ?_⟩
  · rw [prod_series,Pi.mul_apply]
  · exact prod_cost (j:=3) (k:=3) H (Icc_subset_Icc le_rfl hm hq) hα hβ

theorem self_shift (hU : U.Nonempty) (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {T : ℕ} {h : ℤ} {F : ℤ → ℝ},
      Square U X F → h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.0627:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 X, d ∣ T) →
      ‖gap w X T h F F‖ ≤ C * (X:ℝ)^(0.999999:ℝ) := by
  obtain ⟨C,hC,hc⟩ := gapSum hU w hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,large] with X hc H
  rintro T h V ⟨_,R,S,r,u,L,hr,hu,hg,hf,rfl⟩ hh ha ht hm
  have hl : 1 ≤ log X := by linarith [H.log]
  have e := hc (L:=L) hr (hg ⟨hh,ha⟩) hu hf ht hm
  exact (gap_div_bound w X T h _ _ hl hl).trans (e.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast H.pos) (by norm_num)) hC.le))


end
end Linnik2.Birch

end

/- BirchBulk -/
section
namespace Linnik2.Birch
open Finset Real Filter GBLin GBLin.ShiftSel GBLin.ShiftDisp Linnik2.Skew Linnik2.Skew.UnitHeight Linnik2.Skew.Band Linnik2.Skew.Band.Crown.Mean
open Linnik2.Skew.Band.Mean (tau tau_nonneg fourth shapeCoeff square_expansion coeff_bound)
open scoped Topology SchwartzMap BigOperators Classical
noncomputable section
variable {X m n d h i j k M q R S T z : ℕ} {u : ℝ → ℝ} {A B C D Y ε : ℝ}

variable {F G : ℤ → ℝ}

theorem twin_spectrum :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℕ} {F : ℤ → ℝ}, Large X → Twin X F → Spectrum X C F := by
  obtain ⟨C,hC,h⟩ := coeff_bound
  refine ⟨2*C,by positivity,?_⟩
  intro X V H hv
  obtain ⟨R,F,G,_,hL,_,hf,hg,rfl⟩ := hv
  obtain ⟨_,hr⟩ := limit_levels H
  have hr' := H.lengths.2.1.trans H.length_le
  obtain ⟨f,hf₁,hf₀,ef⟩ := hf.form H.lower hL
  obtain ⟨g,hg₁,hg₀,eg⟩ := hg.form H.lower hL
  let w (s : ℝ) := shapeCoeff (half f g s) X (limit X)
  refine ⟨(Icc 1 (limit X ^ 2)).filter Squarefree,fun q => w 1 q - w (-1) q,
    filter_subset_filter _ (Icc_subset_Icc_right hr),?_,?_⟩
  · intro q hq
    have h' (s : ℝ) (he : |s| ≤ 1) :
        |w s q| ≤ C * 3 ^ q.primeFactors.card / (q.totient:ℝ) :=
      h H.lower hr' (half_bound he hf₁ hg₁) q (mem_Icc.mp (mem_filter.mp hq).1).1
    exact (abs_sub _ _).trans ((add_le_add (h' 1 (by norm_num)) (h' (-1) (by norm_num))).trans_eq
      (by ring))
  · intro n
    have hzero (s x : ℝ) (hx : 1 ≤ x) : half f g s x = 0 := by simp [half,hf₀ _ hx,hg₀ _ hx]
    simp only [w,sub_mul,sum_sub_distrib,← square_expansion X H.lower (hzero _),
      half_sum,ef n,eg n,Crown.Mean.normalize,Pi.mul_apply]
    ring

lemma Twin.le (h : Twin X F) (H : Large X) (hc : Skew.Band.mass X ≤ 2*log X) (n : ℤ) :
    |trim F n| ≤ tau n.natAbs ^ 2 * (4*log X) := by
  obtain ⟨R,F,G,_,hL,_,hf,hg,rfl⟩ := h
  have hp : 0 < log X := by linarith [H.log]
  have ht := tau_nonneg n.natAbs
  by_cases hn : n = 0
  · rw [trim,ite_eq_left hn,abs_zero]; positivity
  obtain ⟨_,hl,_⟩ := H.lengths
  have hb := mul_le_mul_of_nonneg_left hc ht
  rw [trim,ite_eq_right hn,Crown.Mean.normalize,abs_div,abs_of_pos hp,Pi.mul_apply,abs_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    ((hf.le (hL.trans (hl.trans H.length_le)) hn).trans hb) ((hg.le (hL.trans (hl.trans H.length_le)) hn).trans hb)
      (abs_nonneg _) (by positivity)) hp.le).trans_eq ?_
  field_simp
  ring

private theorem both_signs (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (hz : g 0 = 0) (X : ℕ) :
    (∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ≤ 2 * ∑ k ∈ Icc 1 (5*X), g k := by
  let S := Icc (-5*(X:ℤ)) (5*X)
  have half (T : Finset ℤ) (ht : T ⊆ S)
      (hi : Set.InjOn Int.natAbs (T : Set ℤ)) :
      (∑ n ∈ T, g n.natAbs) ≤ ∑ k ∈ Icc 1 (5*X), g k := by
    have he : Icc 0 (5*X) = insert 0 (Icc 1 (5*X)) := by
      ext n
      simp only [mem_insert,mem_Icc]
      omega
    calc
      _ ≤ ∑ k ∈ Icc 0 (5*X), g k := by
        refine sum_le_sum_of_injOn Int.natAbs hi ?_ (fun _ _ => le_rfl)
          (fun _ _ _ => hg _)
        intro k hk
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
        obtain ⟨hl,hr⟩ := mem_Icc.mp (ht hn)
        exact mem_Icc.mpr (by omega)
      _ = _ := by rw [he,sum_insert (by simp),hz,zero_add]
  rw [← sum_filter_add_sum_filter_not _ (fun n => 0 ≤ n),two_mul]
  refine add_le_add (half _ (filter_subset _ _) ?_) (half _ (filter_subset _ _) ?_)
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  · intro x hx y hy he
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega

lemma Twin.bulk (h : Twin X F) (H : Large X) (hc : Skew.Band.mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ 2 * ((5*X:ℕ)*(1+log (5*X:ℕ))^16 * (4*log X)^2) := by
  let g := fun n => tau n ^ 4 * (4*log X)^2
  have hg (n) : 0 ≤ g n := mul_nonneg (by positivity) (sq_nonneg _)
  have hz : g 0 = 0 := by simp [g,tau]
  refine le_trans (b:=∑ n ∈ Icc (-5*(X:ℤ)) (5*X), g n.natAbs) ?_ ?_
  · refine sum_le_sum fun n _ => ?_
    have e := h.le H hc n
    exact (sq_le_sq' ((abs_le.mp e).1) (abs_le.mp e).2).trans_eq (by unfold g; ring)
  · refine (both_signs g hg hz X).trans ?_
    unfold g
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (fourth _) (sq_nonneg _)) zero_le_two

theorem Twin.diag (h : Twin X F) (H : Large X) (hc : Skew.Band.mass X ≤ 2*log X) :
    realBulk X (trim F) ≤ (160*3^16) * X * log X^18 := by
  have h0 : 1 ≤ log X := by linarith [H.log]
  have hx := H.pos
  have hh : 1 + log (↑(5*X:ℕ)) ≤ 3 * log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)),H.log]
  have hh' := log_natCast_nonneg (5*X)
  refine (h.bulk H hc).trans ?_
  calc
    _ ≤ 2 * (((5*X:ℕ):ℝ)*(3*log X)^16 * (4*log X)^2) := by gcongr
    _ = _ := by push_cast; ring

theorem twin_diagonal (R : ℕ) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {F W : ℤ → ℝ}, Twin X F → ShortPoly R D W →
      realBulk X (trim F) + realBulk X W ≤ C * X * log X^18 := by
  refine ⟨160*3^16 + 11*(R*D)^2,by positivity,?_⟩
  filter_upwards [large,cheap] with X H hc
  intro F W hf hw
  rw [add_mul,add_mul]
  exact add_le_add (hf.diag H hc) (fixed_diag hw H)


end
end Linnik2.Birch

end

/- DuneWave -/
section
namespace Linnik2.Cubes.Full.Half.Dune
open GridCS Finset Wheel Wheel.Mixed Function Real Filter AP Words Sieve Sieve.Shell Model Landing
open scoped BigOperators Topology Classical
noncomputable section

open Linnik2.Skew.Band.Mean
variable {d b k n N m j i q t s r h : ℕ}
variable {A B C D ε η δ R L ρ : ℝ} {p : Setting}
variable {𝒱 : Ultrafilter Sample} {U : Set FieldAt}
variable {V F G H Z W P₀ E J : FieldAt} {x : Sample}

open Polynomial Polynomial.Chebyshev

def wave (j : ℕ) (z : ℝ) := (T ℝ j).eval z

@[simp] lemma wave_zero (z : ℝ) : wave 0 z = 1 := by simp [wave]
@[simp] lemma wave_one (z : ℝ) : wave 1 z = z := by simp [wave]

lemma wave_rec (j : ℕ) (z : ℝ) : wave (j+2) z = 2*z*wave (j+1) z - wave j z := by
  simp only [wave,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
    show (j:ℤ)+2 = j+1+1 by omega,T_add_one ℝ ((j:ℤ)+1),add_sub_cancel_right,
    eval_sub,eval_mul,eval_X]
  simp

lemma wave_unit {z : ℝ} (hz : |z| ≤ 1) (j : ℕ) : |wave j z| ≤ 1 :=
  abs_le.mpr (eval_T_real_mem_Icc j (Set.mem_Icc.mpr (abs_le.mp hz)))

lemma wave_pos (h : 1 ≤ C) (j : ℕ) : 1 ≤ wave j C :=
  one_le_eval_T_real j h

lemma wave_rise (h : 5/4 < C) :
    2 < exp (arcosh C) ∧ ∀ j, exp (arcosh C)^j/2 ≤ wave j C := by
  have hp : 0 < C := by linarith
  have hc : cosh (log 2) = 5/4 := by rw [cosh_log (by norm_num)]; norm_num
  have ht := (arcosh_lt_arcosh (by norm_num : (0:ℝ) < 5/4) hp).mpr h
  rw [←hc,arcosh_cosh (log_nonneg (by norm_num))] at ht
  refine ⟨(log_lt_iff_lt_exp (by norm_num)).mp ht,fun j => ?_⟩
  unfold wave
  rw [←exp_nat_mul,←cosh_arcosh (show 1 ≤ C by linarith)]
  rw [T_real_cosh,Int.cast_natCast,cosh_arcosh (show 1 ≤ C by linarith),cosh_eq]
  linarith only [exp_pos (-(j*arcosh C))]

def Ahead (j : ℕ) (C a b : ℝ) :=
  0 ≤ a-wave j C ∧ a-wave j C ≤ b-wave (j+1) C

lemma Ahead.step {a b z : ℝ} (h : Ahead j C a b) (hc : 1 ≤ C) (hz : C ≤ z) :
    Ahead (j+1) C b (2*z*b-a) := by
  obtain ⟨ha,hb⟩ := h
  have h₀ := ha.trans hb
  refine ⟨h₀,?_⟩
  rw [show j+1+1 = j+2 by omega,wave_rec]
  have h₁ := wave_pos hc (j+1)
  have h₂ : 0 ≤ b := by linarith only [h₀,h₁]
  linarith only [hb,mul_le_mul_of_nonneg_right hz h₂,mul_le_mul_of_nonneg_right hc h₀]


end
end Linnik2.Cubes.Full.Half.Dune

end
