import Conjectures.Goldbach.BlueLinnikShortTwoPowerVariance.U67
-- SPDX-License-Identifier: Apache-2.0
-- Adapted imports of Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeUnequal.LinnikLedger068 for the common LinnikFiveUnconditional environment.

/- GannetGrid -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}
open Linnik2.Blue
open Pecan (gate)
variable {n m k : ℕ}

def line (i : Fin n) := mark i + 1/(n:ℝ)
def first (i : Fin n) := (1+(line i)^2)/2
def second (i : Fin n) := 1-(1-line i.rev)^2/2

lemma line_mem (i : Fin n) : line i ∈ Set.Ioc (0:ℝ) 1 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rw [line,mark,←add_div]
  exact ⟨by positivity,(div_le_one hn).2 (by exact_mod_cast i.isLt)⟩

lemma line_sum (i : Fin n) : 1 < line i + line i.rev := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hh : (i.val:ℝ)+i.rev.val+1=n := by
    exact_mod_cast (show i.val + i.rev.val + 1 = n from by rw [Fin.val_rev];omega)
  unfold line mark
  field_simp
  linarith only [hh]

lemma scores (i : Fin n) :
    first i ∈ Set.Ioc (0.5:ℝ) 1 ∧ second i ∈ Set.Ioc (0.5:ℝ) 1 ∧
    1.5 < first i + second i := by
  obtain ⟨h₀,h₁⟩ := line_mem i
  obtain ⟨h₂,h₃⟩ := line_mem i.rev
  unfold first second
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (1-line i.rev)]
  nlinarith [mul_pos (show 0 < line i-(1-line i.rev) by linarith only [line_sum i])
    (show 0 < line i+(1-line i.rev) by linarith)]

lemma first_iff (i : Fin n) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    first i ≤ (1+x^2)/2 ↔ line i ≤ x := by
  have h := (line_mem i).1
  rw [first,div_le_div_iff_of_pos_right (by norm_num),add_le_add_iff_left]
  exact sq_le_sq₀ h.le hx.1

lemma second_iff (i : Fin n) (_hx : x ∈ Set.Icc (0:ℝ) 1) :
    second i ≤ (1+x^2)/2 ↔ line i.rev ≤ curl x := by
  rw [second,curl,le_sub_comm,Real.sqrt_le_iff]
  have h := (line_mem i.rev).2
  constructor
  · intro h'
    exact ⟨sub_nonneg.mpr h,by linarith only [h']⟩
  intro h'
  linarith only [h'.2]

lemma sample_one (n : ℕ) [NeZero n] (hx : x ≤ 1) :
    x-1/(n:ℝ) ≤ 𝔼 i : Fin n, gate (line i) x := by
  have he : x-1/(n:ℝ) ≤ climb (x-1/(n:ℝ)) :=
    le_max_of_le_right (le_min ((sub_le_self _ (by positivity)).trans hx) le_rfl)
  refine (he.trans (climb_floor n _)).trans_eq ?_
  exact expect_congr rfl fun i _ => by
    unfold gate line
    split_ifs with h g g
    · rfl
    · exact (g (le_sub_iff_add_le.mp h)).elim
    · exact (h (le_sub_iff_add_le.mpr g)).elim
    · rfl

lemma sample_rev (n : ℕ) [NeZero n] (hx : x ≤ 1) :
    x-1/(n:ℝ) ≤ 𝔼 i : Fin n, gate (line i.rev) x := by
  refine (sample_one n hx).trans_eq ?_
  exact (Fintype.expect_equiv (Fin.revPerm : Equiv.Perm (Fin n)) _ _ (fun _ => rfl)).symm

end
end Linnik2.Finch.Gannet

end

/- GannetVariance -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}
open Linnik2.Blue
open Pecan (gate)
variable {n m k : ℕ}

variable [Nonempty I]

lemma independent (f : I → ℝ) (hf : (𝔼 i, f i) = 0) (n : ℕ) :
    (𝔼 z : Fin n → I, (∑ i, f (z i))^2) = n*(𝔼 i, f i^2) := by
  induction n with
  | zero => simp only [Fin.sum_univ_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,expect_const univ_nonempty,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [←Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => I)) _ _ (fun _ => rfl),
      ←univ_product_univ,expect_product,expect_comm]
    simp only [Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,add_sq,
      expect_add_distrib,←expect_mul,←mul_expect,hf,zero_mul,mul_zero,add_zero,
      expect_const univ_nonempty,ih,Nat.cast_add,Nat.cast_one]
    ring

lemma variance (f : I → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) [NeZero n] :
    (𝔼 z : Fin n → I, ((𝔼 i, f (z i))-(𝔼 i, f i))^2) ≤ 1/(n:ℝ) := by
  let m := 𝔼 i, f i
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : m ∈ Set.Icc (0:ℝ) 1 :=
    ⟨expect_nonneg fun i _ => (hf i).1,expect_le univ_nonempty fun i _ => (hf i).2⟩
  have h₁ : (𝔼 i, (f i-m)) = 0 := by
    rw [expect_sub_distrib,expect_const univ_nonempty,sub_self]
  have h₂ : (𝔼 i, (f i-m)^2) ≤ 1 := by
    apply expect_le univ_nonempty
    intro i _
    nlinarith [hm.1,hm.2,(hf i).1,(hf i).2]
  have he (z : Fin n → I) :
      (𝔼 i, f (z i)) - m = (∑ i, (f (z i)-m))/(n:ℝ) := by
    simpa only [expect_sub_distrib,expect_const univ_nonempty,card_univ,Fintype.card_fin] using
      (expect_eq_sum_div_card (s:=univ) (fun i => f (z i)-m))
  change (𝔼 z : Fin n → I, ((𝔼 i, f (z i))-m)^2) ≤ _
  simp_rw [he,div_pow,div_eq_mul_inv]
  rw [←expect_mul,independent (fun i => f i-m) h₁]
  simp only [←div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hn]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (n:ℝ))]

end
end Linnik2.Finch.Gannet

end

/- GannetWeak -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}
open Linnik2.Blue
open Pecan (gate)
variable {n m k : ℕ}

lemma gate_mem (r x : ℝ) : gate r x ∈ Set.Icc (0:ℝ) 1 := by
  unfold gate
  split <;> simp

lemma cheb {w : I → ℝ} (hδ : 0 < δ) (hs : s+δ ≤ μ)
    (hc : (𝔼 i, (w i-μ)^2) ≤ ε*δ^2) [Nonempty I] :
    1-ε ≤ 𝔼 i, gate s (w i) := by
  have hu (i : I) : (1-gate s (w i))*δ^2 ≤ (w i-μ)^2 := by
    unfold gate
    split
    · simpa using sq_nonneg (w i-μ)
    rename_i h
    have hv : δ ≤ μ-w i := by linarith
    rw [sub_zero,one_mul,show (w i-μ)^2 = (μ-w i)^2 by ring]
    exact (sq_le_sq₀ hδ.le (hδ.le.trans hv)).mpr hv
  have hh := (expect_le_expect (s:=univ) fun i _ => hu i).trans hc
  rw [←expect_mul,expect_sub_distrib,expect_const univ_nonempty] at hh
  linarith only [(le_of_mul_le_mul_right hh (sq_pos_of_pos hδ))]

lemma chance [Nonempty I] (f : I → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (hs : s+δ ≤ 𝔼 i, f i)
    {n : ℕ} [NeZero n] (hn : 1/(n:ℝ) ≤ ε*δ^2) :
    1-ε ≤ 𝔼 z : Fin n → I, gate s (𝔼 j, f (z j)) :=
  cheb hδ hs ((variance f hf n).trans hn)

end
end Linnik2.Finch.Gannet

end

/- GannetCoins -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}
open Linnik2.Blue
open Pecan (gate)
variable {n m k : ℕ}

def heads (v : I → ℝ) (z : I × Fin n) :=
  gate (first z.2) ((1+(v z.1)^2)/2)

def tails (v : I → ℝ) (z : I × Fin n) :=
  gate (second z.2) ((1+(v z.1)^2)/2)

variable [Nonempty I] [NeZero n] (v : I → ℝ)

lemma mean_heads (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 i, v i)-1/(n:ℝ) ≤ 𝔼 z : I × Fin n, heads v z := by
  have he (i : I) (j : Fin n) : heads v (i,j) = gate (line j) (v i) := by
    simp only [heads, gate,first_iff j (hv i)]
  have ha := expect_le_expect (s:=univ) fun i _ => sample_one n (hv i).2
  rw [expect_sub_distrib,expect_const univ_nonempty] at ha
  rw [←univ_product_univ,expect_product]
  simp only [he]
  exact ha

lemma mean_tails (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) :
    weight v-1/(n:ℝ) ≤ 𝔼 z : I × Fin n, tails v z := by
  have he (i : I) (j : Fin n) : tails v (i,j) = gate (line j.rev) (curl (v i)) := by
    simp only [tails,gate,second_iff j (hv i)]
  have ha := expect_le_expect (s:=univ) fun i _ =>
    sample_rev n ((curl_le (hv i)).2.trans (hv i).2)
  rw [expect_sub_distrib,expect_const univ_nonempty] at ha
  rw [←univ_product_univ,expect_product]
  simp only [he]
  exact ha

variable [NeZero m]

lemma head_gate (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hr : r+2*δ ≤ 𝔼 i, v i) (hn : 1/(n:ℝ) ≤ δ)
    (hm : 1/(m:ℝ) ≤ ε*δ^2) :
    1-ε ≤ 𝔼 z : Fin m → I × Fin n, gate r (𝔼 j, heads v (z j)) := by
  refine chance _ (fun _ => gate_mem ..) hδ (le_trans ?_ (mean_heads v hv)) hm
  linarith only [hn,hr]

lemma tail_gate (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ)
    (hs : s+2*δ ≤ weight v) (hn : 1/(n:ℝ) ≤ δ)
    (hm : 1/(m:ℝ) ≤ ε*δ^2) :
    1-ε ≤ 𝔼 z : Fin m → I × Fin n, gate s (𝔼 j, tails v (z j)) := by
  refine chance _ (fun _ => gate_mem ..) hδ (le_trans ?_ (mean_tails v hv)) hm
  linarith only [hn,hs]

end
end Linnik2.Finch.Gannet

end

/- GannetDraw -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}

variable {p : I → ℝ} {W : Finset (Finset I)} {S T : Finset I}

def draw (p : I → ℝ) (S : Finset I) :=
  (∏ j ∈ S, p j) * ∏ j ∈ univ \ S, (1-p j)

def chanceOf (p : I → ℝ) (W : Finset (Finset I)) := ∑ S ∈ W, draw p S

lemma draw_nn (h : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (S : Finset I) :
    0 ≤ draw p S := mul_nonneg (prod_nonneg fun j _ => (h j).1)
      (prod_nonneg fun j _ => sub_nonneg.mpr (h j).2)

lemma law (p : I → ℝ) : chanceOf p univ.powerset = 1 := by
  rw [chanceOf]
  simpa only [draw,add_sub_cancel,add_sub_cancel_left,prod_const_one, add_sub_cancel_right,add_sub_assoc,add_comm] using
    (Finset.prod_add p (fun i => 1-p i) univ).symm

lemma chance_mem (h : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (W : Finset (Finset I)) :
    chanceOf p W ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sum_nonneg fun j _ => draw_nn h j,?_⟩
  refine le_trans ?_ (law p).le
  exact sum_le_sum_of_subset_of_nonneg (fun t _ => mem_powerset.mpr (subset_univ t))
    (fun i _ _ => draw_nn h i)

omit [Fintype I] in
lemma miss_one (h : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (S : Finset I) (hp : ∀ j ∈ S, 1-p j ≤ μ) :
    1-∏ j ∈ S, p j ≤ S.card*μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    specialize ih (fun i hi => hp i (mem_insert_of_mem hi))
    have hh := hp j (mem_insert_self ..)
    rw [prod_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
    have hv := mul_le_of_le_one_right (sub_nonneg.mpr (h j).2)
      (prod_le_one₀ (s:=S) (fun i _ => (h i).1) (fun i _ => (h i).2))
    linarith only [hv,hh,ih]

end
end Linnik2.Finch.Gannet

end

/- GannetForce -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}

variable {p : I → ℝ} {W : Finset (Finset I)} {S T : Finset I}

lemma forced (h : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (hW : ∀ T, S ⊆ T → T ∈ W) :
    ∏ j ∈ S, p j ≤ chanceOf p W := by
  let f : I → ℝ := fun j => if j ∈ S then 0 else 1-p j
  have hh : ∏ j ∈ S, p j = ∏ j, (p j+f j) := by
    calc
      _ = ∏ j ∈ S, (p j+f j) :=
        prod_congr rfl fun j hj => by simp [f,hj]
      _ = _ := prod_subset (subset_univ S) fun j _ hj => by simp [f,hj]
  let g : Finset I → ℝ := fun T => (∏ j ∈ T, p j) * ∏ j ∈ univ \ T, f j
  have hg : ∀ T ∈ univ.powerset, T ∉ W → g T = 0 := by
    intro T _ hT
    obtain ⟨j,hj,ht⟩ := not_subset.mp (mt (hW T) hT)
    have hz : ∏ j ∈ univ \ T, f j = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨mem_univ j,ht⟩) (by simp [f,hj])
    unfold g
    rw [hz,mul_zero]
  have hw : W ⊆ univ.powerset := fun T _ => mem_powerset.mpr (subset_univ T)
  rw [hh,Finset.prod_add]
  change ∑ T ∈ univ.powerset, g T ≤ _
  rw [←sum_subset hw hg]
  refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun j _ => (h j).1)
  apply Finset.prod_le_prod₀
  · intro i _
    unfold f
    split
    · exact le_rfl
    exact sub_nonneg.mpr (h i).2
  intro i _
  unfold f
  split
  · exact sub_nonneg.mpr (h i).2
  exact le_rfl

lemma nearly (h : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (hμ : 0 ≤ μ)
    (hW : ∀ T, S ⊆ T → T ∈ W) (hp : ∀ j ∈ S, 1-p j ≤ μ) :
    1-chanceOf p W ≤ (Fintype.card I:ℝ)*μ := by
  refine (sub_le_sub_left (forced h hW) 1).trans ((miss_one h S hp).trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) hμ

end
end Linnik2.Finch.Gannet

end

/- GannetQuorum -/
section
namespace Linnik2.Finch.Gannet
open Function Finset Real Filter ZMod Cairn
open scoped BigOperators Classical ComplexConjugate Topology
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {r s t a b c x y δ ε μ : ℝ}

def quorum (I : Type) [Fintype I] (r : ℝ) :=
  univ.filter fun S : Finset I => r*Fintype.card I ≤ S.card

lemma enters {S : Finset I} :
    S ∈ quorum I r ↔ r*Fintype.card I ≤ S.card := by simp [quorum]

variable [Nonempty I]

lemma intersect (h : 1 < r+s) {S T : Finset I} (hS : S ∈ quorum I r) (hT : T ∈ quorum I s) :
    ∃ j, j ∈ S ∧ j ∈ T := by
  by_contra! hn
  have hd : Disjoint S T := disjoint_left.mpr (fun _ hj => hn _ hj)
  have hq : ((S.card:ℝ) + T.card) ≤ Fintype.card I := by
    exact_mod_cast (card_union_of_disjoint hd).symm.le.trans (card_le_univ (S ∪ T))
  have hh := mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr (Fintype.card_pos (α:=I)) : 0 < (Fintype.card I:ℝ))
  linarith only [hh,hq,enters.mp hS,enters.mp hT]

open Pecan (gate)

lemma into {p a X : I → ℝ} (h : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (hμ : 0 ≤ μ)
    (hp : ∀ j, a j ≤ X j → 1-p j ≤ μ)
    (hr : r ≤ 𝔼 j, gate (a j) (X j)) :
    1-chanceOf p (quorum I r) ≤ (Fintype.card I:ℝ)*μ := by
  let S := univ.filter fun j => a j ≤ X j
  have hv : (𝔼 j, gate (a j) (X j)) = S.card/(Fintype.card I:ℝ) := by
    rw [expect_eq_sum_div_card,card_univ]
    simp [S,gate]
  rw [hv,le_div_iff₀ (by positivity)] at hr
  exact nearly (S:=S) h hμ (fun T hT => enters.mpr
    (hr.trans (by exact_mod_cast card_le_card hT))) (fun j hj => hp _ (mem_filter.mp hj).2)

end
end Linnik2.Finch.Gannet

end

/- GannetCross -/
section
namespace Linnik2.Finch.Gannet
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

def clash (L : Lane) (D i : ℕ) (p q : ℕ → ZMod N → ℝ) :=
  L.hit D i p ∧ L.visit D i q ∨ L.visit D i p ∧ L.hit D i q

variable [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)]

lemma shift_strong (hp : L.hit D i p) :
    L.hit D i (fun j => wave ρ D N * p j) := by
  let : Chosen L.credit := L.use
  exact law_path ρ hp

lemma clash.pairing (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : clash L D i p q') (hz : L.read d₀ k b₀ D i z a b) :
    |pair z (act (p i) f * act (wave ρ D N) (act (q' i) f))| ≤ ε := by
  rcases hp with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact Lane.cross ρ ht hf hp hq hz
  have he := Lane.control ht hf (shift_strong ρ hq) hp hz
  rw [mul_comm,←act_mul ((law_level ρ D N).even) (Lane.even (L.move hq))]
  exact he

omit [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)] in
lemma act_sum (u : I → ZMod N → ℝ) (hu : ∀ j, Sym (u j)) (f : ZMod N → ℝ) :
    act (∑ j, u j) f = ∑ j, act (u j) f := by
  have he (S : Finset I) : Sym (∑ j ∈ S, u j) := by
    intro x
    simp only [Finset.sum_apply]
    exact sum_congr rfl fun j _ => hu j _
  suffices ∀ S : Finset I, act (∑ j ∈ S, u j) f = ∑ j ∈ S, act (u j) f from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    apply Cardoon.ext_coeff
    intro x
    rw [Cardoon.coeff_act (show Sym (0 : ZMod N → ℝ) from fun _ => rfl)]
    simp [coeff]
  | @insert j S hj ih =>
    rw [sum_insert hj,sum_insert hj,charge_add (hu _) (he S),ih]

omit [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)] in
lemma pair_sum (z : ZMod N → ℝ) (u : I → ZMod N → ℝ) :
    pair z (∑ j, u j) = ∑ j, pair z (u j) := by
  simp only [pair,Finset.sum_apply,mul_sum,expect_sum_comm]

end
end Linnik2.Finch.Gannet

end

/- GannetStage -/
section
namespace Linnik2.Finch.Gannet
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

variable {C : I → J → Lane} {w' : ℕ → ZMod N → ℝ}

structure Stage (L : Lane) (C : I → J → Lane) (D i : ℕ)
    (p q e : ℕ → ZMod N → ℝ) : Prop where
  main : L.hit D i p
  basic : L.visit D i q
  price : Fare (q i + e i) (Fennel.charge i)
  high : Level D (p i)
  low : Level D (q i + e i)
  bound : ∀ x, p i x ∈ Set.Icc (0:ℝ) 1
  safe : ∀ x, (q i + e i) x ∈ Set.Icc (0:ℝ) 1
  parts : ∃ (u : I → ℕ → ZMod N → ℝ) (v : J → ℕ → ZMod N → ℝ),
    (∀ x, Sym (u x i)) ∧ (∀ y, Sym (v y i)) ∧ (p i = ∑ x, u x i) ∧
    (e i = ∑ y, v y i) ∧ ∀ x y, clash (C x y) D i (u x) (v y)

def units (I J : Type) [Fintype I] [Fintype J] : ℝ :=
  (Fintype.card I:ℝ)*Fintype.card J + 2

lemma units_ge (I J : Type) [Fintype I] [Fintype J] : 1 ≤ units I J := by
  unfold units
  linarith only [show 0 ≤ (Fintype.card I:ℝ)*Fintype.card J by positivity]

lemma arr_sum {e : I → J → ℝ} (h : ∀ x y, |e x y| ≤ ε) :
    |∑ x, ∑ y, e x y| ≤ (Fintype.card I:ℝ)*Fintype.card J*ε := by
  have hu : |∑ x, ∑ y, e x y| ≤ ∑ _ : I, ∑ _ : J, ε := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => h _ _)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using hu

variable [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)]

lemma Stage.join (ht : Budget i R a b δ ε) (hf : Near d₀ k b₀ R δ f)
    (hp : Stage L C D i p q₁ q₂) (hz : ∀ x y, (C x y).read d₀ k b₀ D i z a b) :
    |pair z (act (p i) f * act (wave ρ D N) (act (q₂ i) f))| ≤
      (Fintype.card I:ℝ)*Fintype.card J*ε := by
  obtain ⟨u,v,hu,hv,he,hh,hp'⟩ := hp.parts
  let A := linear ((law_level ρ D N).even)
  rw [he,hh,act_sum _ hu,act_sum _ hv]
  change |pair z ((∑ x, act (u x i) f) * A (∑ y, act (v y i) f))| ≤ _
  rw [map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum,pair_sum]
  exact arr_sum fun x y => clash.pairing ρ ht hf (hp' x y) (hz x y)

end
end Linnik2.Finch.Gannet

end

/- GannetTransfer -/
section
namespace Linnik2.Finch.Gannet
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

lemma enlarge (h : Budget i R a b δ (ε/units I J)) (he : 0 ≤ ε) : Budget i R a b δ ε := by
  have h₀ := div_le_self he (units_ge I J)
  exact ⟨h.big,h.first,h.second,h.rad,h.high.trans h₀,h.low.trans h₀,h.one.trans h₀⟩

variable [NeZero (span d₀ N)] [NeZero D] [NeZero (span D N)]

lemma Stage.cross (ht : Budget i R a b δ (ε/units I J)) (hf : Near d₀ k b₀ R δ f)
    (hp : Stage L C D i p q₁ q₂) (ha : L.read d₀ k b₀ D i z a b)
    (hb : ∀ x y, (C x y).read d₀ k b₀ D i z a b) (he : 0 ≤ ε) :
    |pair z (act (p i) f * act (wave ρ D N) (act (q₁ i+q₂ i) f - act (p i) f))| ≤ 2*ε := by
  have h₁ := Lane.cross ρ ht hf hp.main hp.basic ha
  have h₂ := Stage.join ρ ht hf hp hb
  have hc : Sym (q₂ i) := by
    intro x
    have hh := hp.low.even x
    simp only [Pi.add_apply,Lane.even hp.basic x,add_right_inj] at hh
    exact hh
  have h₃ := Lane.cross ρ ht hf hp.main (L.move hp.main) ha
  have ha' (a b : ZMod N → ℝ) :
      act (wave ρ D N) (a+b) = act (wave ρ D N) a + act (wave ρ D N) b :=
    map_add (linear ((law_level ρ D N).even)) _ _
  have hs' (a b : ZMod N → ℝ) :
      act (wave ρ D N) (a-b) = act (wave ρ D N) a - act (wave ρ D N) b :=
    map_sub (linear ((law_level ρ D N).even)) _ _
  rw [charge_add (Lane.even hp.basic) hc,hs',ha',mul_sub,mul_add,pair_split]
  exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
    (by
      have hu := div_mul_cancel₀ ε (zero_lt_one.trans_le (units_ge I J)).ne'
      unfold units at *
      linarith only [he,hu]))

end
end Linnik2.Finch.Gannet

end

/- GannetReport -/
section
namespace Linnik2.Finch.Gannet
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

theorem Stage.report (hx₀ : Budget i R a b δ (ε/units I J)) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R δ f) (hp : Stage L C D i p q₁ q₂)
    (hr : L.review d₀ k b₀ D i P Y Ω W a b)
    (hr₁ : ∀ x y, (C x y).review d₀ k b₀ D i P Y Ω W a b) (he : 0 ≤ ε) :
    Report P Ω W (act (p i) f) (act (q₁ i+q₂ i) f - act (p i) f)
      (act (wave ρ D N) (act (q₁ i+q₂ i) f - act (p i) f)) f ε := by
  have hread : ∀ x y, (C x y).read d₀ k b₀ D i (Y-Ω) a b := by
    intro x y
    let : Chosen (C x y).credit := (C x y).use
    exact (hr₁ x y).read
  let : Chosen L.credit := L.use
  have ht := enlarge hx₀ he
  have h := hf.act hp.high.even (Lane.fare hp.main) (charge_pos i) ht.rad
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
    (le_of_abs_le (Lane.control ht hf hp.main (L.move hp.main) hr.read))
    (le_of_abs_le (Stage.cross ρ hx₀ hf hp hr.read hread he)) (ht.law_twin ρ (g.weaken m m') hr)
    (le_of_abs_le (ht.base hh hh hr.live hr.wheel))
    (le_of_abs_le (ht.base hh hc hr.live hr.wheel)),he',
    ht.base (hf.weaken (total_le i hr') (total_le i ht.rad.le)) endp hr.live hr.wheel,
    ht.base endp endp hr.live hr.wheel⟩

end

variable {M₀ : ℕ} [NeZero M₀]

theorem Stage.settle [NeZero D] [NeZero (span d₀ N)] [NeZero (span D N)]
    (he₀ : 0 < ε) (he : ε ≤ 1) (hd : √(δ*7) ≤ ε)
    (hb : Budget i R a b η (ε/units I J)) (hb₀ : 0 < b₀)
    (hf : Near d₀ k b₀ R η f) (hp : Stage L C D i p q₁ q₂)
    (hh : Area D M₀ P Ω W f z δ ε)
    (hr : Prepared L d₀ k b₀ D i P Y Ω W a b)
    (hr₁ : ∀ x y, Prepared (C x y) d₀ k b₀ D i P Y Ω W a b)
    (hl : Listens M₀ P Ω z (act (lBlend ρ D (p i) (q₁ i+q₂ i)) f) ε) :
    Enough M₀ W f (lJoint ρ D (p i) (q₁ i+q₂ i)) 2.2043 (21*ε) := by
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
end Linnik2.Finch.Gannet

end

/- GannetBooth -/
section
namespace Linnik2.Finch.Gannet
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

abbrev Base := ∀ _D N : ℕ, [NeZero N] → ℕ → ZMod N → ℝ

structure Booth (L : Lane) (C : I → J → Lane) where
  top : Base
  base : Base
  extra : Base
  late : ∀ᶠ i in atTop, ∀ D [NeZero D] N [NeZero N],
    Stage L C D i (top D N) (base D N) (extra D N)

variable (B : Booth L C)

def Booth.layer (D N : ℕ) [NeZero N] (i : ℕ) := B.base D N i + B.extra D N i

def Booth.ready (i : ℕ) :=
  ∀ D [NeZero D] N [NeZero N], Stage L C D i (B.top D N) (B.base D N) (B.extra D N)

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
      lBlend_pay ρ (Lane.fare ht.main) ht.price⟩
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
end Linnik2.Finch.Gannet

end

/- GannetLimit -/
section
namespace Linnik2.Finch.Gannet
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

lemma together {U : Type} {F : Filter U} {p : I → J → U → Prop}
    (h : ∀ x y, ∀ᶠ u in F, p x y u) : ∀ᶠ u in F, ∀ x y, p x y u :=
  eventually_all.mpr fun x => eventually_all.mpr (h x)

variable (B : Booth L C)

theorem many_limit [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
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
  obtain ⟨a,ha,ht⟩ := budget hR (div_pos hη (zero_lt_one.trans_le (units_ge I J)))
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
end Linnik2.Finch.Gannet

end

/- GannetSoft -/
section
namespace Linnik2.Finch.Gannet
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
abbrev Tray := ℕ → (N : ℕ) → ℕ → ZMod N → ℝ
variable {A B : Tray}

def Bounded (A : Tray) :=
  ∀ D [NeZero D] N [NeZero N] i x, A D N i x ∈ Set.Icc (0:ℝ) 1

def Step (A : Tray) (k i : ℕ) :=
  ∀ D [NeZero D] N [NeZero N],
  Level D (A D N i) ∧ Fare (A D N i) (Fennel.charge (i-k)) ∧
    ∀ x, |A D N (i+1) x - A D N i x| ≤ rate (i+k)

structure Soft (A : Tray) : Prop where
  unit : Bounded A
  regular : ∀ k, ∀ᶠ i in atTop, Step A k i

lemma soft_one : Soft 1 := by
  refine ⟨fun _ _ _ _ _ _ => ⟨zero_le_one,le_rfl⟩,fun k =>
    Eventually.of_forall fun i D _ N _ => ⟨Level.unit D N,?_,?_⟩⟩
  · exact (Fare.rule _).mono ((Fare.rule _).nn zero_le_one) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  intro x
  simpa only [Pi.one_apply,sub_self,abs_zero] using (rate_pos (i+k)).le

lemma Soft.compl (h : Soft A) : Soft (1-A) := by
  constructor
  · intro D _ N _ i x
    exact ⟨sub_nonneg.mpr (h.unit D N i x).2,sub_le_self _ (h.unit D N i x).1⟩
  intro k
  filter_upwards [h.regular (k+1),eventually_ge_atTop (k+1)] with i hi hk
  intro D _ N _
  obtain ⟨h₀,h₁,h₂⟩ := hi D N
  have ht := (twice (i-(k+1))).1
  rw [show i-(k+1)+1 = i-k by omega] at ht
  refine ⟨(Level.unit ..).sub h₀,(Fare.rule N).mono ((Fare.rule N).sub
    ((Fare.rule N).nn zero_le_one) h₁) ?_,fun x => ?_⟩
  · exact (add_le_add_left (show 1 ≤ Fennel.charge (i-(k+1)) from
      one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) _).trans ht
  simp only [Pi.sub_apply,Pi.one_apply,sub_sub_sub_cancel_left,abs_sub_comm _ (A D N (i+1) x)]
  have hw := h₂ x
  rw [←add_assoc] at hw
  linarith only [hw,rate_two (i+k),rate_pos (i+k+1)]

lemma soft_zero : Soft 0 := by simpa using soft_one.compl

end
end Linnik2.Finch.Gannet

end

/- GannetMult -/
section
namespace Linnik2.Finch.Gannet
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
variable {A B : Tray}

lemma Soft.mul (h : Soft A) (w : Soft B) : Soft (A*B) := by
  refine ⟨fun D _ N _ i x => prod_mem (h.unit D N i x) (w.unit D N i x),?_⟩
  intro k
  filter_upwards [h.regular (k+1),w.regular (k+1),eventually_ge_atTop (k+1)] with i hi hj hk
  intro D _ N _
  obtain ⟨h₀,h₁,h₂⟩ := hi D N
  obtain ⟨g₀,g₁,g₂⟩ := hj D N
  have ht := (twice (i-(k+1))).2
  rw [show i-(k+1)+1 = i-k by omega] at ht
  refine ⟨h₀.times g₀,(Fare.rule N).mono ((Fare.rule N).mul h₁ g₁) ht,fun x => ?_⟩
  have he := prod_step _ _ _ _ (h.unit D N (i+1) x) (w.unit D N i x)
    (show |A D N (i+1) x - A D N i x| ≤ rate (i+k+1) by simpa only [add_assoc] using h₂ x)
    (show |B D N (i+1) x - B D N i x| ≤ rate (i+k+1) by simpa only [add_assoc] using g₂ x)
  exact he

lemma Soft.add (h : Soft A) (w : Soft B) (hb : Bounded (A+B)) : Soft (A+B) := by
  refine ⟨hb,?_⟩
  intro k
  filter_upwards [h.regular (k+1),w.regular (k+1),eventually_ge_atTop (k+1)] with i hi hj hk
  intro D _ N _
  obtain ⟨h₀,h₁,h₂⟩ := hi D N
  obtain ⟨g₀,g₁,g₂⟩ := hj D N
  have ht := (twice (i-(k+1))).1
  rw [show i-(k+1)+1 = i-k by omega] at ht
  refine ⟨h₀.plus g₀,(Fare.rule N).mono ((Fare.rule N).add h₁ g₁) ht,fun x => ?_⟩
  simp only [Pi.add_apply,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (h₂ x) (g₂ x)).trans ?_)
  rw [←two_mul,←add_assoc]
  exact rate_two _

end
end Linnik2.Finch.Gannet

end

/- GannetFinite -/
section
namespace Linnik2.Finch.Gannet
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
variable {A B : Tray}

omit [Fintype I] in
lemma soft_product {f : I → Tray} (h : ∀ x, Soft (f x)) (S : Finset I) :
    Soft (∏ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using soft_one
  | @insert j S hj ih => rw [prod_insert hj]; exact (h j).mul ih

omit [Fintype I] in
lemma soft_sum {f : I → Tray} (h : ∀ x, Soft (f x)) (S : Finset I)
    (hb : Bounded (∑ x ∈ S, f x)) : Soft (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using soft_zero
  | @insert j S hj ih =>
    rw [sum_insert hj] at hb ⊢
    refine (h j).add (ih ?_) hb
    intro D _ N _ i x
    have h₀ : 0 ≤ (∑ j ∈ S, f j) D N i x := by
      simp only [Finset.sum_apply]
      exact sum_nonneg fun u _ => ((h u).unit D N i x).1
    have h₁ := (hb D N i x).2
    change f j D N i x + (∑ j ∈ S, f j) D N i x ≤ 1 at h₁
    exact ⟨h₀,(le_add_of_nonneg_left ((h j).unit D N i x).1).trans h₁⟩

def Regular (A : Tray) (i : ℕ) := ∀ j, i ≤ j → Step A 0 j

lemma Soft.late (h : Soft A) : ∀ᶠ i in atTop, Regular A i := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h.regular 0)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact fun j hj => hn _ (hi.trans hj)

lemma Regular.now (h : Regular A i) [NeZero D] :
    Level D (A D N i) ∧ Fare (A D N i) (Fennel.charge i) := by
  obtain ⟨hp,ht,_⟩ := h i le_rfl D N
  exact ⟨hp,ht⟩

lemma to_path {ζ : ℝ} [Chosen ζ] [NeZero D] (h : Bounded A) (ha : Regular A i)
    (hl : ∀ j x, Chicory.mean D x ≤ s → A D N j x ≤ lowFee j) :
    Fennel.Path D s i (A D N) := by
  constructor
  · intro j hj
    obtain ⟨hp,ht,_⟩ := ha j hj D N
    refine ⟨hp.even,ht,fun x => ?_,fun x hx => ?_⟩
    · rw [abs_of_nonneg (h D N j x).1]
      exact (h D N j x).2
    rw [abs_of_nonneg (h D N j x).1]
    exact hl _ _ hx
  intro j hj
  exact (ha j hj D N).2.2

end
end Linnik2.Finch.Gannet

end

/- GannetDepth -/
section
namespace Linnik2.Finch.Gannet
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
variable {A B : Tray}

lemma twice_late (hb : 1 ≤ b) (k : ℕ) :
    ∀ᶠ i in atTop, ∀ (N : ℕ) [NeZero N] (F : ZMod N → ℝ),
      Fare F b → Fare (coat (2*i) F) (Fennel.charge (i-k)) := by
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop (5*b)).exists
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<2)).eventually_ge_atTop ((1+4*b*(1+b))^16)).exists
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    (ScreenOp.ratio (n+m*3^(2*k+4)) (by decide : 0 < 9) (by decide : 9 < 16))
  filter_upwards [eventually_ge_atTop (j+k)] with i hi
  have he := hj (i-k) (by omega)
  intro N _ F hF
  refine (Fare.rule N).mono (coat_fare hF hb hm _)
    ((mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_)
  rw [←pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  rw [show 2*i+4 = 2*k+4+2*(i-k) by omega,pow_add,←mul_assoc m,pow_mul]
  rw [add_mul] at he
  exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _).trans he

lemma rate_down {i j : ℕ} (h : i ≤ j) : rate j ≤ rate i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma smooth_step {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hk : k+1 ≤ i) :
    |tint (2*(i+1)) x - tint (2*i) x| ≤ rate (i+k) := by
  rw [show 2*(i+1)=2*i+1+1 by omega]
  refine (abs_sub_le _ (tint (2*i+1) x) _).trans
    ((add_le_add (tint_step hx (2*i+1)) (tint_step hx (2*i))).trans ?_)
  refine le_trans ?_ (rate_two (i+k))
  rw [two_mul (rate _)]
  exact add_le_add (rate_down (by omega)) (rate_down (by omega))

end
end Linnik2.Finch.Gannet

end

/- GannetRay -/
section
namespace Linnik2.Finch.Gannet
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
variable {A B : Tray}

def dimmed (L : Lane) (r : ℝ) (A : Tray) :=
  ∀ D [NeZero D] N [NeZero N] i x, L.glow D x ≤ r → A D N i x ≤ lowFee i

def bright (L : Lane) (r μ : ℝ) (A : Tray) :=
  ∀ D [NeZero D] N [NeZero N] i x, lowFee i ≤ μ/2 → r ≤ L.glow D x → 1 - A D N i x ≤ μ

variable {ζ : ℝ} [Chosen ζ] (p₀ : Lens s r μ)

def ray : Tray := fun D N =>
  if h : N ≠ 0 then
    letI : NeZero N := ⟨h⟩
    fun i => p₀.form (2*i) D N
  else 0

lemma ray_at (D N : ℕ) [NeZero N] (i : ℕ) :
    ray p₀ D N i = p₀.form (2*i) D N := by
  rw [ray,dite_eq_left (NeZero.ne N)]

lemma soft_ray : Soft (ray p₀) := by
  constructor
  · intro D _ N _ i x
    rw [ray_at]
    exact p₀.bounds _ x
  intro k
  filter_upwards [twice_late (show 1 ≤ p₀.bill from le_max_left ..) k,
    eventually_ge_atTop (k+1)] with i hm hi
  intro D _ N _
  rw [ray_at,ray_at]
  exact ⟨Level.lens _ _,hm N _ (p₀.paid D N),fun x => smooth_step (p₀.calm x) hi⟩

variable (L₀ : Lane)

lemma certificate (T : Lens s r μ) (L₀ : Lane) [NeZero D]
    (he : ∀ x : ZMod N, L₀.glow D x = Chicory.mean D x) (i : ℕ) (x : ZMod N) :
    (L₀.glow D x ≤ s → ray T D N i x ≤ lowFee i) ∧
    (lowFee i ≤ μ/2 → r ≤ L₀.glow D x → 1-ray T D N i x ≤ μ) := by
  rw [he,ray_at]
  have hh := lowFee_anti (show i ≤ 2*i by omega)
  exact ⟨fun hx => (T.below _ _ hx).trans hh,fun hi hx => T.above (hh.trans hi) _ hx⟩

end
end Linnik2.Finch.Gannet

end

/- GannetPair -/
section
namespace Linnik2.Finch.Gannet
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
variable {A B : Tray}

structure FilterPair (L : Lane) (r t μ : ℝ) where
  high : Tray
  low : Tray
  soft : Soft high
  smooth : Soft low
  dim : dimmed L L.s high
  faint : dimmed L L.u low
  lit : bright L r μ high
  glow : bright L t μ low

def rays (P₁ : Sheet L r t μ) : FilterPair L r t μ := by
  let : Chosen L.credit := L.use
  refine ⟨ray P₁.top,ray P₁.base,soft_ray _,soft_ray _,?_,?_,?_,?_⟩
  · intro D _ N _ i x
    exact (certificate P₁.top L (D:=D) (fun _ => rfl) i x).1
  · intro D _ N _ i x
    exact (certificate P₁.base L (D:=D) (fun _ => rfl) i x).1
  · intro D _ N _ i x
    exact (certificate P₁.top L (D:=D) (fun _ => rfl) i x).2
  intro D _ N _ i x
  exact (certificate P₁.base L (D:=D) (fun _ => rfl) i x).2

def Below (A B : Tray) := ∀ D [NeZero D] N [NeZero N] i x, A D N i x ≤ B D N i x

lemma Below.trans {U : Tray} (h : Below A B) (g : Below B U) : Below A U :=
  fun D _ N _ i x => le_trans (h D N i x) (g D N i x)

lemma Below.mul_left (ha : Bounded A) (hb : Bounded B) : Below (A*B) A :=
  fun D _ N _ i x => mul_le_of_le_one_right (ha D N i x).1 (hb D N i x).2

lemma Below.mul_right (ha : Bounded A) (hb : Bounded B) : Below (A*B) B :=
  fun D _ N _ i x => mul_le_of_le_one_left (hb D N i x).1 (ha D N i x).2

lemma dimmed.mono (h : dimmed L s A) (hb : Below B A) : dimmed L s B :=
  fun D _ N _ i x hx => (hb D N i x).trans (h D N i x hx)

lemma dimmed.hit (h : dimmed L L.s A) (hu : Bounded A) (hr : Regular A i) [NeZero D] :
    L.hit D i (A D N) := by
  let : Chosen L.credit := L.use
  exact to_path hu hr (h D N)

lemma dimmed.visit (h : dimmed L L.u A) (hu : Bounded A) (hr : Regular A i) [NeZero D] :
    L.visit D i (A D N) := by
  let : Chosen L.credit := L.use
  exact to_path hu hr (h D N)

end
end Linnik2.Finch.Gannet

end

/- GannetItem -/
section
namespace Linnik2.Finch.Gannet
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
variable {A B : Tray}

variable {U V : I → Tray} {W : Finset (Finset I)} {S : Finset I}

def item (U : I → Tray) (S : Finset I) : Tray :=
  (∏ j ∈ S, U j) * ∏ j ∈ univ \ S, (1-U j)

def cut (U : I → Tray) (W : Finset (Finset I)) : Tray :=
  ∑ S ∈ W, item U S

lemma item_at (U : I → Tray) (S : Finset I) (D N i : ℕ) (x : ZMod N) :
    item U S D N i x = draw (fun j => U j D N i x) S := by
  simp only [item,draw,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Finset.prod_apply]

lemma cut_at (U : I → Tray) (W : Finset (Finset I)) (D N i : ℕ) (x : ZMod N) :
    cut U W D N i x = chanceOf (fun j => U j D N i x) W := by
  simp only [cut,chanceOf,Finset.sum_apply,item_at]

lemma item_soft (h : ∀ j, Soft (U j)) (S : Finset I) : Soft (item U S) :=
  (soft_product h S).mul (soft_product (fun j => (h j).compl) _)

lemma cut_soft (h : ∀ j, Soft (U j)) (W : Finset (Finset I)) : Soft (cut U W) := by
  have hb : Bounded (cut U W) := by
    intro D _ N _ i x
    rw [cut_at]
    exact chance_mem (fun j => (h j).unit D N i x) W
  exact soft_sum (item_soft h) W hb

lemma item_below (h : ∀ j, Soft (U j)) {j : I} (hj : j ∈ S) :
    Below (item U S) (U j) := by
  intro D _ N _ i x
  rw [item_at,draw]
  let p : I → ℝ := fun a => U a D N i x
  have hp (a : I) : p a ∈ Set.Icc (0:ℝ) 1 := (h a).unit D N i x
  refine (mul_le_of_le_one_right (prod_nonneg fun a _ => (hp a).1)
    (prod_le_one₀ (fun a _ => sub_nonneg.mpr (hp a).2)
      fun a _ => sub_le_self _ (hp a).1)).trans ?_
  rw [←mul_prod_erase S p hj]
  exact mul_le_of_le_one_right (hp j).1
    (prod_le_one₀ (fun a _ => (hp a).1) fun a _ => (hp a).2)

end
end Linnik2.Finch.Gannet

end

/- GannetAssembly -/
section
namespace Linnik2.Finch.Gannet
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
variable {A B : Tray}

variable {U : I → Tray} {V : J → Tray} {E : Tray} {C : I → J → Lane}

def screen (K : Lane) (A B : Tray) :=
  dimmed K K.s A ∧ dimmed K K.u B ∨ dimmed K K.u A ∧ dimmed K K.s B

lemma screen.clash_at (h : screen K A B) (ha : Soft A) (hb : Soft B)
    (hra : Regular A i) (hrb : Regular B i) [NeZero D] :
    clash K D i (A D N) (B D N) := by
  rcases h with ⟨h,g⟩|⟨h,g⟩
  · exact Or.inl ⟨h.hit ha.unit hra,g.visit hb.unit hrb⟩
  exact Or.inr ⟨h.visit ha.unit hra,g.hit hb.unit hrb⟩

def lift (A : Tray) : Base := fun D N _ => A D N

structure Assembly (L : Lane) (C : I → J → Lane) (A B E : Tray) : Prop where
  main : Soft A
  basic : Soft B
  total : Soft (B+E)
  dim : dimmed L L.s A
  faint : dimmed L L.u B
  parts : ∃ U : I → Tray, ∃ V : J → Tray, (∀ j, Soft (U j)) ∧ (∀ j, Soft (V j)) ∧
    (A = ∑ x, U x) ∧ (E = ∑ y, V y) ∧ (∀ x y, screen (C x y) (U x) (V y))

def Assembly.work (h : Assembly L C A B E) : Booth L C where
  top := lift A
  base := lift B
  extra := lift E
  late := by
    obtain ⟨U,V,hu,hv,he,hg,hw⟩ := h.parts
    filter_upwards [h.main.late,h.basic.late,h.total.late,
      eventually_all.mpr fun x => (hu x).late,
      eventually_all.mpr fun y => (hv y).late] with i hm hb ht hu' hv'
    intro D _ N _
    refine ⟨h.dim.hit h.main.unit hm,h.faint.visit h.basic.unit hb,
      (ht.now (D:=D) (N:=N)).2,(hm.now (D:=D) (N:=N)).1,(ht.now (D:=D) (N:=N)).1,
      h.main.unit D N i,h.total.unit D N i,?_⟩
    refine ⟨fun x => U x D N, fun y => V y D N,fun x => (hu' x).now.1.even,
      fun y => (hv' y).now.1.even,?_,?_, fun x y =>
      (hw x y).clash_at (hu _) (hv _) (hu' _) (hv' _)⟩
    · simp only [lift,he,Finset.sum_apply]
    simp only [lift,hg,Finset.sum_apply]

end
end Linnik2.Finch.Gannet

end

/- GannetSplit -/
section
namespace Linnik2.Finch.Gannet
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
variable {A B : Tray}

variable {U V : I → Tray} {M : I → Lane} {H₀ H₁ : Finset (Finset I)} {E : Tray}

lemma screen.down {A₁ B₁ : Tray} (h : screen L A B) (ha : Below A₁ A) (hb : Below B₁ B) :
    screen L A₁ B₁ := by
  rcases h with ⟨h,g⟩|⟨h,g⟩
  · exact Or.inl ⟨h.mono ha,g.mono hb⟩
  exact Or.inr ⟨h.mono ha,g.mono hb⟩

lemma cut_cast (A : Tray) (U : I → Tray) (W : Finset (Finset I)) :
    A * cut U W = ∑ s : ↥W, A * item U s.val := by
  rw [cut,Finset.mul_sum]
  exact (Finset.sum_attach W (fun S => A * item U S)).symm

lemma union_soft (hb : Soft B) (he : Soft E) : Soft (B+(1-B)*E) := by
  apply hb.add (hb.compl.mul he)
  intro D _ N _ i x
  rw [show (B+(1-B)*E) D N i x = B D N i x + E D N i x*(1-B D N i x) by
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,mul_comm] ]
  exact Lilac.link _ _ (hb.unit D N i x) (he.unit D N i x)

theorem split {j : ↥H₀ → ↥H₁ → I}
    (h : ∀ x y, (j x y) ∈ x.val ∧ (j x y) ∈ y.val)
    (hA : Soft A) (hB : Soft B) (ha : dimmed L L.s A) (hb : dimmed L L.u B)
    (hu : ∀ i, Soft (U i)) (hv : ∀ i, Soft (V i))
    (hm : ∀ i, screen (M i) (U i) (V i)) :
    Assembly L (fun x y => M (j x y))
      (A * cut U H₀) B ((1-B) * cut V H₁) := by
  refine ⟨hA.mul (cut_soft hu _),hB,union_soft hB (cut_soft hv _),
    ha.mono (Below.mul_left hA.unit (cut_soft hu _).unit),hb,?_⟩
  refine ⟨fun x => A * item U x.val,fun y => (1-B) * item V y.val,
    fun x => hA.mul (item_soft hu _),fun y => hB.compl.mul (item_soft hv _),
    cut_cast _ _ _,cut_cast _ _ _,?_⟩
  intro x y
  exact (hm (j x y)).down
    ((Below.mul_right hA.unit (item_soft hu _).unit).trans (item_below hu (h x y).1))
    ((Below.mul_right hB.compl.unit (item_soft hv _).unit).trans (item_below hv (h x y).2))

end
end Linnik2.Finch.Gannet

end

/- GannetTeam -/
section
namespace Linnik2.Finch.Gannet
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

structure Team (M : I → Lane) (A B : I → ℝ) (μ : ℝ) where
  up : I → Tray
  down : I → Tray
  strong : ∀ i, Soft (up i)
  weak : ∀ i, Soft (down i)
  cross : ∀ i, screen (M i) (up i) (down i)
  front : ∀ i, bright (M i) (A i) μ (up i)
  rear : ∀ i, bright (M i) (B i) μ (down i)

lemma one_pair (h : Fits L (max r t) (min r t)) (hμ : 0 < μ) :
    ∃ p q : Tray, Soft p ∧ Soft q ∧ screen L p q ∧ bright L r μ p ∧ bright L t μ q := by
  rcases le_total t r with he|he
  · rw [max_eq_left he,min_eq_right he] at h
    obtain ⟨X⟩ := h _ hμ
    let P := rays X
    exact ⟨P.high,P.low,P.soft,P.smooth,Or.inl ⟨P.dim,P.faint⟩,P.lit,P.glow⟩
  rw [max_eq_right he,min_eq_left he] at h
  obtain ⟨X⟩ := h _ hμ
  let P := rays X
  exact ⟨P.low,P.high,P.smooth,P.soft,Or.inr ⟨P.faint,P.dim⟩,P.glow,P.lit⟩

omit [Fintype I] in
lemma team (h : ∀ i, Fits (M i) (max (A i) (B i)) (min (A i) (B i)))
    (hμ : 0 < μ) : Nonempty (Team M A B μ) := by
  choose u v hu hv hs h₁ h₂ using fun i => one_pair (h i) hμ
  exact ⟨⟨u,v,hu,hv,hs,h₁,h₂⟩⟩

variable [Nonempty I] (P₁ : FilterPair L r t μ) (U : Team M A B μ)

def seat (h : 1 < r'+t') (x : ↥(quorum I r')) (y : ↥(quorum I t')) :=
  Classical.choose (intersect h x.property y.property)

def layout (h : 1 < r'+t') : Booth L (fun x y => M (seat h x y)) :=
  (Gannet.split (H₀:=quorum I r') (H₁:=quorum I t') (j:=seat h)
    (fun x y => Classical.choose_spec (intersect h x.property y.property))
    P₁.soft P₁.smooth P₁.dim P₁.faint U.strong U.weak U.cross).work

end
end Linnik2.Finch.Gannet

end

/- GannetAward -/
section
namespace Linnik2.Finch.Gannet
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
variable [Nonempty I] (P₁ : FilterPair L r t μ) (U : Team M A B μ)
variable [NeZero D]

def award (ρ : Pine.Law) (L : Lane) (M : I → Lane) (A B : I → ℝ)
    (r t r' t' : ℝ) (D : ℕ) (x : ZMod N) :=
  (1-wave ρ D N x)*(if r ≤ L.glow D x ∧ r' ≤ 𝔼 j, Pecan.gate (A j) ((M j).glow D x)
    then (1:ℝ) else 0) +
  wave ρ D N x*(if t ≤ L.glow D x ∨ t' ≤ 𝔼 j, Pecan.gate (B j) ((M j).glow D x)
    then (1:ℝ) else 0)

lemma top_earned (h : 1 < r'+t') (hμ : 0 ≤ μ)
    (he : ((Fintype.card I:ℝ)+1)*μ ≤ ε) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-ε)*(if r ≤ L.glow D x ∧ r' ≤ 𝔼 j, Pecan.gate (A j) ((M j).glow D x)
    then (1:ℝ) else 0) ≤
    2*(layout P₁ U h).top D N i x - ((layout P₁ U h).top D N i x)^2 := by
  let H := P₁.high
  let K := cut U.up (quorum I r')
  change _ ≤ 2*(H D N i x * K D N i x) - (H D N i x * K D N i x)^2
  have hh := P₁.soft.unit D N i x
  have hk := (cut_soft U.strong (quorum I r')).unit D N i x
  apply back_gate (prod_mem hh hk)
  rintro ⟨h₁,h₂⟩
  have hv : 1-K D N i x ≤ (Fintype.card I:ℝ)*μ := by
    unfold K
    rw [cut_at]
    exact into (fun j => (U.strong j).unit D N i x) hμ
      (fun j => U.front j D N i x hi) h₂
  have ha : 1-H D N i x ≤ μ := P₁.lit D N i x hi h₁
  have hb : 0 ≤ (1-H D N i x)*(1-K D N i x) :=
    mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hk.2)
  linarith only [ha,hb,hv,he]

end
end Linnik2.Finch.Gannet

end

/- GannetRear -/
section
namespace Linnik2.Finch.Gannet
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
variable [Nonempty I] (P₁ : FilterPair L r t μ) (U : Team M A B μ)
variable [NeZero D]

lemma low_earned (h : 1 < r'+t') (hμ : 0 ≤ μ)
    (he : ((Fintype.card I:ℝ)+1)*μ ≤ ε) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-ε)*(if t ≤ L.glow D x ∨ t' ≤ 𝔼 j, Pecan.gate (B j) ((M j).glow D x)
    then (1:ℝ) else 0) ≤
    2*(layout P₁ U h).layer D N i x - ((layout P₁ U h).layer D N i x)^2 := by
  let H := P₁.low
  let K := cut U.down (quorum I t')
  let E := H+(1-H)*K
  change _ ≤ 2*E D N i x - (E D N i x)^2
  have hh := P₁.smooth.unit D N i x
  have hk := (cut_soft U.weak (quorum I t')).unit D N i x
  apply back_gate ((union_soft P₁.smooth (cut_soft U.weak (quorum I t'))).unit D N i x)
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

lemma paid (h : 1 < r'+t') (hμ : 0 ≤ μ)
    (he : ((Fintype.card I:ℝ)+1)*μ ≤ ε) (hi : lowFee i ≤ μ/2) (x : ZMod N) :
    (1-ε) * award ρ L M A B r t r' t' D x ≤ lJoint ρ D
      ((layout P₁ U h).top D N i) ((layout P₁ U h).layer D N i) x := by
  have hw : wave ρ D N x ∈ Set.Icc (0:ℝ) 1 := wave_unit ρ x
  unfold award lJoint
  rw [mul_add,mul_left_comm (1-ε),mul_left_comm (1-ε)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (top_earned P₁ U h hμ he hi x) (sub_nonneg.mpr hw.2))
    (mul_le_mul_of_nonneg_left (low_earned P₁ U h hμ he hi x) hw.1)

end
end Linnik2.Finch.Gannet

end

/- GannetDelivery -/
section
namespace Linnik2.Finch.Gannet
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

variable {M : I → Lane} {A B : I → ℝ} {r' t' : ℝ} [Nonempty I]

theorem deliver [NeBot ℱ] (h : ModelsPart 𝒱 ℱ (k+1) entire totalDensity A₁)
    (hv : (𝒱 : Filter Sample) ≤ o₀.models) (hk : Depth k)
    (hL : Fits L r t) (hK : ∀ j, Fits (M j) (max (A j) (B j)) (min (A j) (B j)))
    (hc : 1 < r'+t') (he : 0 < ν) :
    ∀ᶠ j in ℱ, ∀ᶠ q : ℕ in atTop, ∀ w₀ [NeZero w₀], w₀ ∣ wheel q.factorial →
      ∀ᶠ x in 𝒱, Enough w₀ (fixedWeight q x) (A₁ j x)
        (award ρ L M A B r t r' t' q.factorial) 2.2043 ν := by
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
end Linnik2.Finch.Gannet

end

/- GannetProgram -/
section
namespace Linnik2.Finch.Gannet
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac
open Pecan (gate)
variable (ρ : Law)

variable {A B : I → ℝ} {P : Program} {Q : I → Program}

def program (P : Program) (Q : I → Program) (A B : I → ℝ) (r t r' t' : ℝ) :
    Program := fun d v =>
  (1-selected ρ d v)*(if r ≤ P d v ∧ r' ≤ 𝔼 j, gate (A j) (Q j d v)
    then (1:ℝ) else 0) +
  selected ρ d v*(if t ≤ P d v ∨ t' ≤ 𝔼 j, gate (B j) (Q j d v)
    then (1:ℝ) else 0)

theorem program_paid (hP : SlotTest P r t)
    (hQ : ∀ i, SlotTest (Q i) (max (A i) (B i)) (min (A i) (B i))) (h' : 1 < r'+t') :
    Pays (program ρ P Q A B r t r' t') 2.2043 := by
  obtain ⟨L,hL,eL⟩ := hP.pass
  choose M hM eM using fun i => (hQ i).pass
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  have eq (q X : ℕ) [NeZero X] :
      weightAt (program ρ P Q A B r t r' t') q.factorial X =
        award ρ L M A B r t r' t' q.factorial := by
    funext y
    simp_rw [weightAt,program,selected_wave,eL,eM,award]
  simp_rw [eq]
  exact deliver ρ h hv hk hL hM h' hν

lemma choice (i : Fin n) (σ : Law) :
    SlotTest (shaped σ) (max (first i) (second i)) (min (first i) (second i)) := by
  obtain ⟨hu,hv,hc⟩ := scores i
  let b := (1.5+first i+second i)/2
  have hb : 1.5 < b := by unfold b; linarith
  refine (shaped_qualified σ hb).slotTest (lt_min ?_ ?_) (min_le_max ..)
    (max_le hu.2 hv.2) ?_
  · linarith only [hu.1]
  · linarith only [hv.1]
  rw [max_add_min]
  unfold b
  linarith only [hc]

end
end Linnik2.Finch.Gannet

end

/- GannetBoard -/
section
namespace Linnik2.Finch.Gannet
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac
open Pecan (gate)
variable (ρ : Law)

def table (P : Program) (r t r' t' : ℝ) (z : Fin m → Law × Fin n) :=
  program ρ P (fun i => shaped (z i).1) (fun i => first (z i).2)
    (fun i => second (z i).2) r t r' t'

variable {P : Program}

def factor (p x y z : ℝ) (r t r' t' : ℝ) :=
  (1-p)*(if r ≤ x ∧ r' ≤ y then (1:ℝ) else 0) +
      p*(if t ≤ x ∨ t' ≤ z then (1:ℝ) else 0)

lemma table_at (z : Fin m → Law × Fin n) (v : Fin d → ℝ) :
    table ρ P r t r' t' z d v = factor (selected ρ d v) (P d v)
      (𝔼 j, gate (first (z j).2) ((1+selected (z j).1 d v)/2))
      (𝔼 j, gate (second (z j).2) ((1+selected (z j).1 d v)/2)) r t r' t' := rfl

lemma table_chain (a : ℕ → Fin m → Law × Fin n) (d : ℕ) :
    table ρ P r t r' t' (a d) d =
      table ρ P r t r' t' (fun j => (chain fun n => (a n j).1,(a d j).2)) d := by
  funext v
  rw [table_at,table_at]
  simp only [selected,chain]

theorem adaptive (m n : ℕ) [NeZero m] (hP : SlotTest P r t)
    (hc : 1 < r'+t') : Flexible (table (m:=m) (n:=n) ρ P r t r' t') 2.2043 := by
  intro a ι ℱ _ L₁ 𝒱 k o h hv hk hk' ε he
  let b (d : ℕ) : Fin m → Fin n := fun i => (a d i).2
  let σ (i : Fin m) := chain (fun d => (a d i).1)
  let test (z : Fin m → Fin n) := table ρ P r t r' t' (fun i => (σ i,z i))
  have ht (z : Fin m → Fin n) : Pays (test z) 2.2043 :=
    program_paid ρ hP (fun i => choice (z i) (σ i)) hc
  filter_upwards [eventually_all.mpr (fun z => ht z h hv hk hk' ε he)] with j hj
  filter_upwards [eventually_all.mpr hj] with q hq
  intro w _ hw
  have gh : weightAt (fun d => table ρ P r t r' t' (a d) d) q.factorial =
      weightAt (test (b q.factorial)) q.factorial := by
    funext X _ y
    rw [weightAt,table_chain]
    rfl
  simp_rw [gh]
  exact hq (b q.factorial) w hw

def sampled (m n : ℕ) (P : Program) (r t r' t' : ℝ) : Program := fun d v =>
  𝔼 z : Fin m → Fin d × Fin n, factor (selected ρ d v) (P d v)
    (𝔼 j, heads v (z j)) (𝔼 j, tails v (z j)) r t r' t'

theorem board_sample (m n : ℕ) [NeZero n] (P : Program) (r t r' t' : ℝ) :
    Sampled (table (m:=m) (n:=n) ρ P r t r' t') (sampled ρ m n P r t r' t') := by
  intro d _
  let Z := Fin m → Fin d × Fin n
  have ht : 0 < (Fintype.card Z:ℝ) := by positivity
  refine ⟨Z,inferInstance,fun _ => (Fintype.card Z:ℝ)⁻¹,
    fun z j => (atNat (z j).1.val,(z j).2),fun _ => by positivity,?_,?_⟩
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ ht.ne']
  intro v
  rw [sampled,expect_eq_sum_div_card,card_univ,←mul_sum,div_eq_inv_mul]
  simp only [Z,heads,tails,table_at,atNat_select]

end
end Linnik2.Finch.Gannet

end

/- GannetQuota -/
section
namespace Linnik2.Finch.Gannet
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac
open Pecan (gate)
variable (ρ : Law)

def opens (v : I → ℝ) (s : ℝ) :=
  s ≤ (𝔼 i, v i) ∧ 2*(𝔼 i, v i)^2*s ≤ (𝔼 i, v i^2)*((𝔼 i, v i)^2+s^2)

def quota (r s t : ℝ) : Program := fun d v =>
  (1-selected ρ d v) * gate r (plain d v) +
    selected ρ d v * (if t ≤ plain d v ∨ opens v s then (1:ℝ) else 0)

lemma high_rate {x : ℝ} {w : I → ℝ}
    (h : r ≤ x → 1-ε ≤ 𝔼 z, gate r' (w z)) :
    (1-ε)*gate r x ≤ 𝔼 z, (if r ≤ x ∧ r' ≤ w z then (1:ℝ) else 0) := by
  by_cases a : r ≤ x
  · simpa only [gate,a,true_and,ite_true,mul_one] using h a
  simp [gate,a,expect_const univ_nonempty]

lemma low_rate {x : ℝ} {w : I → ℝ} {R : Prop} [Decidable R]
    (he : 0 ≤ ε) (h : R → 1-ε ≤ 𝔼 z, gate t' (w z)) :
    (1-ε)*(if t ≤ x ∨ R then (1:ℝ) else 0) ≤
      𝔼 z, (if t ≤ x ∨ t' ≤ w z then (1:ℝ) else 0) := by
  by_cases a : t ≤ x
  · simp only [a,true_or,ite_true,mul_one,expect_const univ_nonempty]
    exact sub_le_self _ he
  simp only [a,false_or]
  split
  · rename_i hh
    rw [mul_one]
    exact h hh
  rw [mul_zero]
  exact expect_nonneg fun _ _ => (gate_mem _ _).1
end
end Linnik2.Finch.Gannet

end

/- GannetCompass -/
section
namespace Linnik2.Finch.Gannet
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac
open Pecan (gate)
variable (ρ : Law)

variable [NeZero d] [NeZero n] [NeZero m]

lemma sampled_le {v : Fin d → ℝ} (hv : ∀ i, v i ∈ Set.Icc (0:ℝ) 1)
    (hp : selected ρ d v ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (he : 0 ≤ ε) (hn : 1/(n:ℝ) ≤ δ) (hm : 1/(m:ℝ) ≤ ε*δ^2) :
    (1-ε)*quota ρ r s t d v ≤ sampled ρ m n plain r t (r-2*δ) (s-2*δ) d v := by
  have hh : r ≤ plain d v → 1-ε ≤
      𝔼 z : Fin m → Fin d × Fin n, gate (r-2*δ) (𝔼 j, heads v (z j)) := by
    intro hr
    exact head_gate v hv hδ (by rw [sub_add_cancel];exact hr) hn hm
  have hg : opens v s → 1-ε ≤
      𝔼 z : Fin m → Fin d × Fin n, gate (s-2*δ) (𝔼 j, tails v (z j)) := by
    rintro ⟨hs,hv'⟩
    exact tail_gate v hv hδ (by rw [sub_add_cancel];exact enough hv hs hv') hn hm
  unfold quota sampled factor
  rw [mul_add,mul_left_comm (1-ε),mul_left_comm (1-ε),
    expect_add_distrib,←mul_expect,←mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left (high_rate hh) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (low_rate he hg) hp.1)

end
end Linnik2.Finch.Gannet

end

/- GannetCost -/
section
namespace Linnik2.Finch.Gannet
open Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open Cubes.Full.Half Landing
open Pine (Law)
open Linnik2.Blue Linnik2.Aloe
open scoped BigOperators Topology Classical
noncomputable section
variable {k n q d w X m : ℕ} {ε r s t r' t' c δ : ℝ}
variable {ι : Type} {ℱ : Filter ι} {L₁ : ι → FieldAt} {𝒱 : Ultrafilter Sample}
variable {I : Type} [Fintype I] [Nonempty I]
open Lilac
open Pecan (gate)
variable (ρ : Law)

lemma size_choice (hδ : 0 < δ) : ∃ n : ℕ, NeZero n ∧ 1/(n:ℝ) ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  exact ⟨n,⟨(show 0 < n by exact_mod_cast hp).ne'⟩,
    (div_le_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn |>.le)⟩

theorem quota_cost (hP : SlotTest plain r t) (hc : 1 < r+s) :
    Pays (quota ρ r s t) 2.2043 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk hk' ν hν
  let η := min (ν/47) (1/4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη' : η ≤ 1/4 := min_le_right _ _
  have hη'' : 47*η ≤ ν := by linarith only [show η ≤ ν/47 from min_le_left _ _]
  let δ := (r+s-1)/8
  have hδ : 0 < δ := by unfold δ; linarith only [hc]
  obtain ⟨n,hn₀,hn⟩ := size_choice hδ
  obtain ⟨m,hm₀,hm⟩ := size_choice (show 0 < η*δ^2 by positivity)
  have hPay : Pays (sampled ρ m n plain r t (r-2*δ) (s-2*δ)) 2.2043 := (adaptive ρ m n hP
    (show 1 < r-2*δ+(s-2*δ) by unfold δ; linarith only [hc])).sample
      (board_sample ρ m n plain r t (r-2*δ) (s-2*δ))
  filter_upwards [hPay h hv hk hk' (21*η) (by positivity)] with j hj
  filter_upwards [hj] with q hq
  intro M _ hw
  filter_upwards [hq M hw] with x hx
  exact hx.floor hη (hη'.trans (by norm_num)) hη''
    (fun y => sampled_le ρ (envelope_mem _ y) (selected_mem ρ y) hδ hη.le hn hm)

end
end Linnik2.Finch.Gannet

end

/- TansyCell -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}

abbrev UnitI := Set.Icc (0:ℝ) 1
abbrev Cell := UnitI × UnitI

def tile [NeZero X] (i : Fin d) (y : ZMod X) : Cell :=
  (⟨envelope d y i,envelope_mem d y i⟩,⟨envelope d y (finRotate d i),envelope_mem d y _⟩)

def admits (g : Cell → ℝ) :=
  ∃ B : ℝ, ∀ d X [NeZero X] [NeZero d] [NeZero (span d X)] (i : Fin d),
    Fare (fun y : ZMod X => g (tile i y)) B

lemma admits_const (c : ℝ) : admits (fun _ => c) :=
  ⟨|c|,fun _ X _ _ _ _ => (Fare.rule X).const c⟩

lemma power_meets [NeZero X] [NeZero d] [NeZero (span d X)] (i : Fin d) :
    Fare (fun y : ZMod X => (envelope d y i)^2) 1 := by
  have h := Orbit.Binary.Price.symbol (ray X d (1*2^i.val))
  simpa only [Fare,envelope,←Complex.normSq_eq_norm_sq,←Complex.mul_conj,one_mul] using
    h.mul h.conjugate

def algebra : Subalgebra ℝ C(Cell,ℝ) := by
  refine {carrier := {g | admits g}, add_mem' := ?_, mul_mem' := ?_, algebraMap_mem' := fun c => admits_const c, one_mem' := admits_const 1, zero_mem' := admits_const 0}
  · rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun d X _ _ _ i => (Fare.rule X).mul (ha d X i) (hb d X i)⟩
  rintro f g ⟨a,ha⟩ ⟨b,hb⟩
  exact ⟨a+b,fun d X _ _ _ i => (Fare.rule X).add (ha d X i) (hb d X i)⟩

end
end Linnik2.Tansy

end

/- TansyAlgebra -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}

def first : C(Cell,ℝ) := ⟨fun x => (x.1:ℝ)^2,by fun_prop⟩
def second : C(Cell,ℝ) := ⟨fun x => (x.2:ℝ)^2,by fun_prop⟩

lemma first_mem : first ∈ algebra :=
  ⟨1,fun _ _ _ _ _ i => power_meets i⟩
lemma second_mem : second ∈ algebra :=
  ⟨1,fun d _ _ _ _ i => power_meets (finRotate d i)⟩

lemma separates : algebra.SeparatesPoints := by
  intro x y h
  by_cases he : x.1 = y.1
  · refine ⟨_, ⟨second,second_mem,rfl⟩,?_⟩
    intro heq
    exact h (Prod.ext he (Subtype.ext ((sq_eq_sq₀ x.2.property.1 y.2.property.1).mp heq)))
  refine ⟨_,⟨first,first_mem,rfl⟩,?_⟩
  intro heq
  exact he (Subtype.ext ((sq_eq_sq₀ x.1.property.1 y.1.property.1).mp heq))

theorem approximate {g : Cell → ℝ} (h : Continuous g) (he : 0 < ε) :
    ∃ k : Cell → ℝ, admits k ∧ ∀ x, |k x - g x| ≤ ε := by
  obtain ⟨k,hk⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    algebra separates g h ε he
  exact ⟨k,k.property,fun x => by simpa only [Real.norm_eq_abs] using (hk x).le⟩

end
end Linnik2.Tansy

end

/- TansyAverage -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}
variable {g f : Cell → ℝ}

def stack (g : Cell → ℝ) : Chart := fun d _ [_] y => 𝔼 i : Fin d, g (tile i y)

lemma stack_level [NeZero X] : Level d (stack g d X) := by
  have h : ∀ y : ZMod X, ∀ i : Fin d, tile i (-y) = tile i y := by
    intro y i
    have hp (z : ZMod X) (i : Fin d) : envelope d z i = ‖Finch.Lilt.pulse X d z i‖ := by
      simp only [envelope,Finch.Lilt.pulse,Complex.norm_conj]
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [tile,hp,Finch.Holly.pulse_neg,Complex.norm_conj]
  refine ⟨fun x => by simp only [stack,h],fun hv y => ?_⟩
  unfold stack
  refine expect_congr rfl (fun i _ => congrArg g ?_)
  apply Prod.ext <;> apply Subtype.ext <;>
    simp only [tile,envelope,Orbit.symb_twist (dvd_refl (wheel d)) hv]

lemma stack_value [NeZero X] [NeZero d] (h : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (y : ZMod X) :
    stack g d X y ∈ Set.Icc (0:ℝ) 1 :=
  ⟨expect_nonneg (fun _ _ => (h _).1),expect_le univ_nonempty (fun _ _ => (h _).2)⟩

lemma stack_fare (h : admits g) :
    ∃ B : ℝ, ∀ d X [NeZero X] [NeZero d] [NeZero (span d X)], Fare (stack g d X) B := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun d X _ _ _ => (Fare.rule X).avg (f:=fun i : Fin d => fun y => g (tile i y)) (hb d X)⟩

lemma stack_close [NeZero X] [NeZero d] (h : ∀ x, |f x-g x| ≤ ε) (y : ZMod X) :
    |stack f d X y-stack g d X y| ≤ ε := by
  rw [stack,stack,←expect_sub_distrib,←Real.norm_eq_abs]
  exact (RCLike.norm_expect_le (K:=ℝ)).trans
    (expect_le univ_nonempty (fun _ _ => by rw [Real.norm_eq_abs]; exact h _))

end
end Linnik2.Tansy

end

/- TansyLift -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}
variable {g f : Cell → ℝ}
structure Rule (g : Cell → ℝ) (A C : ℝ) : Prop where
  cont : Continuous g
  bounded : ∀ x, g x ∈ Set.Icc (0:ℝ) 1
  nn : 0 ≤ A
  top : C ≤ 1
  gap : A < C
  rare : Reserve (stack g) A
  high : ∀ {d X} [NeZero X] [NeZero d] (y : ZMod X), C ≤ stack g d X y → 0.2 ≤ variance d X y

lemma Rule.witness (h : Rule g A C) :
    ∃ f : Cell → ℝ, admits f ∧ (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ d X [NeZero X] [NeZero d] (y : ZMod X),
        |(2+stack g d X y)/4-stack f d X y| ≤ (C-A)/16 := by
  let g₁ := fun x => (2+g x)/4
  have hc := h.cont
  obtain ⟨f,hf,hw⟩ := approximate (g:=g₁) (by unfold g₁;fun_prop)
    (show 0 < (C-A)/16 by linarith only [h.gap])
  refine ⟨f,hf,fun x => ?_,?_⟩
  · have hv := abs_le.mp (hw x)
    dsimp [g₁] at hv
    constructor <;> linarith only [hv.1,hv.2,h.nn,h.top,(h.bounded x).1,(h.bounded x).2]
  intro d X _ _ y
  have he : stack g₁ d X y = (2+stack g d X y)/4 := by
    simp only [stack,g₁,div_eq_mul_inv,expect_add_distrib,←expect_mul,expect_const univ_nonempty]
  rw [←he,abs_sub_comm]
  exact stack_close hw y

end
end Linnik2.Tansy

end

/- TansyShield -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}
variable {g f : Cell → ℝ}
lemma Rule.shield (h : Rule g A C) :
    Nonempty (Shield (stack g) A C) := by
  obtain ⟨p⟩ := lens_exists (r:=(2+A)/4+(C-A)/16) (s:=(2+C)/4) (ε:=0.5)
    (by linarith only [h.nn,h.gap]) (by linarith only [h.gap])
    (by linarith only [h.top]) (by norm_num)
  obtain ⟨f,hf₀,hsafe,hclose⟩ := h.witness
  obtain ⟨b,hb⟩ := stack_fare hf₀
  let B := max 1 (p.op.expense b)
  have hB : 1 ≤ B := le_max_left ..
  let F : Chart := fun d X [_] => Finch.Laurel.applyPoly p.op (stack f d X)
  have ha (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      stack f d X y ∈ Set.Icc (0:ℝ) 1 := stack_value hsafe y
  have hf (d X : ℕ) [NeZero X] [NeZero d] (y : ZMod X) :
      F d X y ∈ Set.Icc (0:ℝ) 1 := p.safe _ (ha d X y)
  have hl (d X : ℕ) [NeZero X] (i : ℕ) : Level d (coat i (F d X)) := by
    have hh := stack_level (X:=X) (d:=d) (g:=f)
    exact ⟨fun x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.even x],
      fun hv x => by simp only [F,coat,Finch.Laurel.applyPoly,hh.fixed hv]⟩
  refine ⟨fun d X [_] i => variance d X * coat i (F d X),h.rare,?_,?_,?_,?_,?_⟩
  · obtain ⟨m,hm⟩ := eventually_atTop.mp (charge_late hB)
    filter_upwards [eventually_ge_atTop m] with i hi
    intro d X _ _ _
    have hw : Fare (F d X) B := (Fare.rule X).mono
      (Finch.Laurel.run (Fare.rule X) (hb d X) p.op) (le_max_right ..)
    refine Finch.Pecan.var_path (p:=fun j => coat j (F d X))
      ⟨fun j hj => ⟨(hl d X j).even,hm _ (hi.trans hj) _ _ hw,?_,?_⟩,
        fun j _ y => tint_step (hf _ _ y) j⟩
    · intro y
      have h := tint_safe (hf d X y) j
      exact (abs_of_nonneg h.1).le.trans h.2
    intro y hy
    have hy' : 0 ≤ mean d y := expect_nonneg fun _ _ => norm_nonneg _
    linarith only [hy,hy']
  · intro d X _ _ i
    exact (Level.var d X).times (hl _ _ _)
  · intro d X _ _ i y
    exact mul_nonneg (Orbit.intensity_unit 1 y).1 (tint_safe (hf d X y) i).1
  · intro d X _ _ i y hy
    exact var_upper (tint_safe (hf d X y) i).1
      (tint_low (hf d X y) (p.low _ (ha d X y)
        (by linarith only [(abs_le.mp (hclose d X y)).1,hy])) i)
  filter_upwards [lowFee_tends.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<0.5/2))]
    with i hi
  intro d X _ _ y hy
  have hg := p.high _ (ha d X y) ((2+stack g d X y)/4) (by linarith only [hy])
    (by linarith only [(abs_le.mp (hclose d X y)).2,h.gap])
  exact bar_lower (h.high y hy)
    ((tint_high (hf d X y) hg.1 i).trans ((add_le_add hg.2 hi).trans_eq (add_halves _)))

end
end Linnik2.Tansy

end

/- TansyPaid -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}
variable {g f : Cell → ℝ}
def localSum (F : ℝ → ℝ → ℝ) : Program :=
  fun d v => 𝔼 i : Fin d, F (v i) (v (finRotate d i))
def decode (F : ℝ → ℝ → ℝ) (x : Cell) := F x.1 x.2

variable {F : ℝ → ℝ → ℝ}

theorem Rule.paid (hc : Rule (decode F) A C) :
    Pays (highGate (localSum F) C) 0 := by
  intro ι ℱ _ L₁ 𝒱 k o h hv hk _ ν hν
  obtain ⟨H⟩ := hc.shield
  have hu (d X : ℕ) [NeZero X] :
      weightAt (highGate (localSum F) C) d X = excess C (stack (decode F)) d X := by
    funext y
    rfl
  simp only [hu]
  exact H.exact h hv (Nat.lt_succ_of_lt hk.2.1) hν

end
end Linnik2.Tansy

end

/- TansyPolynomial -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}

open Cord

variable {a b : ℝ}

lemma increasing (n : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    poly n a ≤ poly n b := by
  induction n with
  | zero => simp only [poly,le_refl]
  | succ n ih =>
    unfold poly
    exact add_le_add ih (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ha hab _) (by positivity))

lemma ceiling (n : ℕ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    poly n a ≤ (3/4 - 1/(4*(n:ℝ)))*a := by
  cases n with
  | zero => simp only [poly,Nat.cast_zero,mul_zero,div_zero,sub_zero]; exact mul_nonneg (by norm_num) ha.1
  | succ n =>
    induction n with
    | zero => norm_num [poly]; linarith
    | succ n ih =>
      rw [poly]
      let k : ℝ := ↑(n+1)
      have hk : 0 < k := by unfold k;positivity
      have hv : a^(n+1+1) ≤ a := pow_le_of_le_one ha.1 ha.2 (by omega)
      have hs : 4*k*(k+1) ≤ (2*k+1)*(2*k+2) := by nlinarith only [hk]
      refine (add_le_add ih (div_le_div₀ ha.1 hv (by positivity) hs)).trans_eq ?_
      change (3/4-1/(4*k))*a + a/(4*k*(k+1)) = _
      rw [Nat.cast_succ (n+1)]
      change _ = (3/4 - 1/(4*(k+1)))*a
      field_simp
      ring

end
end Linnik2.Tansy

end

/- TansyEntry -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}

open Cord
variable {a b : ℝ}

def trunc (a b : ℝ) := min 1 (ratio a b*a)
def penalty (n : ℕ) (a b : ℝ) := poly n (trunc a b)

lemma trunc_range (ha : 0 ≤ a) (hb : 0 ≤ b) :
    trunc a b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (mul_nonneg (ratio_nn ha hb) ha),min_le_left _ _⟩

lemma penalty_bound (ha : 0 ≤ a) (hb : 0 ≤ b) :
    penalty n a b ≤ earn n a b :=
  increasing _ (trunc_range ha hb).1 (min_le_right ..)

lemma penalty_limit (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 ≤ b) :
    penalty n a b ∈ Set.Icc (0:ℝ) 1 ∧ penalty n a b ≤ (3/2)*a^2 := by
  have hr := trunc_range ha.1 hb
  have h₀ := increasing n (le_refl 0) hr.1
  rw [poly_zero] at h₀
  have h := (ceiling n hr).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hr.1)
  have hv : ratio a b*a ≤ 2*a^2 := by
    have hd : 0 < 1+b := by positivity
    rw [Cord.ratio,div_mul_eq_mul_div,div_le_iff₀ hd]
    nlinarith only [mul_nonneg (sq_nonneg a) hb]
  exact ⟨⟨h₀,h.trans (by linarith only [hr.2])⟩, h.trans
    (by linarith only [show trunc a b ≤ 2*a^2 from (min_le_right _ _).trans hv])⟩

lemma penalty_cont (n : ℕ) : Continuous (decode (penalty n)) := by
  have h : Continuous (poly n) := continuous_iff_continuousAt.mpr fun x => (poly_deriv n x).continuousAt
  unfold decode penalty
  apply h.comp
  unfold trunc Cord.ratio
  have hz : ∀ x : Cell, 1+(x.2:ℝ) ≠ 0 := fun x => ne_of_gt (by linarith only [x.2.property.1])
  fun_prop (disch := exact hz _)

end
end Linnik2.Tansy

end

/- TansyPenalty -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}

lemma reserved (k : ℕ) :
    Reserve (stack (decode (penalty k))) 0.346701 := by
  intro d hd ε he
  let : NeZero d := ⟨hd.ne'⟩
  filter_upwards [Chime.energy_bound hd k he] with n hn
  filter_upwards [hn] with X hX
  intro _ hw
  refine le_trans ?_ (hX hw)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro y hy
  obtain ⟨hy',hv⟩ := mem_filter.mp hy
  have heq : (fun i => ‖Chime.pulse d y i‖) = envelope d y := by
    ext i
    rw [Chime.pulse,Complex.norm_conj]
    rfl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hv⟩
  rw [heq]
  refine (mem_filter.mp hy').2.le.trans ?_
  unfold stack Cord.pressure
  exact expect_le_expect fun i _ =>
    penalty_bound (envelope_mem d y i).1 (envelope_mem d y (finRotate d i)).1

lemma penalty_rule (k : ℕ) (hC : 0.346701 < C) (hC' : C ≤ 1) :
    Rule (decode (penalty k)) 0.346701 C := by
  refine ⟨penalty_cont k,fun x => (penalty_limit x.1.property x.2.property.1).1,
    by norm_num,hC',hC,reserved k,?_⟩
  intro d X _ _ y hy
  have h₁ : stack (decode (penalty k)) d X y ≤ (3/2)*squared d (envelope d y) := by
    unfold stack squared
    rw [mul_expect]
    refine expect_le_expect fun i _ => ?_
    exact (penalty_limit (envelope_mem d y i) (envelope_mem d y (finRotate d i)).1).2
  change 0.2 ≤ squared d (envelope d y)
  linarith only [hC,hy,h₁]

theorem entropy_free (k : ℕ) (hC : 0.346701 < C) (hC' : C ≤ 1) :
    Pays (highGate (localSum (penalty k)) C) 0 :=
  (penalty_rule k hC hC').paid

end
end Linnik2.Tansy

end

/- TansyLast -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}

open Cord

lemma transition (k : ℕ) {z : Fin (n+1) → ℝ} (hp : PathRule z)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) (i : Fin (n+1)) :
    earn k (z i) (z (finRotate (n+1) i)) ≤
      penalty k (z i) (z (finRotate (n+1) i)) +
        if i = Fin.last n then poly k 2 else 0 := by
  let a := z i
  let b := z (finRotate (n+1) i)
  have ha : a ∈ Set.Icc (0:ℝ) 1 := hz i
  have hb : 0 ≤ b := (hz _).1
  have hd : 0 < 1+b := by positivity
  change earn k a b ≤ penalty k a b + _
  split_ifs with h
  · refine (increasing k (mul_nonneg (ratio_nn ha.1 hb) ha.1) ?_).trans
      (le_add_of_nonneg_left (penalty_limit ha hb).1.1)
    rw [Cord.ratio,div_mul_eq_mul_div,div_le_iff₀ hd]
    nlinarith only [mul_self_le_mul_self ha.1 ha.2,hb]
  have ht : 2*a^2-1 ≤ b := by
    apply hp i
    have h₁ : i.val < n := by
      by_contra! hh
      apply h
      exact Fin.ext (show i.val = n from by omega)
    obtain ⟨x,hx⟩ := i
    rw [finRotate_of_lt (show x < n from h₁)]
  have he : Cord.ratio a b*a ≤ 1 := by
    rw [Cord.ratio,div_mul_eq_mul_div,div_le_iff₀ hd]
    nlinarith only [ht]
  simp only [penalty,trunc,min_eq_right he,add_zero,earn,le_refl]

theorem neighbor (k : ℕ) {z : Fin d → ℝ} (hp : PathRule z)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 1) :
    pressure k z ≤ localSum (penalty k) d z + poly k 2/d := by
  cases d with
  | zero => simp [pressure,localSum,expect_eq_sum_div_card]
  | succ n =>
    have hh := expect_le_expect (s:=univ) fun i _ => transition k hp hz i
    have hs : (𝔼 i : Fin (n+1), if i = Fin.last n then poly k 2 else 0) =
        poly k 2/↑(n+1:ℕ) := by
      rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
      simp
    rw [expect_add_distrib,hs] at hh
    exact hh

end
end Linnik2.Tansy

end

/- TansyPressure -/
section
namespace Linnik2.Tansy
open Blue Finset Real Filter GridCS Cubes Cubes.AP Cubes.Full Wheel Wheel.Mixed Sieve Model
open scoped BigOperators Topology Classical
noncomputable section
open Skew.Band.Mean
open Cubes.Full.Half Landing Orbit.Binary
open Finch.Pecan (variance drum Family Level)
open Finch.Holly (Fare mean)
open Finch.Elm (coat tint tint_safe tint_high tint_step tint_low charge_late)
open Finch.Elm (Lens lens_exists lowFee_tends)
open Mesa.ScreenOp (lowFee)
variable {d n X i : ℕ} {ε A B C : ℝ}

open Cord
open Finch.Pecan (gate spec_nn)

def pressureAt (n : ℕ) : Program := fun _ v => pressure n v

lemma eventual (k : ℕ) (hc : A < C) :
    ∀ᶠ q : ℕ in atTop, ∀ X [NeZero X] (y : ZMod X),
      weightAt (highGate (pressureAt k) C) q.factorial X y ≤
      weightAt (highGate (localSum (penalty k)) A) q.factorial X y := by
  have ha : 0 < C-A := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (poly k 2/(C-A))
  filter_upwards [eventually_ge_atTop n] with q hq
  intro X _ y
  have he : (n:ℝ) ≤ q.factorial := by exact_mod_cast hq.trans (Nat.self_le_factorial _)
  have hi := (div_lt_iff₀ ha).mp (hn.trans_le he)
  have hv : poly k 2/(q.factorial:ℝ) ≤ C-A :=
    (div_le_iff₀ (by positivity : (0:ℝ) < q.factorial)).mpr (by rw [mul_comm]; exact hi.le)
  have hr := neighbor k (envelope_path y q.factorial) (envelope_mem _ y)
  unfold weightAt highGate gate pressureAt
  split_ifs <;> first | norm_num1; done | linarith

theorem pressure_free (k : ℕ) (hc : 0.346701 < C) :
    Pays (highGate (pressureAt k) C) 0 := by
  let a := min C 1
  have ha : 0.346701 < a := lt_min hc (by norm_num)
  obtain ⟨b,hb,hb'⟩ := exists_between ha
  intro ι ℱ _ L₁ 𝒱 j o h hv hj hj' ν hν
  filter_upwards [entropy_free k hb (hb'.le.trans (min_le_right _ _)) h hv hj hj' ν hν] with s hs
  filter_upwards [hs,eventual k (hb'.trans_le (min_le_left _ _))] with q hq hu
  intro w _ hw
  filter_upwards [hq w hw] with x hx
  obtain ⟨e,he,hh⟩ := hx
  refine ⟨e,he,fun l => le_trans ?_ (hh l)⟩
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hu _ y) (spec_nn _ _ _)

end
end Linnik2.Tansy

end

/- HazelTail -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

def massAt (q : ℕ) : ℝ := if Odd q ∧ Squarefree q then tailMoment q 1 else 0

lemma converges : Summable massAt := by
  refine summable_of_sum_le (c:=1.27915) ?_ ?_
  · intro q
    change 0 ≤ massAt q
    unfold massAt
    split_ifs
    · exact tailMoment_nonneg _ _
    exact le_rfl
  intro U
  unfold massAt
  rw [← sum_filter]
  exact k11 _ fun _ h => (mem_filter.mp h).2

def smallTail (U : Finset ℕ) (ε : ℝ) : Prop :=
  ∀ T : Finset ℕ, (∀ q ∈ T, Odd q ∧ Squarefree q) → Disjoint T U →
    ∀ d : ℕ, 0 < d → (∑ q ∈ T, tailMoment q d) ≤ ε

theorem finite (h : 0 < ε) : ∃ U : Finset ℕ, smallTail U ε := by
  obtain ⟨U,hU⟩ := summable_iff_vanishing_norm.mp converges ε h
  refine ⟨U,fun T hT hd d hp => ?_⟩
  refine (sum_le_sum (s:=T) (g:=massAt) (fun q hq => ?_)).trans
    ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hU T hd).le))
  rw [massAt,ite_eq_left (hT q hq)]
  exact tailMoment_mono q hp

end
end Linnik2.Hazel

end

/- HazelWalk -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable [NeZero n] {a : ZMod Q}
variable {B I : Type} [Fintype B] [Fintype I] {L : B → I → ZMod Q}

theorem first (w : Wide Q n) (ha : a+a+a=0) (hj : 0 < j+k) :
    (𝔼 x, (drift n j k (tint a (baseWeight Q)) x)^2) ≤ 5.1166 := by
  have hu := omitted w ha (empty_subset Q.divisors) j k
  have hp := w.total (sdiff_subset (s:=Q.divisors) (t:=∅)) hj
  have hh : ∀ t, tint a (band Q j k ∅) t = 0 := by
    intro t
    simp [tint,Briar.band,compose,synth]
  simp only [hh,sub_zero] at hu
  exact hu.trans (by linarith only [hp])

theorem walk (w : Wide Q n) (ha : a+a+a=0)
    (h : Density L (drift n j k (tint a (baseWeight Q))))
    (hj : 0 < j+k) (hd : 0 < d+e) (hε : 0 < ε)
    (ht : smallTail T (ε^2/21)) (hS : S ⊆ Q.divisors)
    (hi : Disjoint (Q.divisors \ S) T) :
    (𝔼 b, 𝔼 i, |output a n d e (L b i)-tint (-a) (band Q d e S) (L b i)|) ≤ ε := by
  let r := fun x => output a n d e x - tint (-a) (band Q d e S) x
  let g := drift n j k (tint a (baseWeight Q))
  have hn : -a + -a + -a = 0 := by rw [←neg_add,←neg_add,ha,neg_zero]
  have hr : (𝔼 x, |r x|^2) ≤ 4*(ε^2/21) := by
    simp only [sq_abs,r,output]
    exact (omitted w hn hS d e).trans
      (mul_le_mul_of_nonneg_left (ht _ (w.prime_to_two sdiff_subset) hi _ hd) (by norm_num))
  refine (h (fun x => |r x|)).le.trans ?_
  apply le_of_sq_le_sq _ hε.le
  exact (expect_mul_sq_le_sq_mul_sq univ g (fun x => |r x|)).trans
    ((mul_le_mul (first w ha hj) hr (expect_nonneg (fun _ _ => sq_nonneg _))
       (by norm_num)).trans (by linarith only [sq_nonneg ε]))

end
end Linnik2.Hazel

end

/- HazelKey -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable {p F : ℕ} [NeZero p] [NeZero F]

def digit (i : Fin F) := i.val+1
instance (i : Fin F) : NeZero (digit i) := ⟨Nat.succ_ne_zero _⟩
abbrev Key (F : ℕ) := Σ i : Fin F, ZMod (digit i) × ZMod (digit i)

def Covers (F : ℕ) (T : Finset ℕ) : Prop := ∀ r ∈ T, 0 < r → r ∣ F

theorem cover (T : Finset ℕ) : ∃ F : ℕ, 0 < F ∧ Covers F T :=
  ⟨(T.sup id).factorial,Nat.factorial_pos _,fun _ h hr =>
    Nat.dvd_factorial hr (le_sup (f:=id) h)⟩

theorem key (hc : Covers F T) (Q : ℕ) [NeZero Q] :
    ∃ i : Fin F, digit i ∣ Q ∧ Disjoint (Q.divisors \ (digit i).divisors) T := by
  have hp := Nat.gcd_pos_of_pos_right Q (NeZero.pos F)
  have hu := Nat.le_of_dvd (NeZero.pos F) (Nat.gcd_dvd_right Q F)
  let i : Fin F := ⟨Q.gcd F - 1,by omega⟩
  have hi : digit i = Q.gcd F := Nat.sub_add_cancel hp
  refine ⟨i,?_⟩
  rw [hi]
  refine ⟨Nat.gcd_dvd_left _ _,disjoint_left.mpr ?_⟩
  intro r hr ht
  obtain ⟨h,h'⟩ := mem_sdiff.mp hr
  exact h' (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors h)
    (hc r ht (Nat.pos_of_mem_divisors h)),hp.ne'⟩)

abbrev reduce (h : p ∣ Q) := ZMod.castHom h (ZMod p)
theorem project (h : p ∣ Q) (d e : ℕ) (x : ZMod Q) :
    Briar.band Q d e p.divisors x = Briar.band p d e p.divisors (reduce h x) := by
  rw [Briar.band,Briar.band,crop (Nat.divisors_subset_of_dvd (NeZero.ne Q) h),crop (Subset.refl _)]
  apply congrArg Complex.re
  refine sum_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
  rw [reduce,slot_cast h (Nat.dvd_of_mem_divisors hr)]

theorem window (h : p ∣ Q) (a : ZMod Q) (d e : ℕ) (x : ZMod Q) :
    tint (-a) (Briar.band Q d e p.divisors) x =
    tint (-(reduce h a)) (Briar.band p d e p.divisors) (reduce h x) := by
  simp only [tint,project h,map_add,map_sub,map_neg]

end
end Linnik2.Hazel

end

/- HazelCosts -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable {B I : Type} [Fintype B] [Fintype I] {c : ℝ}
variable {U U' V V' : B → I → ℝ}

def Near (ε : ℝ) (U V : B → I → ℝ) := (𝔼 b, 𝔼 i, |U b i - V b i|) ≤ ε

lemma Near.mix (h : Near ε U V) (h' : Near ε U' V') (hc : c ∈ Set.Icc (0:ℝ) 1) :
    Near ε (blendK c U U') (blendK c V V') := by
  unfold Near at *
  refine le_trans (expect_le_expect fun b _ => expect_le_expect fun i _ =>
    show |blendK c U U' b i - blendK c V V' b i| ≤
      (1-c)*|U b i-V b i| + c*|U' b i-V' b i| from ?_) ?_
  · unfold blendK
    rw [show (1-c)*U b i+c*U' b i-((1-c)*V b i+c*V' b i)
          = (1-c)*(U b i-V b i)+c*(U' b i-V' b i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hc.1,abs_of_nonneg (sub_nonneg.mpr hc.2)]
  simp only [expect_add_distrib,←mul_expect]
  exact (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc.2))
    (mul_le_mul_of_nonneg_left h' hc.1)).trans_eq (by ring)

variable [NeZero n]

lemma small (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hε : 0 < ε)
    (ht : smallTail T (ε^2/21)) (hS : S ⊆ (3*Q).divisors)
    (hi : Disjoint ((3*Q).divisors \ S) T)
    {L : (ZMod Q)ˣ → I → Site Q}
    (hl : Density L (drift n j k (origin h))) (hj : 0 < j+k) (hd : 0 < d+e) :
    Near ε (fun b i => fullGrid n h d e (L b i)) (fun b i => lowGrid S h d e (L b i)) :=
  walk w (third h 1) hl hj hd hε ht hS hi

end
end Linnik2.Hazel

end

/- HazelPanel -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable [NeZero n]
def Panel (ε : ℝ) (n : ℕ) (h : Nat.Coprime 3 Q) (D : Grid Q) : Prop :=
  Near ε (g1 n h (fullGrid n h)) (g1 n h D) ∧
  Near ε (g2 n h (fullGrid n h)) (g2 n h D) ∧
  Near ε (g3 n h (fullGrid n h)) (g3 n h D)

theorem estimates (w : Wide (3*Q) n) (h : Nat.Coprime 3 Q) (hε : 0 < ε)
    (ht : smallTail T (ε^2/21)) (hS : S ⊆ (3*Q).divisors)
    (hi : Disjoint ((3*Q).divisors \ S) T) :
    Panel ε n h (lowGrid S h) := by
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
end Linnik2.Hazel

end

/- HazelRows -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable {F : ℕ}

def atKey (K : Key F) (d e : ℕ) (s : ZMod (digit K.1)) :=
  tint (-K.2.1) (Briar.band (digit K.1) d e (digit K.1).divisors) (K.2.2+s)

def track1 (K : Key F) (i : Fin n) :=
  (1-(1:ℝ)/2)*atKey K 1 2 (spark i)+(1/2)*atKey K 2 1 (-spark i)

def track2 (K : Key F) (i : Pair n) :=
  (1-(2:ℝ)/3)*((1-(1:ℝ)/2)*atKey K 0 2 (spark i.1+spark i.2)
    +(1/2)*atKey K 2 0 (-spark i.1+ -spark i.2))
    +(2/3)*atKey K 1 1 (spark i.1+ -spark i.2)

def track3 (K : Key F) (i : Triple n) :=
  (1-(1:ℝ)/2)*atKey K 0 1 (spark i.1.1+(spark i.1.2+ -spark i.2))
  +(1/2)*atKey K 1 0 (spark i.1.1+(-spark i.1.2+ -spark i.2))

variable (i : Fin F) (hd : digit i ∣ 3*Q) (h : Nat.Coprime 3 Q)
def encode (b : (ZMod Q)ˣ) : Key F :=
  ⟨i,reduce hd (cut h 1),reduce hd (atOne h b)⟩

theorem mk1 : g1 n h (lowGrid (digit i).divisors h) =
    fun b => track1 (encode i hd h b) := by
  funext b r
  simp only [g1,blendK,shift,negshift,lowGrid,window hd,track1,encode,atKey,spark,
    map_add,map_pow,map_ofNat,sub_eq_add_neg,map_neg]
  rfl

theorem mk2 : g2 n h (lowGrid (digit i).divisors h) =
    fun b => track2 (encode i hd h b) := by
  funext b r
  simp only [g2,blendK,addtwo,subtwo,mix,shift,negshift,lowGrid,window hd,track2,encode,atKey,
    spark,map_add,map_pow,map_ofNat,sub_eq_add_neg,map_neg,add_assoc]
  rfl

theorem mk3 : g3 n h (lowGrid (digit i).divisors h) =
    fun b => track3 (encode i hd h b) := by
  funext b r
  simp only [g3,blendK,addsub,subadd,addtwo,mix,shift,lowGrid,window hd,track3,encode,atKey,
    spark,map_add,map_pow,map_ofNat,sub_eq_add_neg,map_neg,add_assoc]
  rfl

end
end Linnik2.Hazel

end

/- HazelMenu -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

abbrev All (F : ℕ) (ε : ℝ) :=
  ∀ {Q n : ℕ} [NeZero Q] [NeZero n], Wide (3*Q) n →
    ∀ h : Nat.Coprime 3 Q, ∃ K : (ZMod Q)ˣ → Key F,
       Near ε (g1 n h (fullGrid n h)) (fun b => track1 (K b)) ∧
       Near ε (g2 n h (fullGrid n h)) (fun b => track2 (K b)) ∧
       Near ε (g3 n h (fullGrid n h)) (fun b => track3 (K b))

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
end Linnik2.Hazel

end

/- HazelTilt -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

variable {α : Type} [Fintype α] {a b z : ℝ}

def pulse (z : ℝ) (f : α → ℝ) (i : α) := max (1+z*(f i-𝔼 t, f t)) 0

def split (u : α → ℝ) (i : α) := u i / ∑ j, u j
def tilt (z : ℝ) (f : α → ℝ) := split (pulse z f)

lemma pulse_nn (z : ℝ) (f : α → ℝ) (i : α) : 0 ≤ pulse z f i := le_max_right _ _
lemma tilt_nn (z : ℝ) (f : α → ℝ) (i : α) : 0 ≤ tilt z f i :=
  div_nonneg (pulse_nn _ _ _) (sum_nonneg fun _ _ => pulse_nn _ _ _)

lemma hinge (a b : ℝ) : |max a 0 - max b 0| ≤ |a-b| := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [max_eq_left ha,max_eq_left hb]
  · rw [max_eq_left ha,max_eq_right hb,sub_zero,abs_of_nonneg ha]
    exact (show a ≤ a-b by linarith only [hb]).trans (le_abs_self _)
  · rw [max_eq_right ha,max_eq_left hb,zero_sub,abs_neg,abs_of_nonneg hb]
    rw [abs_sub_comm]
    exact (show b ≤ b-a by linarith only [ha]).trans (le_abs_self _)
  rw [max_eq_right ha,max_eq_right hb,sub_self,abs_zero]
  exact abs_nonneg _

variable [Nonempty α]
lemma pulse_mean (z : ℝ) (f : α → ℝ) : 1 ≤ 𝔼 i, pulse z f i := by
  have h := expect_le_expect (s:=univ) fun i _ => le_max_left (1+z*(f i-𝔼 t, f t)) (0:ℝ)
  simpa only [pulse,expect_add_distrib,←mul_expect,expect_sub_distrib,expect_const univ_nonempty,
    sub_self,mul_zero,add_zero] using h

lemma pulse_pos (z : ℝ) (f : α → ℝ) : 0 < ∑ i, pulse z f i := by
  have h := zero_lt_one.trans_le (pulse_mean z f)
  rw [Fintype.expect_eq_sum_div_card] at h
  rw [lt_div_iff₀ (by positivity),zero_mul] at h
  exact h

lemma tilt_one (z : ℝ) (f : α → ℝ) : ∑ i, tilt z f i = 1 := by
  simp only [tilt,split,←sum_div,div_self (pulse_pos z f).ne']

end
end Linnik2.Hazel

end

/- HazelNorm -/
section
namespace Linnik2.Hazel
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {α : Type} [Fintype α] {a b z : ℝ}

lemma scaled (u v : α → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hu₀ : 0 < ∑ i, u i) (hv₀ : 0 < ∑ i, v i) (i : α) :
    (∑ j, u j) * |split u i - split v i| ≤ |u i - v i| +
       |(∑ j, v j) - (∑ j, u j)| * split v i := by
  have h : (∑ j, u j)*(split u i - split v i) =
      (u i - v i) + ((∑ j, v j) - (∑ j, u j)) * split v i := by
    rw [mul_sub,sub_mul]
    have h₁ : (∑ j, u j)*split u i = u i := mul_div_cancel₀ _ hu₀.ne'
    have h₂ : (∑ j, v j)*split v i = v i := mul_div_cancel₀ _ hv₀.ne'
    rw [h₁,h₂]
    ring
  rw [←abs_of_pos hu₀, ←abs_mul,h,abs_of_pos hu₀]
  refine (abs_add_le ..).trans_eq ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ split v i from div_nonneg (hv i) hv₀.le)]

theorem normalized (u v : α → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hu₀ : 0 < ∑ i, u i) (hv₀ : 0 < ∑ i, v i) :
    (∑ j, u j) * (∑ i, |split u i - split v i|) ≤ 2*∑ i, |u i - v i| := by
  have hs := sum_le_sum (s:=univ) fun i _ => scaled u v hv hu₀ hv₀ i
  have h : ∑ i, split v i = 1 := by simp only [split,←sum_div,div_self hv₀.ne']
  rw [←mul_sum,sum_add_distrib,←mul_sum,h,mul_one,abs_sub_comm,←sum_sub_distrib] at hs
  have hu := abs_sum_le_sum_abs (fun i => u i - v i) univ
  linarith only [hs,hu]

end
end Linnik2.Hazel

end

/- HazelDistance -/
section
namespace Linnik2.Hazel
open Finset Real
open scoped BigOperators Classical
noncomputable section
variable {α : Type} [Fintype α] {a b z : ℝ}

def gap (u v : α → ℝ) := 𝔼 i, |u i-v i|
lemma gap_nn (u v : α → ℝ) : 0 ≤ gap u v := expect_nonneg fun _ _ => abs_nonneg _

variable [Nonempty α]

lemma pulse_gap (hz : 0 ≤ z) (f g : α → ℝ) :
    gap (pulse z f) (pulse z g) ≤ 2*z*gap f g := by
  have h : |(𝔼 i, f i) - (𝔼 i, g i)| ≤ gap f g := by
    rw [←expect_sub_distrib]
    exact abs_expect_le _ _
  have hh (i : α) : |pulse z f i - pulse z g i| ≤ z*(|f i-g i|+gap f g) := by
    refine (hinge _ _).trans ?_
    rw [show (1+z*(f i-𝔼 t, f t))-(1+z*(g i-𝔼 t, g t)) =
      z*((f i-g i)-((𝔼 t, f t)-(𝔼 t, g t))) by ring,abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl h)) hz
  refine (expect_le_expect (s:=univ) fun i _ => hh i).trans_eq ?_
  rw [←mul_expect,expect_add_distrib,expect_const univ_nonempty]
  unfold gap
  ring

lemma tilt_gap (hz : 0 ≤ z) (f g : α → ℝ) :
    (∑ i, |tilt z f i-tilt z g i|) ≤ 4*z*gap f g := by
  have hu := normalized _ _ (pulse_nn z g) (pulse_pos z f) (pulse_pos z g)
  have hs : (𝔼 i, pulse z f i) * (∑ i, |tilt z f i-tilt z g i|) ≤
      2*gap (pulse z f) (pulse z g) := by
    rw [Fintype.expect_eq_sum_div_card,gap,Fintype.expect_eq_sum_div_card,div_mul_eq_mul_div,
      ←mul_div_assoc]
    exact div_le_div_of_nonneg_right hu (by positivity)
  have ht := le_mul_of_one_le_left
    (show 0 ≤ ∑ i, |tilt z f i-tilt z g i| from sum_nonneg fun _ _ => abs_nonneg _)
    (pulse_mean z f)
  exact ht.trans (hs.trans (by linarith only [pulse_gap hz f g]))

end
end Linnik2.Hazel

end

/- HazelData -/
section
namespace Linnik2.Hazel
open Finset Real GBLin.Alias GBLin.AliasPack Briar Arcade
open scoped BigOperators Classical
noncomputable section

variable {Q n j k d e : ℕ} [NeZero Q] {S T : Finset ℕ} {ε : ℝ}

structure Row (n : ℕ) where
  u : Fin n → ℝ
  v : Pair n → ℝ
  w : Triple n → ℝ

def Row.diff (x y : Row n) := gap x.u y.u + gap x.v y.v + gap x.w y.w

lemma Row.diff_nn (x y : Row n) : 0 ≤ x.diff y := add_nonneg (add_nonneg (gap_nn _ _) (gap_nn _ _)) (gap_nn _ _)

lemma Row.u_bound (x y : Row n) : gap x.u y.u ≤ x.diff y :=
  le_trans (le_add_of_nonneg_right (gap_nn _ _)) (le_add_of_nonneg_right (gap_nn _ _))

def allRows (n : ℕ) (h : Nat.Coprime 3 Q) (b : (ZMod Q)ˣ) : Row n :=
  ⟨g1 n h (fullGrid n h) b,g2 n h (fullGrid n h) b,g3 n h (fullGrid n h) b⟩

def choices {F : ℕ} (i : Key F) (n : ℕ) : Row n :=
  ⟨track1 i,track2 i,track3 i⟩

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
end Linnik2.Hazel

end

/- HazelScheme -/
section
namespace Linnik2.Hazel
open Finset Real Filter Blue Kiln Arcade Briar Weave
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {A ε R t : ℝ}
variable {I J : Type}

abbrev History := ∀ n : ℕ, Row n

def Report (h : Nat.Coprime 3 Q) (n : ℕ) (L : History → I → Label) (A ε R : ℝ) :=
  ∃ F : (ZMod Q)ˣ → ℝ, (𝔼 b, F b) ≤ A * (𝔼 b, Briar.mass n h b) + ε ∧
    ∀ b (P : History), ∀ {J : Type} [Fintype J] (v : J → Fin n → ℝ) (r : J → ℝ),
      Weave.At v r (L P) →
      (∑ y, yield4 n h b (v y)*r y) ≤
        F b + R * ((allRows n h b).diff (P n) + Surplus v r)

def Catalog (A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧
    ∃ (I : Type) (_ : Fintype I) (L : History → I → Label),
      ∀ᶠ q : ℕ in atTop, ∃ (Q : ℕ) (_ : NeZero Q) (s : Shell (rack q) Q),
        Report s.coprime q.factorial L A ε R

variable {L : History → I → Label}

theorem Report.toEstimate (hr : 0 ≤ R) (h₀ : Report h n L A ε R)
    (P : J → History) (K : (ZMod Q)ˣ → J)
    (hp : (𝔼 b, (allRows n h b).diff (P (K b) n)) ≤ t) :
    Estimate h n (fun ji : J × I => L (P ji.1) ji.2) A (ε+R*t) R := by
  obtain ⟨F,hF,hG⟩ := h₀
  refine ⟨fun b => F b + R*(allRows n h b).diff (P (K b) n),?_,?_⟩
  · rw [expect_add_distrib,←mul_expect,←add_assoc]
    exact add_le_add hF (mul_le_mul_of_nonneg_left hp hr)
  intro b J' _ v r hv
  have ha : Weave.At v r (L (P (K b))) :=
    ⟨hv.box,hv.path,hv.nn,hv.low,hv.mass,fun i => hv.paid (K b,i)⟩
  rw [add_assoc,←mul_add]
  exact hG b (P (K b)) v r ha

end
end Linnik2.Hazel

end

/- HazelGate -/
section
namespace Linnik2.Hazel
open Finset Real Filter Blue Kiln Arcade Briar Weave
open scoped BigOperators Classical Topology
noncomputable section
variable {Q w d n q : ℕ} [NeZero Q] [NeZero w]
variable {h : Nat.Coprime 3 Q} {A ε R t : ℝ}
variable {I J : Type}

theorem Catalog.rates (hc : Catalog A) : Rates A := by
  intro ε hε
  obtain ⟨R,hR,I,hI,L,hu⟩ := hc _ (half_pos hε)
  let t := ε/2/(R+1)
  have ht : 0 < t := by unfold t; positivity
  have h₁ : ε/2 + R*t ≤ ε := by
    have h₂ : (R+1)*t = ε/2 := by unfold t; field_simp
    linarith only [ht,h₂]
  obtain ⟨J,hJ,P,hP⟩ := menu ht
  refine ⟨R,hR,J × I,inferInstance,fun ji => L (P ji.1) ji.2,?_⟩
  filter_upwards [hu] with q hq
  obtain ⟨Q,_,s,hf⟩ := hq
  obtain ⟨K,hK⟩ := hP (Weave.wide s) s.coprime
  obtain ⟨F,hF,hG⟩ := hf.toEstimate hR P K hK
  exact ⟨Q,_,s,F,hF.trans (add_le_add le_rfl h₁),hG⟩

theorem Catalog.frozen (h : Catalog A) (ha : 0 ≤ A) (hA : A < 7/8) :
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
end Linnik2.Hazel

end

/- NectarLine -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Gannet
open Linnik2.Blue
open Pecan (gate)
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]
variable {n d m : ℕ} {x y a b r s t ε δ : ℝ}

structure Conflict where
  f : ℝ → ℝ
  g : ℝ → ℝ
  hf : Continuous f
  hg : Continuous g
  zf : f 0 = 0
  zg : g 0 = 0
  unit : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, x^2+y^2 ≤ 1 → f x + g y ≤ 1

lemma floor_exists {f : ℝ → ℝ} (hf : Continuous f) (hz : f 0 = 0) (ha : 0 < a) :
    ∃ r ∈ Set.Ioc (0:ℝ) 1, (r=1 ∨ a ≤ f r) ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, a ≤ f x → r ≤ x := by
  let S := Set.Icc (0:ℝ) 1 ∩ {x | a ≤ f x}
  have hc : IsCompact (insert 1 S) :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const hf)).insert _
  obtain ⟨r,hr,hmin⟩ := hc.exists_isMinOn ⟨1,Set.mem_insert _ _⟩ continuous_id.continuousOn
  have h₁ : r ≤ 1 := hmin (Set.mem_insert ..)
  refine ⟨r,⟨?_,h₁⟩,?_,fun x hx h => hmin (Set.mem_insert_of_mem _ ⟨hx,h⟩)⟩
  · rcases Set.mem_insert_iff.mp hr with rfl|h
    · exact zero_lt_one
    refine lt_of_le_of_ne h.1.1 ?_
    rintro rfl
    exact (not_le.mpr ha) ((show a ≤ f 0 from h.2).trans_eq hz)
  exact (Set.mem_insert_iff.mp hr).imp_right fun h => h.2

variable (C : Conflict)

lemma left (hx : x ∈ Set.Icc (0:ℝ) 1) : C.f x ≤ 1 := by
  simpa only [C.zg,add_zero] using C.unit x hx 0 (by norm_num)
    (by rw [zero_pow (by decide : 2≠0),add_zero]; exact pow_le_one₀ hx.1 hx.2)

lemma right (hx : x ∈ Set.Icc (0:ℝ) 1) : C.g x ≤ 1 := by
  simpa only [C.zf,zero_add] using C.unit 0 (by norm_num) x hx
    (by rw [zero_pow (by decide : 2≠0),zero_add]; exact pow_le_one₀ hx.1 hx.2)

end
end Linnik2.Finch.Nectar

end

/- NectarCut -/
section
namespace Linnik2.Finch.Nectar
open Finset Real Gannet
open Linnik2.Blue
open Pecan (gate)
open scoped BigOperators Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I]
variable {n d m : ℕ} {x y a b r s t ε δ : ℝ}

variable (C : Conflict)

theorem thresholds (i : Fin n) :
    ∃ a b : ℝ, (a ∈ Set.Ioc (0.5:ℝ) 1 ∧ b ∈ Set.Ioc (0.5:ℝ) 1 ∧ 1.5 < a+b) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, line i ≤ C.f x → a ≤ (1+x^2)/2) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, line i.rev ≤ C.g x → b ≤ (1+x^2)/2) := by
  obtain ⟨r,hr,hf,pr⟩ := floor_exists C.hf C.zf (line_mem i).1
  obtain ⟨s,hs,hg,ps⟩ := floor_exists C.hg C.zg (line_mem i.rev).1
  have hh : 1 < r^2 + s^2 := by
    by_contra! h
    rcases hf with h₁|h₁
    · nlinarith only [h,h₁,sq_pos_of_pos hs.1]
    rcases hg with h₂|h₂
    · nlinarith only [h,h₂,sq_pos_of_pos hr.1]
    exact (not_le.mpr (line_sum i)) ((add_le_add h₁ h₂).trans
      (C.unit r ⟨hr.1.le,hr.2⟩ s ⟨hs.1.le,hs.2⟩ h))
  refine ⟨(1+r^2)/2,(1+s^2)/2,⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩,?_,?_⟩
  · linarith only [sq_pos_of_pos hr.1]
  · linarith only [show r^2 ≤ 1 from pow_le_one₀ hr.1.le hr.2]
  · linarith only [sq_pos_of_pos hs.1]
  · linarith only [show s^2 ≤ 1 from pow_le_one₀ hs.1.le hs.2]
  · linarith only [hh]
  · intro x hx hp
    exact div_le_div_of_nonneg_right (add_le_add le_rfl
      (pow_le_pow_left₀ hr.1.le (pr x hx hp) 2)) (by norm_num)
  intro x hx hp
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (pow_le_pow_left₀ hs.1.le (ps x hx hp) 2)) (by norm_num)

def headAt (i : Fin n) := (thresholds C i).choose
def tailAt (i : Fin n) := (thresholds C i).choose_spec.choose

lemma scoresAt (i : Fin n) :
    headAt C i ∈ Set.Ioc (0.5:ℝ) 1 ∧ tailAt C i ∈ Set.Ioc (0.5:ℝ) 1 ∧
      1.5 < headAt C i + tailAt C i := (thresholds C i).choose_spec.choose_spec.1

end
end Linnik2.Finch.Nectar

end
