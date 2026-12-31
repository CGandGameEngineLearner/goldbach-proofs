import Conjectures.EdgePublic.FerroCoolingRankedLaw.MarkedCycles
import Conjectures.EdgePublic.FerroCoolingRankedLaw.RankedSampling

/-
For the cooling regime of EDGE-Public, quantum-ferromagnets-cycles-diffusion
V08, commit 966754083afb10833d85582cd4d2590ecd8db476.
Recolouring the marked cycles gives an injection into pairs consisting
of an invariant ordinary colouring and an ordered sample of roots.
The count of interior histograms supplies the limiting density. Finally
identify the normalized weighted average with the prescribed series.
-/

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
variable {m r K : ℕ} (C : Colors m r K) (σ : Perm X) (j : Fin m → ℕ)

def redye (f : Fin m → Fin (r+1)) (c : Fin (K+1)) : Fin (r+1) :=
  Sum.elim f (Sum.elim (fun _ => 0) id) (C.e.symm c)

theorem redye_b (f : Fin m → Fin (r+1)) (i : Fin m) : redye C f (C.b i) = f i := by
  simp [redye,Colors.b]

theorem redye_o (f : Fin m → Fin (r+1)) (a : Fin (r+1)) : redye C f (C.o a) = a := by
  simp [redye,Colors.o]

def tagged (w : X → Fin (K+1)) (x : Fin m → X) :=
  ∀ i, w (x i) = C.b i ∧ minimalPeriod σ (x i) = cnt w (C.b i)

def records (A : Finset (Fin (r+1) → ℕ)) :
    Finset ((Fin (r+1) → ℕ) × (X → Fin (K+1)) × (Fin m → X)) :=
  (A ×ˢ univ ×ˢ univ).filter fun t =>
    (t.2.1 ∘ σ = t.2.1 ∧ cnt t.2.1 = C.fill j t.1) ∧ tagged C σ t.2.1 t.2.2

theorem fact_expand (w : X → Fin (K+1)) :
    fact σ C.B ∅ w = ∑ x : Fin m → X, if tagged C σ w x then (1:ℝ) else 0 := by
  rw [fact,prod_empty,mul_one,Colors.B,prod_image C.b_inj.injOn]
  simp only [site,sum_filter]
  rw [Fintype.prod_sum (fun (i : Fin m) (y : X) =>
    if w y = C.b i ∧ minimalPeriod σ y = cnt w (C.b i) then (1:ℝ) else 0)]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_boole]
  simp only [tagged,mem_univ,true_implies]
  congr 1

theorem records_eq (A : Finset (Fin (r+1) → ℕ)) :
    ((records C σ j A).card:ℝ) =
    ∑ n ∈ A, plain σ (fact σ C.B ∅) (C.fill j n) := by
  rw [records,←sum_boole,sum_product]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_product,plain,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w ∘ σ = w ∧ cnt w = C.fill j n
  · simp only [hw,true_and,ite_true,fact_expand]
  simp only [hw,false_and,ite_false,sum_const_zero]

variable {C σ j} {w v : X → Fin (K+1)} {x : Fin m → X} {n n' : Fin (r+1) → ℕ}

theorem tagged_tuples (hw : w ∘ σ = w) (hn : cnt w = C.fill j n) (ht : tagged C σ w x) :
    x ∈ RankPerm.tuples σ j := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro i; rw [(ht i).2,hn,C.fill_b]
  intro i k h
  exact C.b_inj ((ht i).1.symm.trans ((fixed_col σ hw h).symm.trans (ht k).1))

theorem tagged_orbit (hw : w ∘ σ = w) (ht : tagged C σ w x) (i : Fin m) (y : X) :
    w y = C.b i ↔ σ.SameCycle (x i) y := by
  have hs : orbit σ (x i) ⊆ univ.filter (fun z => w z = C.b i) :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,(fixed_col σ hw ((mem_orbit _ _ _).mp hz)).trans (ht i).1⟩
  have e := eq_of_subset_of_card_le hs (by rw [orbit_card,(ht i).2];exact le_rfl)
  rw [←mem_orbit,e,mem_filter]
  simp

theorem redye_out (hw : w ∘ σ = w) (hn : cnt w = C.fill j n) (ht : tagged C σ w x)
    (f : Fin m → Fin (r+1)) (y : X) (hy : ¬ ∃ i, σ.SameCycle (x i) y) :
    C.o (redye C f (w y)) = w y := by
  have hb (i) : w y ≠ C.b i := fun h => hy ⟨i,(tagged_orbit hw ht i y).mp h⟩
  have hh (i) : w y ≠ C.h i := (cnt_zero w _).mp (by rw [hn,C.fill_h]) y
  obtain ⟨i,hi⟩ := C.e.surjective (w y)
  rcases i with i|i|a
  · exact (hb i hi.symm).elim
  · exact (hh i hi.symm).elim
  change C.o a = w y at hi
  rw [←hi,redye_o]

theorem redye_inj (hw : w ∘ σ = w) (hn : cnt w = C.fill j n) (ht : tagged C σ w x)
    (hv : v ∘ σ = v) (hn' : cnt v = C.fill j n') (ht' : tagged C σ v x)
    {f g : Fin m → Fin (r+1)} (he : redye C f ∘ w = redye C g ∘ v) :
    f = g ∧ n = n' ∧ w = v := by
  have ew : w = v := by
    funext y
    by_cases hy : ∃ i, σ.SameCycle (x i) y
    · obtain ⟨i,hi⟩ := hy
      rw [(tagged_orbit hw ht i y).mpr hi,(tagged_orbit hv ht' i y).mpr hi]
    exact (redye_out hw hn ht f y hy).symm.trans
      ((congrArg C.o (congrFun he y)).trans (redye_out hv hn' ht' g y hy))
  refine ⟨?_,?_,ew⟩
  · funext i
    have h := congrFun he (x i)
    simpa only [comp_apply,(ht i).1,(ht' i).1,redye_b] using h
  funext a
  rw [← C.fill_o j n a,← C.fill_o j n' a,←hn,←hn',ew]

variable (C σ j)

theorem records_bound (A : Finset (Fin (r+1) → ℕ)) :
    ((r:ℝ)+1)^m * (∑ n ∈ A, plain σ (fact σ C.B ∅) (C.fill j n)) ≤
      tilt r σ * ((RankPerm.tuples σ j).card:ℝ) := by
  let S := (univ : Finset (Fin m → Fin (r+1))) ×ˢ records C σ j A
  let P := univ.filter (fun w : X → Fin (r+1) => w ∘ σ = w)
  let T := P ×ˢ RankPerm.tuples σ j
  have hs : (S.card:ℝ) = ((r:ℝ)+1)^m * (∑ n ∈ A, plain σ (fact σ C.B ∅) (C.fill j n)) := by
    rw [←records_eq,show S = _ ×ˢ _ from rfl,card_product,card_univ,Fintype.card_fun]
    simp
  have ht : (T.card:ℝ) = tilt r σ * ((RankPerm.tuples σ j).card:ℝ) := by
    rw [show T = P ×ˢ _ from rfl,card_product,Nat.cast_mul,tilt_eq,sum_boole]
  rw [←hs,←ht,Nat.cast_le]
  refine card_le_card_of_injOn (fun t => (redye C t.1 ∘ t.2.2.1, t.2.2.2)) ?_ ?_
  · rintro ⟨f,n,w,x⟩ hs
    obtain ⟨⟨hw,hn⟩,hx⟩ := (mem_filter.mp (mem_product.mp hs).2).2
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,tagged_tuples hw hn hx⟩
    exact (comp_assoc _ _ _).trans (congrArg (redye C f ∘ ·) hw)
  rintro ⟨f,n,w,x⟩ hs ⟨g,n',v,y⟩ ht he
  obtain ⟨⟨hw,hn⟩,hx⟩ := (mem_filter.mp (mem_product.mp hs).2).2
  obtain ⟨⟨hv,hn'⟩,hy⟩ := (mem_filter.mp (mem_product.mp ht).2).2
  change (redye C f ∘ w,x) = (redye C g ∘ v,y) at he
  obtain ⟨heq,rfl⟩ := Prod.mk.inj he
  obtain ⟨ef,en,ew⟩ : f = g ∧ n = n' ∧ w = v := redye_inj hw hn hx hv hn' hy heq
  subst g n' v
  rfl

theorem core_bound (C : Colors m r K) (τ : I → Perm X) (β : ℝ) (hb : 0 ≤ β)
    (j : Fin m → ℕ) (A : Finset (Fin (r+1) → ℕ)) :
    ((r:ℝ)+1)^m * (∑ n ∈ A, core τ β C.B ∅ (C.fill j n)) ≤
      ∑ σ, wt τ β σ * tilt r σ * ((RankPerm.tuples σ j).card:ℝ) := by
  unfold core
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_sum,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (records_bound C σ j A) (wt_pos _ hb _)

end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Filter Topology

/-- With any fixed number of marked cycles the spectral error vanishes. -/
theorem waste_lim (r m : ℕ) : Tendsto (fun l => waste r m (vol l) (E l)) atTop (𝓝 0) := by
  have h : Tendsto (fun l => ((vol l:ℝ)+1)/vol l) atTop (𝓝 1) := by
    simpa only [add_div,fun l => div_self (vol_pos l).ne',add_zero] using
      (show Tendsto (fun l => ((vol l:ℝ) / vol l) + 1 / vol l) atTop (𝓝 (1+0)) from
        (show Tendsto (fun l => (vol l:ℝ) / vol l) atTop (𝓝 1) from by
          simpa only [fun l => div_self (vol_pos l).ne'] using
            (tendsto_const_nhds (x:=(1:ℝ)) (f:=(atTop:Filter ℕ)))).add (const_small 1))
  have hs := (count_lim r).mul ((err_small r).add
    ((((h.pow 2).pow m).mul (err_small (r+2*m))).const_mul (2*m:ℝ)))
  simp only [mul_zero,add_zero] at hs
  refine hs.congr' (Eventually.of_forall fun l => ?_)
  dsimp only [waste,amp]
  have hv := vol_pos l
  rw [div_pow,div_pow,pow_add, pow_mul]
  field_simp

theorem count_ratio (r M N : ℕ) (hn : 0 < (N:ℝ)) :
    ((M:ℝ)/(N+r))^r ≤ countH r M / countH r N := by
  have ha : M^r ≤ (M+r).descFactorial r :=
    le_trans (Nat.pow_le_pow_left (by omega : M ≤ (M+r)+1-r) _) (Nat.pow_sub_le_descFactorial _ _)
  have hb := Nat.descFactorial_le_pow (N+r) r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ha hb
  have h1 : (M:ℝ)^r ≤ r.factorial * countH r M := by unfold countH;exact_mod_cast ha
  have h2 : (r.factorial:ℝ) * countH r N ≤ (N+(r:ℝ))^r := by unfold countH;exact_mod_cast hb
  rw [div_pow,div_le_div_iff₀ (by positivity) (hist_pos _ _)]
  calc (M:ℝ)^r * countH r N ≤ r.factorial * countH r M * countH r N :=
          mul_le_mul_of_nonneg_right h1 (hist_pos _ _).le
       _ = countH r M * (r.factorial * countH r N) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left h2 (hist_pos _ _).le

def off (r l : ℕ) := (r+1)*(2*D l)
def shrink (r : ℕ) (δ : ℝ) (l : ℕ) :=
  (1 - (off r l:ℝ) / (δ*vol l)) / (((vol l:ℝ)+r)/vol l)

theorem off_lim (r : ℕ) : Tendsto (fun l => (off r l:ℝ) / vol l) atTop (𝓝 0) := by
  have h := D_small.const_mul (((r:ℝ)+1)*2)
  simpa only [off,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    mul_assoc,mul_div_assoc,mul_zero] using h

theorem shrink_lim (r : ℕ) (δ : ℝ) : Tendsto (shrink r δ) atTop (𝓝 1) := by
  have ho := (off_lim r).div_const δ
  have hs : Tendsto (fun l => ((vol l:ℝ)+r)/vol l) atTop (𝓝 1) := by
    simp only [add_div,fun l => div_self (vol_pos l).ne']
    simpa only [add_zero] using (const_small r).const_add 1
  have ht := (ho.const_sub 1).div hs one_ne_zero
  simp only [zero_div,sub_zero,div_one] at ht
  refine ht.congr' (Eventually.of_forall fun l => ?_)
  simp only [shrink,Pi.div_apply,div_mul_eq_div_div_swap]

end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Filter Topology

theorem smaller (r l W : ℕ) (δ : ℝ) (hd : 0 < δ) (h : δ*vol l ≤ W)
    (ho : (off r l:ℝ) ≤ δ*vol l) :
    shrink r δ l * ((W:ℝ)/vol l) ≤ ((W-off r l:ℕ):ℝ) / (vol l + (r:ℝ)) := by
  have hv := vol_pos l
  have hw : off r l ≤ W := by exact_mod_cast ho.trans h
  have he := mul_le_mul_of_nonneg_left h (div_nonneg (Nat.cast_nonneg (α:=ℝ) (off r l))
    (by positivity : 0 ≤ δ * vol l))
  rw [div_mul_cancel₀ _ (by positivity)] at he
  rw [shrink,Nat.cast_sub hw,div_div_eq_mul_div,div_mul_div_comm,
    mul_right_comm _ (vol l:ℝ),mul_div_mul_right _ _ hv.ne']
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem eventual_ratio (r m : ℕ) (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, (off r l:ℝ) ≤ δ*vol l ∧
     ∀ W : ℕ, δ*vol l ≤ W →
      (1-ε) * ((W:ℝ)/vol l)^r ≤
        (1-waste r m (vol l) (E l)) * (countH r (W-off r l) / countH r (vol l)) := by
  have hz := (waste_lim r m).const_sub 1
  have hs := shrink_lim r δ
  have hl := hz.mul (hs.pow r)
  rw [one_pow,sub_zero,mul_one] at hl
  rw [sub_zero] at hz
  filter_upwards [hl.eventually (lt_mem_nhds (by linarith : 1-ε < 1)),
    hz.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hs.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    (off_lim r).eventually (gt_mem_nhds hd)] with l hl hz hs ho
  have hp := ((div_lt_iff₀ (vol_pos l)).mp ho).le
  refine ⟨hp,fun W hW => ?_⟩
  refine (mul_le_mul_of_nonneg_right hl.le (by positivity)).trans ?_
  rw [mul_assoc,←mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (count_ratio r (W-off r l) _ (vol_pos l))) hz.le
  exact pow_le_pow_left₀ (mul_nonneg hs.le (by positivity)) (smaller r l W δ hd hW hp) r

end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Filter Topology Equiv Finset
open scoped Classical
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {m d : ℕ}
  (r : ℕ) (τ : I → Perm X) (β : ℝ) {E : ℝ}
def prob (σ : Perm X) := wt τ β σ * tilt r σ / part r τ β

theorem prob_nonneg (hb : 0 ≤ β) (σ : Perm X) : 0 ≤ prob r τ β σ :=
  div_nonneg (mul_nonneg (wt_pos _ hb _) (zero_le_one.trans (tilt_ge _ _)))
    (zero_le_one.trans (part_ge _ _ _ hb))

theorem prob_sum (hb : 0 ≤ β) : ∑ σ, prob r τ β σ = 1 := by
  unfold prob
  rw [←sum_div]
  exact div_self (show 0 < part r τ β from lt_of_lt_of_le zero_lt_one (part_ge _ _ _ hb)).ne'

theorem prob_lb (hb : 0 ≤ β) (he : 0 ≤ E) (hd : 2 ≤ d)
    (flat : MultiFlat (m+m+r) d E (fun G => signedT G τ β))
    (M : ℕ) (j : Fin m → ℕ)
    (ht : (∑ i, j i) + (M+(r+1)*(2*d)) = Fintype.card X)
    (hj : ∀ i, 2*d ≤ j i) :
    ((r:ℝ)+1)^m * ((1-waste r m (Fintype.card X) E)*(countH r M / countH r (Fintype.card X))) ≤
      ∑ σ, prob r τ β σ * ((RankPerm.tuples σ j).card:ℝ) := by
  let C := Colors.canonical m r
  have h1 := low_sum C τ β hb he hd flat M j ht hj
  have h2 := core_bound C τ β hb j ((hist r M).image (shift r d))
  have hp : 0 < part r τ β := lt_of_lt_of_le zero_lt_one (part_ge _ _ _ hb)
  simp only [prob,div_mul_eq_mul_div,←sum_div]
  rw [le_div_iff₀ hp]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2)
  exact le_of_eq (by ring)

theorem moments (b : ℕ → ℝ) (hp : ∀ l, 0 < b l) (har : Ar b) :
    RankBeta.MomentLower r (fun l => FSM.Tor (l+3))
      (fun l => prob r (FSM.tau (l+3)) (b l)) := by
  intro m ε δ he hδ
  filter_upwards [eventual_ratio r m ε δ he hδ,eventual_multi (m+m+r) b hp har,
    D_lim.eventually (eventually_ge_atTop 2)] with l hl hflat hd
  intro j
  have hc : Fintype.card (FSM.Tor (l+3)) = vol l := FDD.cardT _
  rw [hc]
  intro ht hj hr
  have hw : off r l ≤ RankBeta.rest (vol l) j := by exact_mod_cast hl.1.trans hr
  have hm : (∑ i, j i) + (RankBeta.rest (vol l) j - off r l + (r+1)*(2*D l)) =
      Fintype.card (FSM.Tor (l+3)) := by
    change _ + (_ + off r l) = _
    rw [Nat.sub_add_cancel hw,hc,RankBeta.rest,Nat.add_sub_of_le ht]
  have hv (i) : 2*D l ≤ j i := by
    have h : off r l ≤ j i := by exact_mod_cast hl.1.trans (hj i)
    exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h
  have h := prob_lb r _ _ (hp l).le (Real.exp_pos _).le hd hflat _ j hm hv
  rw [hc] at h
  rw [mul_comm (1-ε),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hl.2 _ hr) (by positivity)).trans h
end Cooling.Marked
end

namespace Cooling.Marked
theorem prob_final (l r : ℕ) (b : ℝ) (F : (ℕ → ℝ) → ℝ) :
    (∑ σ, prob r (FSM.tau (l+3)) b σ * F (RankPerm.enum σ)) =
    (Real.exp (-3*(vol l:ℝ)*b/2)*FSM.totf (FSM.tau (l+3)) (b/2)
      (fun σ => tilt r σ * F (RankPerm.enum σ))) /
    (Real.exp (-3*(vol l:ℝ)*b/2)*FSM.totf (FSM.tau (l+3)) (b/2)
      (tilt r)) := by
  have hc : Fintype.card (FSM.Tor (l+3)) = vol l := FDD.cardT _
  have hv : -(Fintype.card (FSM.Tor (l+3) × Fin 3):ℝ) = -3*(vol l:ℝ) := by
    rw [Fintype.card_prod,hc,Fintype.card_fin];push_cast;ring
  simp only [prob,div_mul_eq_mul_div,←Finset.sum_div,mul_assoc]
  rw [part,wt_tot,wt_tot,hv]
  ring_nf
end Cooling.Marked

set_option maxHeartbeats 600000 in
theorem Conjectures.EdgePublic.FerroCoolingRankedLaw : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let weight := fun {l : ℕ} (q : ℕ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (q:ℝ)^((1:ℝ)/len σ x)

∀ (β : ℕ → ℝ), (∀ l, 0 < β l) →
 (Filter.Tendsto (fun l => (min 1 (β l/R l^2))^(-(11:ℝ)/2)*(Real.log (V l))^8/V l)
 Filter.atTop (nhds 0)) →
∀ q : ℕ, 1 ≤ q →
∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, (1-(1-t i)^q)) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let ranks := fun l (σ : Equiv.Perm (X l)) (i : ℕ) =>
 let above := fun k : ℕ => ∑ x : X l, if k ≤ len σ x then (1:ℝ)/len σ x else 0
 ((((Finset.range (V l+1)).filter (fun k => (i:ℝ) < above k)).sup id : ℕ):ℝ)/V l
∀ F : Y → ℝ, Measurable F → (∀ x, |F x| ≤ 1) →
(∀ x y, Summable (fun i => |x i-y i|) → |F x-F y| ≤ ∑' i, |x i-y i|) →
Filter.Tendsto (fun l =>
 bg l (β l) (fun σ => weight q σ * F (ranks l σ))/bg l (β l) (weight q))
 Filter.atTop (nhds (∫ θ, F (P θ) ∂ν)))) := by
  classical
  intro X E V tip net len wt tot av R gap bg Z weight β hp har q hq Θ ms ν hν U P hu hP hs hc hr Y ranks F hf hb hl
  obtain ⟨r,rfl⟩ : ∃ r, q = r+1 := ⟨q-1,by omega⟩
  have hX : Filter.Tendsto (fun l => Fintype.card (FSM.Tor (l+3))) Filter.atTop Filter.atTop :=
    Cooling.vol_lim.congr' (Filter.Eventually.of_forall fun l => (FDD.cardT _).symm)
  have h := RankBeta.ranked_limit r (fun l => FSM.Tor (l+3))
    (fun l => Cooling.Marked.prob r (FSM.tau (l+3)) (β l)) hX
    (fun l => Cooling.Marked.prob_nonneg _ _ _ (hp l).le)
    (fun l => Cooling.Marked.prob_sum _ _ _ (hp l).le)
    (Cooling.Marked.moments r β hp har) Θ ν U P hu hP hs hc hr F hf hb hl
  refine h.congr' (Filter.Eventually.of_forall fun l => ?_)
  have hcard : Fintype.card (FSM.Tor (l+3)) = V l := FDD.cardT _
  have hlen : ∀ σ : Equiv.Perm (X l), ∀ x, len σ x = Function.minimalPeriod σ x := by
    intro σ x
    change ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0 = _
    rw [← hcard]; exact FSM.period _ _
  have ht : @weight l (r+1) = Cooling.tilt r := by
    funext σ
    unfold weight
    simp only [hlen]
    rfl
  have henum : ranks l = @RankPerm.enum (X l) _ := by
    funext σ i
    unfold ranks RankPerm.enum
    simp only [hlen,← hcard]
    rfl
  dsimp only
  rw [henum,ht]
  exact Cooling.Marked.prob_final l r (β l) F
