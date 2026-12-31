import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.KStep
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.HistPairedSwaps

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

open History726 Equiv
variable {F G : KTest k} {E : ℝ} {B : Finset (Fin k)}

def ModSwap (B : Finset (Fin k)) (E : ℝ) (F : KTest k) : Prop :=
  ∀ x y, x ∉ B → y ∉ B → ∀ π : Perm (Fin k),
    |F (swap x y * π * swap x y) - F π| ≤ E

lemma conjugPair (g : Perm (Fin k)) (a b : Fin k) :
    g * swap a b * g⁻¹ = swap (g a) (g b) := by
  rw [mul_swap_eq_swap_mul,mul_inv_cancel_right]

lemma op_conj (F : KTest k) (g π : Perm (Fin k)) :
    K_op k F (g * π * g⁻¹) = K_op k (fun ρ => F (g * ρ * g⁻¹)) π := by
  unfold K_op
  congr 1
  symm
  apply Fintype.sum_equiv g
  intro a
  apply Fintype.sum_equiv g
  intro b
  rw [← conjugPair]
  group

lemma mod_op (h : ModSwap B E F) (he : 0 ≤ E) : ModSwap B E (K_op k F) := by
  intro x y hx hy π
  have hq := K_op_abs_le k (fun ρ => F (swap x y * ρ * swap x y) - F ρ) he
    (h x y hx hy) π
  rw [K_op_sub] at hq
  simpa using
    (show |K_op k F (swap x y * π * (swap x y)⁻¹) - K_op k F π| ≤ E by
      rw [op_conj]
      simpa using hq)

lemma mod_two (h : ModSwap B E F) {x y a b : Fin k}
    (hx : x ∉ B) (hy : y ∉ B) (ha : a ∉ B) (hb : b ∉ B) (π : Perm (Fin k)) :
    let g := swap x a * swap y b
    |F (g * π * g⁻¹) - F π| ≤ 2*E := by
  intro g
  have e : g * π * g⁻¹ = swap x a * (swap y b * π * swap y b) * swap x a := by
    simp [g,mul_assoc]
  rw [e,two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h x a hx ha _) (h y b hy hb _))

def pair (F G : KTest k) (s : Perm (Fin k)) :=
  unifK k (fun π => F π * G (π*s))

lemma pair_bound (hf : ∀ i, |F i| ≤ 2) (hg : ∀ i, |G i| ≤ 2) (s : Perm (Fin k)) :
    |pair F G s| ≤ 4 := by
  have h (π) : |F π * G (π*s)| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (hf _) (hg _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  apply abs_le.mpr
  exact ⟨(unifK_const k (-4)).symm.le.trans (unifK_mono fun i => (abs_le.mp (h i)).1),
    (unifK_mono fun i => (abs_le.mp (h i)).2).trans (unifK_const k 4).le⟩

lemma pair_change (hf : ∀ i, |F i| ≤ 2) (hg : ∀ i, |G i| ≤ 2)
    (s g : Perm (Fin k)) (h1 : ∀ i, |F (g*i*g⁻¹)-F i| ≤ 2*E)
    (h2 : ∀ i, |G (g*i*g⁻¹)-G i| ≤ 2*E) :
    |pair F G s - pair F G (g*s*g⁻¹)| ≤ 8*E := by
  unfold pair
  rw [← unifK_conj k g (fun π => F π * G (π*(g*s*g⁻¹))),← unifK_sub]
  have h (π : Perm (Fin k)) :
      |F π * G (π*s) - F (g*π*g⁻¹) * G (g*π*g⁻¹*(g*s*g⁻¹))| ≤ 8*E := by
    rw [show g*π*g⁻¹*(g*s*g⁻¹) = g*(π*s)*g⁻¹ by group, abs_sub_comm]
    rw [show F (g*π*g⁻¹) * G (g*(π*s)*g⁻¹) - F π * G (π*s) =
        (F (g*π*g⁻¹)-F π)*G (g*(π*s)*g⁻¹) + F π*(G (g*(π*s)*g⁻¹)-G (π*s)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul (h1 _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (h1 π)))
      (mul_le_mul (hf _) (h2 _) (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  exact abs_le.mpr ⟨(unifK_const k (-(8*E))).symm.le.trans (unifK_mono fun i => (abs_le.mp (h i)).1),
    (unifK_mono fun i => (abs_le.mp (h i)).2).trans (unifK_const k _).le⟩

end
end Mask847

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

open History726 Equiv
variable {F G : KTest k} {E : ℝ} {B : Finset (Fin k)}

lemma sw_congr (x y : Fin m → Fin k) (g : Perm (Fin k))
    (h : ∀ i, g (x i) = x i ∧ g (y i) = y i) : g * sw x y * g⁻¹ = sw x y := by
  unfold sw
  generalize List.finRange m = z
  induction z with
  | nil => simp
  | cons i z ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,mul_swap_eq_swap_mul,(h i).1,(h i).2,
      mul_assoc,mul_assoc,← mul_assoc g,ih]

def forbidden (B : Finset (Fin k)) (x y : Fin m → Fin k) : Finset (Fin k) :=
  (B ∪ univ.image x) ∪ univ.image y

lemma forbidden_card (x y : Fin m → Fin k) :
    (forbidden B x y).card ≤ B.card + 2*m := by
  refine (card_union_le _ _).trans ?_
  have hx : (univ.image x).card ≤ m := card_image_le.trans (by simp)
  have hy : (univ.image y).card ≤ m := card_image_le.trans (by simp)
  have hv := card_union_le B (univ.image x)
  omega

lemma outside {x y : Fin m → Fin k} {a : Fin k}
    (h : a ∉ forbidden B x y) :
    a ∉ B ∧ (∀ i, x i ≠ a) ∧ ∀ i, y i ≠ a := by
  simpa [forbidden,not_or,and_assoc] using h

lemma tail_swap (x y : Fin (m+1) → Fin k) :
    sw x y = sw (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) *
      swap (x (Fin.last m)) (y (Fin.last m)) := by
  unfold sw
  rw [← List.ofFn_eq_map,List.ofFn_succ',List.concat_eq_append,List.prod_append,
    List.prod_singleton,← List.ofFn_eq_map]
  rfl

lemma one_swap {x y : Fin (m+1) → Fin k}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hB : ∀ i, x i ∉ B ∧ y i ∉ B)
    (hf : ∀ i, |F i| ≤ 2) (hg : ∀ i, |G i| ≤ 2)
    (fm : ModSwap B E F) (gm : ModSwap B E G)
    {a b : Fin k} (ha : a ∉ forbidden B x y) (hb : b ∉ forbidden B x y) (hab : a ≠ b) :
    |pair F G (sw x y) - pair F G (sw (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) * swap a b)| ≤
      8*E := by
  let j := Fin.last m
  let g := swap (x j) a * swap (y j) b
  obtain ⟨ha₀,ha₁,ha₂⟩ := outside ha
  obtain ⟨hb₀,hb₁,hb₂⟩ := outside hb
  have h₁ : g (x j) = a := by
    unfold g
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (hxy _ _) (hb₁ _),
      swap_apply_left]
  have h₂ : g (y j) = b := by
    unfold g
    rw [Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (hb₁ _).symm hab.symm]
  have h₃ : g * sw (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) * g⁻¹ =
      sw (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
    apply sw_congr
    intro i
    have hn : i.castSucc ≠ j := Fin.castSucc_ne_last _
    simp only [g,Function.comp_apply,Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (hxy i.castSucc j) (hb₁ _),
      swap_apply_of_ne_of_ne (hx.ne hn) (ha₁ _),
      swap_apply_of_ne_of_ne (hy.ne hn) (hb₂ _),
      swap_apply_of_ne_of_ne (hxy j i.castSucc).symm (ha₂ _)]
    exact ⟨rfl,rfl⟩
  have hc := pair_change hf hg (sw x y) g
    (mod_two fm (hB j).1 (hB j).2 ha₀ hb₀)
    (mod_two gm (hB j).1 (hB j).2 ha₀ hb₀)
  have hw : g * sw x y * g⁻¹ = sw (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) * swap a b := by
    rw [← h₃,tail_swap,← h₁,← h₂,← conjugPair g]
    unfold j
    group
  rwa [hw] at hc

end
end Mask847

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

open History726 Equiv
variable {F G : KTest k} {E : ℝ} {B : Finset (Fin k)}

def pool (g : Fin k → ℝ) := (1/(k:ℝ)) * ∑ i, g i

lemma pool_const (hk : 1 ≤ k) (c : ℝ) : pool (fun _ : Fin k => c) = c := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  unfold pool
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma pool_mono {g f : Fin k → ℝ} (h : ∀ i, f i ≤ g i) : pool f ≤ pool g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

lemma pool_dev (hk : 1 ≤ k) (g : Fin k → ℝ) (c D : ℝ) (hD : 0 ≤ D)
    (h : ∀ a ∉ B, |c - g a| ≤ D) (hu : ∀ a, |c - g a| ≤ 8) :
    |c - pool g| ≤ D + 8*B.card/(k:ℝ) := by
  have he : c - pool g = pool (fun a => c - g a) := by
    have hc := pool_const hk c
    unfold pool at *
    rw [sum_sub_distrib,mul_sub,hc]
  rw [he]
  calc
    _ ≤ pool (fun i => |c - g i|) := by
      unfold pool
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/k)]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ pool (fun i => D + if i ∈ B then 8 else 0) := by
      apply pool_mono
      intro i
      split
      · exact (hu i).trans (le_add_of_nonneg_left hD)
      · rename_i hi
        simpa only [add_zero] using h i hi
    _ = _ := by
      have h₀ := pool_const hk D
      unfold pool at *
      rw [sum_add_distrib,mul_add,h₀,← sum_filter,filter_mem_eq_inter,univ_inter,
        sum_const,nsmul_eq_mul]
      ring

lemma pair_op (F G : KTest k) (s : Perm (Fin k)) :
    pair F (K_op k G) s = pool (fun a => pool (fun b => pair F G (s*swap a b))) := by
  have h : ∀ π, F π * K_op k G (π * s) =
      (1/(k:ℝ)^2)*∑ a, ∑ b, F π * G (π*(s*swap a b)) := by
    intro π
    simp only [K_op,mul_left_comm (F π),mul_sum,mul_assoc]
  unfold pair pool
  simp_rw [h]
  rw [unifK_smul,unifK_sum]
  simp_rw [unifK_sum]
  rw [← mul_sum,← mul_assoc]
  congr 1
  ring

def stepErr (k n r : ℕ) (E : ℝ) :=
  8*E + 8*((r:ℝ)+2*n+1)/k + 8*((r:ℝ)+2*n)/k

lemma one_cost {x y : Fin (m+1) → Fin k}
    (hk : 1 ≤ k) (he : 0 ≤ E)
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hB : ∀ i, x i ∉ B ∧ y i ∉ B)
    (hf : ∀ i, |F i| ≤ 2) (hg : ∀ i, |G i| ≤ 2)
    (fm : ModSwap B E F) (gm : ModSwap B E G) :
    |pair F G (sw x y) - pair F (K_op k G) (sw (x ∘ Fin.castSucc) (y ∘ Fin.castSucc))| ≤
      stepErr k (m+1) B.card E := by
  let W := forbidden B x y
  let S := sw (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
  let g := fun a b => pair F G (S * swap a b)
  let c := pair F G (sw x y)
  have hb (a b) : |c - g a b| ≤ 8 := by
    apply (abs_sub _ _).trans
    exact (add_le_add (pair_bound hf hg _) (pair_bound hf hg _)).trans (by norm_num)
  have hW : (W.card:ℝ) ≤ B.card + 2*((m+1:ℕ):ℝ) := by exact_mod_cast (forbidden_card (B:=B) x y)
  rw [pair_op]
  refine le_trans (pool_dev (B:=W) hk (fun a => pool (g a)) c
    (8*E + 8*((B.card:ℝ)+2*((m+1:ℕ):ℝ)+1)/k) (by positivity) ?_ ?_) ?_
  · intro a ha
    have hwa : ((insert a W).card:ℝ) ≤ (B.card:ℝ) + 2*((m+1:ℕ):ℝ) + 1 :=
      (show ((insert a W).card:ℝ) ≤ (W.card:ℝ) + 1 by exact_mod_cast card_insert_le a W).trans
        (by linarith)
    refine (pool_dev (B:=insert a W) hk (g a) c (8*E) (by positivity) ?_ (hb a)).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwa (by norm_num)) (by positivity)))
    intro b hn
    have hb' := not_or.mp (show ¬ (b=a ∨ b∈W) from mt mem_insert.mpr hn)
    exact one_swap hx hy hxy hB hf hg fm gm ha hb'.2 (Ne.symm hb'.1)
  · intro a
    have hh := pool_dev (B:=∅) hk (g a) c 8 (by norm_num) (fun b _ => hb a b) (hb a)
    simpa using hh
  · exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW (by norm_num)) (by positivity))

end
end Mask847

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}

open History726 Equiv
variable {F G : KTest k} {E : ℝ} {B : Finset (Fin k)}

def swapCost (k m r : ℕ) (E : ℝ) := (m:ℝ)*stepErr k m r E

lemma stepErr_mono {p n : ℕ} (hm : m ≤ n) (hr : p ≤ r) :
    stepErr k m p E ≤ stepErr k n r E := by
  have hu : (p:ℝ) + 2*m ≤ (r:ℝ)+2*n :=
    by exact add_le_add (Nat.cast_le.mpr hr) (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hm) (by norm_num))
  unfold stepErr
  apply add_le_add (add_le_add le_rfl ?_) <;>
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (by positivity)

lemma swapCost_mono {p n : ℕ} (he : 0 ≤ E) (hm : m ≤ n) (hr : p ≤ r) :
    swapCost k m p E ≤ swapCost k n r E :=
  mul_le_mul (Nat.cast_le.mpr hm) (stepErr_mono hm hr)
    (by unfold stepErr; positivity) (by positivity)

lemma pair_iter (hk : 1 ≤ k) (he : 0 ≤ E) {x y : Fin m → Fin k}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hB : ∀ i, x i ∉ B ∧ y i ∉ B)
    (hf : ∀ i, |F i| ≤ 2) (hg : ∀ i, |G i| ≤ 2)
    (fm : ModSwap B E F) (gm : ModSwap B E G) :
    |pair F G (sw x y) - unifK k (fun π => F π * ((K_op k)^[m] G π))| ≤
      swapCost k m B.card E := by
  induction m generalizing G with
  | zero =>
    have h : sw x y = 1 := by simp [sw]
    simp [h,pair,swapCost]
  | succ m ih =>
    have hh := ih (G:=K_op k G) (x:=x ∘ Fin.castSucc) (y:=y ∘ Fin.castSucc)
      (hx.comp (Fin.castSucc_injective m)) (hy.comp (Fin.castSucc_injective m))
      (fun i j => hxy _ _) (fun i => hB _) (K_op_abs_le k G (by norm_num) hg) (mod_op gm he)
    simp only [Function.iterate_succ_apply]
    apply (abs_sub_le _ _ _).trans
    refine (add_le_add (one_cost hk he hx hy hxy hB hf hg fm gm) hh).trans ?_
    unfold swapCost
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (stepErr_mono (Nat.le_succ m) le_rfl)
      (by positivity)) le_rfl

lemma pair_left (F G : KTest k) (s c : Perm (Fin k)) :
    pair (fun i => F (c*i)) (fun i => G (c*i)) s = pair F G s := by
  unfold pair
  simpa only [mul_assoc] using unifK_mul_left k c (fun i => F i * G (i*s))

lemma op_left (F : KTest k) (c : Perm (Fin k)) (m : ℕ) :
    (K_op k)^[m] (fun i => F (c*i)) = fun i => ((K_op k)^[m] F (c*i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    funext π
    simp only [K_op,mul_assoc]

lemma pair_iter_left (hk : 1 ≤ k) (he : 0 ≤ E) {x y : Fin m → Fin k}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (hB : ∀ i, x i ∉ B ∧ y i ∉ B) (hf : ∀ i, |F i| ≤ 2)
    (c : Perm (Fin k)) (fm : ModSwap B E (fun i => F (c*i))) :
    |pair F F (sw x y) - unifK k (fun π => F π * ((K_op k)^[m] F π))| ≤
      swapCost k m B.card E := by
  have h := pair_iter hk he hx hy hxy hB (fun i => hf _) (fun i => hf _) fm fm
  rw [pair_left, op_left,unifK_mul_left k c (fun i => F i * ((K_op k)^[m] F i))] at h
  exact h

end
end Mask847
