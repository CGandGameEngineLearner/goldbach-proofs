import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z40Transpose

section PartUniformTest
noncomputable section
namespace Shape
open Finset Quarter
open scoped Classical

def Checked (C : ℝ) (M : ℕ) (P : PS) := ∀ b : Bool, ∀ m : ℕ, 1 ≤ m →
    ‖probePS M P (screen b m)‖ ≤ C*(m:ℝ)^thetaB

variable {p M : ℕ} {P Q : PS} {C : ℝ}
lemma Checked.congr (h : Checked C M P) (he : Same M Q P) : Checked C M Q := by
  intro b m hm;rw [he.read];exact h b m hm

lemma Batch.check_one (a : Batch) (h : Accurate scaleB P) (M : ℕ)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) (b : Bool) (n : ℕ) :
    High a.q (2/safety * summand n) (fun ω =>
      ‖probePS M (a.randomP ω * P) (screen b (n+1))‖ ≤ finalCost p * ((n+1:ℕ):ℝ)^thetaB) :=
  ((a.probe_high h M (screen_reads b (Nat.succ_pos n)) (screenS_nonneg (Nat.succ_pos n)) hp
    (stake_pos p (n+1))).weaken (stake_tail hp hc n)).map
      fun _ he => he.trans (stake_upper p (Nat.succ_pos n))

lemma Batch.check_all (a : Batch) (h : Accurate scaleB P) (M : ℕ)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) :
    High a.q (1/10) (fun ω => Checked (finalCost p) M (a.randomP ω * P)) := by
  have hu (b : Bool) := high_all a.prob (summand_sum.hasSum.mul_left (2/safety))
    (a.check_one h M hp hc b)
  refine ((hu true).both (hu false)).weaken ?_ |>.map ?_
  · change (2/safety*riskSum + 2/safety*riskSum) ≤ 1/10
    have hs := safety_pos
    field_simp
    unfold safety
    linarith [riskSum_pos]
  · intro ω hh b m hm
    rcases m with _|n
    · omega
    cases b
    · exact hh.2 n
    · exact hh.1 n

theorem Plan.harvest_high (a : Plan) (hRH : RiemannHypothesis) (B : ℕ) (hM : 2 ≤ M)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) :
    High (a.batch B M).q (1/10) (fun ω => Checked (finalCost p) M (a.harvest B M ω)) :=
  ((a.batch B M).check_all (a.seed_count hRH B M) M hp hc).map
    fun ω hh => hh.congr (a.harvest_same hRH B hM ω)

end Shape
end
end PartUniformTest

section PartCollisions
noncomputable section
namespace Shape
open Finset BH04
open scoped Classical

lemma bit_prod {E : Type} [Fintype E] (q : E → ℝ) (s : Finset E) :
    probE q (fun ω => ∏ i ∈ s, bit (ω i)) = ∏ i ∈ s, q i := by
  have he (ω : E → Bool) : (∏ i ∈ s, bit (ω i)) =
      ∏ i, if i ∈ s then bit (ω i) else 1 := by
    rw [←prod_filter];congr 1;ext;simp
  simp_rw [he]
  rw [probE_prod_indep q (fun i b => if i ∈ s then bit b else 1)]
  conv_rhs => rw [←show univ.filter (· ∈ s) = s by ext;simp,prod_filter]
  exact prod_congr rfl fun i _ => by by_cases h : i ∈ s <;> simp [h,bit]

lemma bit_expect {E : Type} [Fintype E] (q : E → ℝ) (i : E) :
    probE q (fun ω => bit (ω i)) = q i := by simpa using bit_prod q {i}
lemma bit_pair {E : Type} [Fintype E] (q : E → ℝ) {i j : E} (h : i ≠ j) :
    probE q (fun ω => bit (ω i)*bit (ω j)) = q i * q j := by
  simpa only [prod_pair h] using bit_prod q {i,j}

namespace Batch
variable (a : Batch)
def Unique (ω : a.key → Bool) := ∀ i j, ω i = true → ω j = true → a.n i = a.n j → i = j
def Avoid (s : Finset ℕ) (ω : a.key → Bool) := ∀ i, ω i = true → a.n i ∉ s
def load (ω : a.key → Bool) := ∑ i, shadow (a.n i)*bit (ω i)

lemma one_conflict (i j : a.key) :
    High a.q (a.q i * (if a.n j = a.n i then a.q j else 0))
      (fun ω => ω i = true → ω j = true → a.n i = a.n j → i = j) := by
  by_cases h : i = j
  · exact high_true a.prob (by rw [h,ite_eq_left rfl];exact mul_nonneg (a.prob j).1 (a.prob j).1)
      fun _ _ _ _ => h
  by_cases hn : a.n j = a.n i
  · rw [ite_eq_left hn]
    refine ⟨a.prob,le_trans (probE_mono a.prob ?_) (bit_pair a.q h).le⟩
    intro ω;cases ω i <;> cases ω j <;> simp [h,hn,bit]
  rw [ite_eq_right hn,mul_zero]
  exact high_true a.prob le_rfl fun _ _ _ he => (hn he.symm).elim

lemma conflict (i : a.key) :
    High a.q (a.q i * light (a.n i))
      (fun ω => ∀ j, ω i = true → ω j = true → a.n i = a.n j → i = j) := by
  have he := high_sum a.prob (s:=univ) fun j _ => a.one_conflict i j
  simp only [mem_univ,forall_true_left,←mul_sum] at he
  exact he.weaken (mul_le_mul_of_nonneg_left ((a.rare _).trans (shadow_le _)) (a.prob i).1)

lemma unique_high : High a.q dust a.Unique := by
  have he := high_sum a.prob (s:=univ) fun i _ => a.conflict i
  simp only [mem_univ,forall_true_left] at he
  exact he.weaken a.affordable

lemma avoid_one (n : ℕ) (i : a.key) :
    High a.q (if a.n i = n then a.q i else 0) (fun ω => ω i = true → a.n i ≠ n) := by
  by_cases h : a.n i = n
  · rw [ite_eq_left h]
    refine ⟨a.prob,(probE_mono a.prob ?_).trans_eq (bit_expect a.q i)⟩
    intro ω;cases ω i <;> simp [h,bit]
  rw [ite_eq_right h];exact high_true a.prob le_rfl (fun _ _ => h)
lemma avoid_each (n : ℕ) :
    High a.q (shadow n) (fun ω => ∀ i, ω i = true → a.n i ≠ n) := by
  have he := high_sum a.prob (s:=univ) fun i _ => a.avoid_one n i
  simpa only [mem_univ,forall_true_left] using he.weaken (a.rare n)
lemma avoid_high (s : Finset ℕ) : High a.q (∑ n ∈ s, shadow n) (a.Avoid s) :=
  (high_sum a.prob (s:=s) fun n _ => a.avoid_each n).map
    fun _ h i hi hj => h (a.n i) hj i hi rfl

lemma load_nn (ω : a.key → Bool) : 0 ≤ a.load ω :=
  sum_nonneg fun _ _ => mul_nonneg (shadow_pos _).le (bit_nonneg _)
lemma load_expect : probE a.q a.load ≤ dust := by
  unfold load
  rw [probE_sum _ _ (fun i ω => shadow (a.n i)*bit (ω i))]
  apply le_trans _ a.affordable
  refine sum_le_sum fun i _ => ?_
  rw [probE_const_mul,bit_expect,mul_comm]
  exact mul_le_mul_of_nonneg_left (shadow_le _) (a.prob i).1
lemma load_high : High a.q (100*dust) (fun ω => a.load ω ≤ 1/100) := by
  refine ⟨a.prob,?_⟩
  have hm := probE_markov a.prob a.load_nn (by norm_num : (0:ℝ) < 1/100)
  apply (probE_mono a.prob ?_).trans (hm.trans ?_)
  · intro ω;split
    · rename_i h;rw [ite_eq_left (le_of_not_ge h)]
    · split <;> norm_num
  · linarith [a.load_expect]
end Batch
end Shape
end
end PartCollisions

section PartStock
noncomputable section
namespace Shape
open Quarter Finset
open scoped Classical

def eligible (n : ℕ) := 10 ≤ n ∧ ¬4 ∣ n
lemma prime_two_free {p : ℕ} (h : p.Prime) (hp : 3 ≤ p) : ¬ 2 ∣ p := by
  intro hh
  rcases h.eq_one_or_self_of_dvd 2 hh with hh|hh <;> omega
lemma venue_ok {n : ℕ} (hn : 10 ≤ n) (h : venue n) : eligible n := by
  refine ⟨hn,?_⟩
  rcases h with h|⟨p,hp,rfl⟩
  · exact fun he => prime_two_free h (by omega) (dvd_trans (by decide : 2 ∣ 4) he)
  rintro ⟨j,hj⟩
  exact prime_two_free hp (by omega) ⟨j,by omega⟩

def voted {E : Type} [Fintype E] (ω : E → Bool) := univ.filter fun e => ω e = true
def marks {K : ℕ} (ω : Pick K) := (voted ω).image (mBlk K)

variable {K k : ℕ} {ω : Pick K}
lemma m_eligible (hK : minK ≤ (K:ℝ)) (e : BlkIdx K) : eligible (mBlk K e) := by
  have hn : 10 ≤ mBlk K e := le_trans (by decide : 10 ≤ 100) ((N_ge hK).trans (m_range e).1)
  cases e with
  | inr p => exact venue_ok hn (.inl (prime_inr p))
  | inl p =>
    refine ⟨hn,fun he => ?_⟩
    have hh := dvd_trans (by decide : 2 ∣ 4) he
    rw [mBlk,three,Nat.prime_two.dvd_mul] at hh
    exact prime_two_free (mark_prime (K:=K) (.inl p)) (by
      have ht := (N_ge hK).trans (mark_lo (K:=K) (.inl p));omega)
      (hh.resolve_left (by decide))

lemma Stage.mark_ok (h : Stage k ω) {n : ℕ} (hn : n ∈ marks ω) : eligible n := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hn;exact m_eligible h.hK e

lemma Stage.limits (h : Stage k ω) {n : ℕ} (hn : n ∈ marks ω) :
    (tick K:ℝ) ≤ Real.log n ∧ Real.log n ≤ (tick K:ℝ)+5 := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hn
  have hh : Real.log (mBlk K e) ≤ blockL K+3 := (horizon h.hK e).2
  exact ⟨(h.placed e).left,by linarith [h.toScale.bounds.2]⟩

lemma Stage.mark_cost (h : Stage k ω) : ∑ n ∈ marks ω, shadow n ≤ rent (tick K) := by
  rw [marks,sum_image (blk_basic_bounds h.hK).2.2.injOn]
  have ht : ∑ e ∈ voted ω, (1:ℝ) ≤ 4*K := by
    rw [voted,sum_filter];exact h.total
  have hf : ∀ e ∈ voted ω, shadow (mBlk K e) ≤ (1:ℝ)*Real.exp (-0.60*tick K) := by
    intro e _
    rw [shadow,one_mul,Real.exp_le_exp]
    linarith [(h.placed e).left]
  apply (sum_le_sum hf).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans
  have hc : 4 ≤ Real.exp (0.01*tick K) :=
    (by linarith [h.toScale.huge] : 4 ≤ 0.01*(tick K:ℝ)+1).trans (Real.add_one_le_exp _)
  rw [h.toScale.kexp,mul_assoc,←Real.exp_add]
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
  rw [←Real.exp_add,rent,Real.exp_le_exp,fat];linarith [h.toScale.bounds.2,h.toScale.huge]

namespace Plan
variable (a : Plan)
def stock (B : ℕ) := (range B).biUnion fun k => marks (a.block k).ω
lemma mem_stock {n B : ℕ} : n ∈ a.stock B ↔ ∃ k < B, n ∈ marks (a.block k).ω := by
  simp [stock]
lemma stock_ok {n B : ℕ} (hn : n ∈ a.stock B) : eligible n := by
  obtain ⟨k,_,he⟩ := (a.mem_stock).mp hn
  exact (a.block k).h.mark_ok he
lemma separate {i j : ℕ} (hi : i < j) : Disjoint (marks (a.block i).ω) (marks (a.block j).ω) := by
  rw [disjoint_left]
  intro n hn hn'
  have h : ((a.block i).d:ℝ) + 12 ≤ (a.block j).d := by exact_mod_cast a.gap hi
  unfold Block.d at h
  linarith [((a.block i).h.limits hn).2,((a.block j).h.limits hn').1]
lemma stock_disj (B : ℕ) :
    (↑(range B) : Set ℕ).PairwiseDisjoint (fun k => marks (a.block k).ω) := by
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with hu|hu
  · exact a.separate hu
  · exact (a.separate hu).symm
lemma stock_cost (B : ℕ) : ∑ n ∈ a.stock B, shadow n ≤ dust := by
  rw [stock,sum_biUnion (a.stock_disj B)]
  exact (sum_le_sum fun k _ => (a.block k).h.mark_cost).trans
    ((a.rent_sum B).trans (by linarith [dust_pos]))
end Plan
end Shape
end
end PartStock

section PartHarvest
noncomputable section
namespace Shape
open Finset
open scoped Classical

namespace Batch
variable (a : Batch) {ω : a.key → Bool}
def extra (ω : a.key → Bool) := (voted ω).image a.n
lemma extra_ok {n : ℕ} (hn : n ∈ a.extra ω) : eligible n := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  exact Shape.venue_ok (a.placed i).start (a.venue_ok i)
lemma inj_voted (hu : a.Unique ω) : Set.InjOn a.n (voted ω) :=
  fun i hi j hj => hu i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
lemma extra_cost (hu : a.Unique ω) : ∑ n ∈ a.extra ω, shadow n = a.load ω := by
  rw [extra,sum_image (a.inj_voted hu),voted,sum_filter,load]
  exact sum_congr rfl fun i _ => by cases h : ω i <;> simp [bit,h]
lemma extra_disj {s : Finset ℕ} (ha : a.Avoid s ω) : Disjoint s (a.extra ω) := by
  rw [disjoint_left]
  intro n hn he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact ha _ (mem_filter.mp hi).2 hn
end Batch

variable {B M p : ℕ}

structure Draw (a : Plan) (p B M : ℕ) (ω : (a.batch B M).key → Bool) : Prop where
  checked : Checked (finalCost p) M (a.harvest B M ω)
  unique : (a.batch B M).Unique ω
  avoid : (a.batch B M).Avoid (a.stock B) ω
  light : (a.batch B M).load ω ≤ 1/100

namespace Plan
variable (a : Plan) {ω : (a.batch B M).key → Bool}
theorem draw_exists (hRH : RiemannHypothesis) (B : ℕ) (hM : 2 ≤ M)
    (hp : 1 ≤ p) (hc : 1 ≤ (p:ℝ)*chip) :
    ∃ ω, Draw a p B M ω := by
  have ha := ((a.batch B M).avoid_high (a.stock B)).weaken (a.stock_cost B)
  have hh := (((a.harvest_high hRH B hM hp hc).both (a.batch B M).unique_high).both ha).both
    (a.batch B M).load_high
  obtain ⟨ω,⟨⟨ht,hu⟩,hv⟩,hw⟩ := hh.exists (by norm_num [dust])
  exact ⟨ω,ht,hu,hv,hw⟩

def chosen (B M : ℕ) (ω : (a.batch B M).key → Bool) := a.stock B ∪ (a.batch B M).extra ω
lemma chosen_ok {n : ℕ} (hn : n ∈ a.chosen B M ω) : eligible n :=
  (mem_union.mp hn).elim (a.stock_ok) ((a.batch B M).extra_ok)
lemma add_stock : a.stock B ⊆ a.chosen B M ω := subset_union_left
lemma chosen_cost (h : Draw a p B M ω) :
    (∑ n ∈ a.chosen B M ω, shadow n) ≤ 1/50 := by
  rw [chosen,sum_union ((a.batch B M).extra_disj h.avoid),(a.batch B M).extra_cost h.unique]
  linarith [h.light,a.stock_cost B,show dust ≤ 1/100 by norm_num [dust]]
end Plan
end Shape
end
end PartHarvest
