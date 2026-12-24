import Conjectures.Goldbach.DswStepGammaProgression.Canonical

/- Canonical branch composition and equivariance. -/
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric Equiv
open scoped Classical Topology
noncomputable section
namespace GpFruit.Raw.Canonical
variable {p t n m : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {a : J → ℕ} {M : Finset B} {x y : Index B J} {j : J}
theorem no_carry (ht : permits p t a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (j : J) (y : Index B J) :
    entry c t M (up a j) y (raiseX (some j) x) =
      entry c t M a y (raiseX none x) := by
  rw [entry_eq c (ht.up j) (hx.raised _),entry_eq c ht (hx.raised _),raise_none]
  simp only [core,normFac,mass,raw,slice,advances_up]
  rfl

theorem carry_zero (ht : permits p (t+1) a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (y : Index B J) :
    entry c t M a y (raiseX none x) = entry c (t+1) M a y x := by
  rw [entry_eq c ht.lower (hx.raised _),entry_eq c ht hx,raise_none]

theorem carry_hit (ht : permits p (t+1) a) (c : B → Option J → Bar p)
    (hx : valid (t+1) M x) (hj : a j = p-1) (y : Index B J) :
    entry c t M (reset a j) (raiseX (some j) y) (raiseX (some j) x) =
      entry c (t+1) M a y x := by
  rw [entry_eq c (ht.reset hj) (hx.raised _),entry_eq c ht hx]
  have hp := (Fact.out : p.Prime).pos
  simp only [core,normFac,mass,raw,slice,advances_reset p a _ _ _ _ hj hp]
  rfl

theorem carry_miss (c : B → Option J → Bar p)
    (hy : ¬ ∃ z, raiseX (some j) z = y) (a : J → ℕ)
    (t : ℕ) (M : Finset B) (x : Index B J) :
    entry c t M (reset a j) y (raiseX (some j) x) = 0 := by
  have h : slice c (reset a j) y (raiseX (some j) x) = 0 := by
    funext k
    exact ite_eq_right fun hk => hy hk.raise_range
  simp [entry,raw,h]

theorem chain_up (ht : permits p t a)
    (c : B → Option J → Bar p) (j : J) (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator c t M (up a j) (along p (raiseX (some j)) v) = operator c t M a v := by
  refine on_lives (U:=(operator c t M (up a j)).comp (along p (raiseX (some j))))
    (V:=operator c t M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  rw [ContinuousLinearMap.comp_apply,along_basis,op_basis,op_basis]
  simpa only [raise_none] using no_carry ht c hx j y

theorem chain_zero (ht : permits p (t+1) a)
    (c : B → Option J → Bar p) (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator c t M a v = operator c (t+1) M a v := by
  refine on_lives (U:=operator c t M a) (V:=operator c (t+1) M a) ?_ v hv
  intro x hx
  apply WeightedC0.ext
  intro y
  rw [op_basis,op_basis]
  simpa only [raise_none] using carry_zero ht c hx y

set_option maxHeartbeats 1200000 in
theorem chain_hit (ht : permits p (t+1) a)
    (c : B → Option J → Bar p) (hj : a j = p-1)
    (v : Space p (Index B J)) (hv : lives (t+1) M v) :
    operator c t M (reset a j) (along p (raiseX (some j)) v) =
      along p (raiseX (some j)) (operator c (t+1) M a v) := by
  let E : Op p (Index B J) := along p (raiseX (some j))
  let F := operator c t M (reset a j)
  let G := operator c (t+1) M a
  have he (x : Index B J) (hx : valid (t+1) M x) :
      (F.comp E) (basis p x) = (E.comp G) (basis p x) := by
    apply WeightedC0.ext
    intro y
    simp only [F,E,G,ContinuousLinearMap.comp_apply,along_basis,op_basis]
    by_cases h : ∃ z, raiseX (some j) z = y
    · obtain ⟨z,rfl⟩ := h
      rw [along_coord (raise_injective _),op_basis,carry_hit ht c hx hj]
    rw [along_miss _ h,carry_miss _ h]
  have hh := on_lives (U:=F.comp E) (V:=E.comp G) he v hv
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply] at hh
  exact hh

variable {c c' c'' : B → Option J → Bar p} {a' : J → ℕ}
variable {U V : Family p B J} {π τ : Perm J} {Q Q' : ℕ}

structure Branch (c c' : B → Option J → Bar p) (t : ℕ) (π : Perm J)
    (Q : ℕ) (a : J → ℕ) (U : Family p B J) : Prop where
  norm : ∀ M, ‖U M‖ ≤ 1
  stable : ∀ M v, lives t M v → lives t M (U M v)
  y : ∀ M i, i ∈ M → ∀ v, lives t M v →
    U (M.erase i) (Dy c i v) = Dy c' i (U M v)
  x : ∀ M j v, lives t M v →
    U M (Dx c j v) = (Q:ℂ_[p]) • Dx c' (π j) (U M v) + (a j:ℂ_[p]) • U M v

lemma Branch.comp (h₁ : Branch c c' t π Q a U) (h₂ : Branch c' c'' t τ Q' a' V) :
    Branch c c'' t (τ * π) (Q * Q') (fun j => a j + Q * a' (π j))
      (fun M => (V M).comp (U M)) := by
  refine ⟨fun M => ?_,fun M v hv => h₂.stable _ _ (h₁.stable _ _ hv),?_,?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (h₂.norm _) (norm_nonneg _) (h₁.norm _))
  · intro M i hi v hv
    simp only [ContinuousLinearMap.comp_apply,h₁.y M i hi v hv,h₂.y M i hi _ (h₁.stable M v hv)]
  intro M j v hv
  simp only [ContinuousLinearMap.comp_apply,h₁.x M j v hv,map_add,map_smul,
    h₂.x M (π j) _ (h₁.stable M v hv),Perm.mul_apply,Nat.cast_mul,Nat.cast_add]
  module

lemma then_branch (h₁ : Active t U) (h₂ : Branch c' c'' t τ Q' a' V) :
    Active t (fun M => (V M).comp (U M)) := by
  refine ⟨fun M => (h₁.nuclear M).comp_left _,fun M v => h₂.stable _ _ (h₁.range _ _),?_⟩
  intro M x hx
  simp only [ContinuousLinearMap.comp_apply,h₁.input _ _ hx,map_zero]

lemma step_branch (c : B → Option J → Bar p)
    (ha : ∀ j, a j < p) (ht : permits p t a) :
    Branch c (powerUp c) t 1 p a (fun M => operator c t M a) :=
  ⟨fun _ => norm_operator _ _ _ _,fun _ _ _ => op_lives _ _ _ _ _,
    fun _ _ hi _ hv => chain_Y ha ht c hi _ hv,
    fun _ j _ hv => chain_X ha ht c j _ hv⟩

lemma step_active (c : B → Option J → Bar p) (t : ℕ) (a : J → ℕ) :
    Active t (fun M => operator c t M a) := by
  refine ⟨fun M => nuclear c t M a,fun M => op_lives c t M a,?_⟩
  intro M x hx
  apply WeightedC0.ext
  intro y
  simp only [op_basis,entry,hx,and_false,ite_false,WeightedC0.zero_apply]


lemma close_flux (h : Twist π c c') (i : B) (j : Option J) (v : Space p (Index B J)) :
    close p π (flux c i j v) = flux c' i (Option.map π j) (close p π v) := by
  have hh : SemiconjBy (close p π) (along p (shift i j))
      (along p (shift i (Option.map π j))) := by
    apply eq_points
    intro x
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,along_basis,close_basis,
      close_basis,along_basis,roll_shift]
  apply WeightedC0.ext
  intro y
  have ha := flux_sum c i j v (close p π) y
  have hb := flux_sum c' i (Option.map π j) (close p π v) 1 y
  refine tendsto_nhds_unique (ha.congr' ?_) hb
  refine Eventually.of_forall fun n => sum_congr rfl fun r _ => ?_
  rw [jumpMap,jumpMap,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    map_smul,h,one_apply_eq_self]
  have he := DFunLike.congr_fun ((hh.pow_right (p^r)).eq) v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply] at he
  rw [he]

lemma close_Y (h : Twist π c c') (i : B) (v : Space p (Index B J)) :
    close p π (Dy c i v) = Dy c' i (close p π v) := by
  let e := Equiv.optionCongr π
  simp only [Dy,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,map_add,map_sum]
  rw [← Equiv.sum_comp e (fun j => flux c' i j (close p π v))]
  congr 1
  · apply WeightedC0.ext
    intro x
    rw [close_val,diag_at,diag_at,close_val]
    rfl
  refine sum_congr rfl fun j _ => ?_
  rw [close_flux h,show e j = Option.map π j by cases j <;> rfl]

lemma close_X (h : Twist π c c') (j : J) (v : Space p (Index B J)) :
    close p π (Dx c j v) = Dx c' (π j) (close p π v) := by
  simp only [Dx,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,map_add,map_sum,
    close_flux h,Option.map_some]
  congr 1
  apply WeightedC0.ext
  intro x
  rw [close_val,diag_at,diag_at,close_val]
  rfl

theorem close_branch (h : Twist π c c') (t : ℕ) :
    Branch c c' t π 1 (fun _ => 0) (fun _ => close p π) := by
  refine ⟨fun _ => WeightedC0.norm_mkCLM_le _ _ _ _,?_,?_,?_⟩
  · intro M v hv x hx
    rw [close_val]
    exact hv _ (mt (roll_valid π x).mp hx)
  · exact fun M i _ v _ => close_Y h i v
  intro M j v _
  rw [close_X h,Nat.cast_one,Nat.cast_zero,one_smul,zero_smul,add_zero]

def walk (c : B → Option J → Bar p) (t : ℕ) (f : ℕ → J → ℕ) (n : ℕ) :
    Family p B J :=
  fun M => Word.compose (fun k => operator (evolve c k) t M (f k)) n

lemma walk_succ (c : B → Option J → Bar p) (t : ℕ) (f : ℕ → J → ℕ) (n : ℕ) :
    walk c t f (n+1) = fun M =>
      (operator (evolve c n) t M (f n)).comp (walk c t f n M) := rfl

theorem walk_branch (c : B → Option J → Bar p)
    {f : ℕ → J → ℕ} (hf : ∀ k < n, (∀ j, f k j < p) ∧ permits p t (f k)) :
    Branch c (evolve c n) t 1 (p^n) (Word.carrySum p n f) (walk c t f n) := by
  induction n with
  | zero =>
    have he : evolve c 0 = c := by funext i j; simp [evolve]
    rw [he]
    refine ⟨fun M => ContinuousLinearMap.norm_id_le,fun _ _ hv => hv,
      fun _ _ _ _ _ => rfl,?_⟩
    intro M j v _
    simp [Word.carrySum,walk,Word.compose]
  | succ n ih =>
    have h := (ih (fun k hk => hf k (by omega))).comp
      (step_branch (evolve c n) (hf n (Nat.lt_succ_self n)).1 (hf n (Nat.lt_succ_self n)).2)
    rw [evolve_succ,one_mul,← pow_succ] at h
    rw [Word.carrySum_succ,walk_succ]
    exact h

lemma walk_active (c : B → Option J → Bar p)
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) : Active t (walk c t f n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [walk_succ]
    refine ⟨fun M => (nuclear _ _ _ _).comp_right _,fun M v => op_lives _ _ _ _ _,?_⟩
    intro M x hx
    have hh (r : ℕ) : walk c t f (r+1) M (basis p x) = 0 := by
      induction r with
      | zero =>
        rw [walk_succ,ContinuousLinearMap.comp_apply]
        exact (step_active (evolve c 0) t (f 0)).input M x hx
      | succ r ih =>
        rw [walk_succ,ContinuousLinearMap.comp_apply,ih,map_zero]
    exact hh n

def cycle (π : Perm J) (c : B → Option J → Bar p) (t : ℕ)
    (f : ℕ → J → ℕ) (n : ℕ) : Family p B J :=
  fun M => (close p π).comp (walk c t f n M)

theorem cycle_branch (h : Twist π (evolve c n) c)
    {f : ℕ → J → ℕ} (hf : ∀ k < n, (∀ j, f k j < p) ∧ permits p t (f k)) :
    Branch c c t π (p^n) (Word.carrySum p n f) (cycle π c t f n) := by
  have hh := (walk_branch c hf).comp (close_branch h t)
  simp only [mul_one,Nat.mul_zero,Nat.add_zero] at hh
  exact hh

theorem cycle_active (h : Twist π (evolve c n) c)
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) :
    Active t (cycle π c t f n) :=
  then_branch (walk_active c f t hn) (close_branch h t)
lemma term_rep (h : Twist π c c') (k : Digit B J) :
    term c' (repDigit π k) = term c k := by
  unfold term
  refine prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp (optionCongr π) (fun j =>
    thCoeff p (repDigit π k (i,j)) * teichLift p (c' i j) ^ repDigit π k (i,j))]
  apply prod_congr rfl
  intro j _
  rw [rep_val,show optionCongr π j = Option.map π j by cases j <;> rfl,h]

lemma raw_rep (h : Twist π c c') (ha : ∀ j, a' (π j) = a j) (x y : Index B J) :
    raw c' a' ((roll π).symm y) ((roll π).symm x) = raw c a y x := by
  unfold raw
  rw [← (repDigit π).tsum_eq (slice c' a' ((roll π).symm y) ((roll π).symm x))]
  apply tsum_congr
  intro k
  simp only [slice,advances_rep ha,term_rep h]

lemma entry_rep (h : Twist π c c') (ha : ∀ j, a' (π j) = a j) (t : ℕ)
    (M : Finset B) (x y : Index B J) :
    entry c' t M a' ((roll π).symm y) ((roll π).symm x) = entry c t M a y x := by
  have hv (z : Index B J) : valid t M ((roll π).symm z) ↔ valid t M z := roll_valid π.symm z
  rw [entry,entry,hv,hv,raw_rep h ha]
  rfl

theorem close_operator (h : Twist π c c') (ha : ∀ j, a' (π j) = a j)
    (t : ℕ) (M : Finset B) (v : Space p (Index B J)) :
    close p π (operator c t M a v) = operator c' t M a' (close p π v) := by
  have he : (close p π).comp (operator c t M a) =
      (operator c' t M a').comp (close p π) := by
    apply eq_points
    intro x
    apply WeightedC0.ext
    intro y
    obtain ⟨z,rfl⟩ := (roll π).symm.surjective y
    change close p π (operator c t M a (basis p x)) ((roll π).symm z) =
      operator c' t M a' (close p π (basis p x)) ((roll π).symm z)
    rw [close_val,close_basis,apply_symm_apply,op_basis,op_basis,entry_rep h ha]
  exact DFunLike.congr_fun he v

lemma walk_congr (c : B → Option J → Bar p) (t : ℕ)
    {f g : ℕ → J → ℕ} (hf : ∀ i < n, f i = g i) :
    walk c t f n = walk c t g n := by
  have he {S : Type} (u v : ℕ → Word.Op p S) (r : ℕ) (h : ∀ i < r, u i = v i) :
      Word.compose u r = Word.compose v r := by
    induction r with
    | zero => rw [Word.compose,Word.compose]
    | succ r ih =>
      rw [Word.compose,Word.compose,h r (Nat.lt_succ_self r),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
  funext M
  unfold walk
  refine he _ _ _ ?_
  intro i hi
  exact congrArg (operator (evolve c i) t M) (hf i hi)

theorem walk_add (h : Twist π (evolve c n) c') (t : ℕ)
    {f g r : ℕ → J → ℕ} (hf : ∀ i < n, f i = g i)
    (hr : ∀ i < m, ∀ j, f (n+i) j = r i (π j)) (M : Finset B) (v : Space p (Index B J)) :
    close p π (walk c t f (n+m) M v) =
      walk c' t r m M (close p π (walk c t g n M v)) := by
  induction m with
  | zero =>
    rw [Nat.add_zero,walk_congr c t hf]
    rfl
  | succ m ih =>
    rw [← Nat.add_assoc,walk_succ,walk_succ,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,close_operator (h.after m)
        (a':=r m) (fun j => (hr m (by omega) j).symm),ih (fun i hi => hr i (by omega))]

theorem cycle_add (h : Twist π (evolve c n) c') (τ : Perm J) (t : ℕ)
    (z : J → Fin (p^n)) (d : J → Fin (p^m)) :
    cycle (τ*π) c t (Word.digit p (Digits.append p π z d)) (n+m) =
      fun M => (cycle τ c' t (Word.digit p d) m M).comp
        (cycle π c t (Word.digit p z) n M) := by
  funext M
  apply ContinuousLinearMap.ext
  intro v
  simp only [cycle,ContinuousLinearMap.comp_apply,close_mul]
  rw [walk_add h t (g:=Word.digit p z) (r:=Word.digit p d) (m:=m)
    (fun i hi => Digits.first_digit π z d hi) (fun i _ j => Digits.last_digit π z d i j)]

theorem cycle_digits (h : Twist π (evolve c n) c')
    {z : J → Fin (p^n)} {I : Finset J} (hz : Word.Layer (p^n) I (Grid.digits z)) :
    Branch c c' I.card π (p^n) (Grid.digits z) (cycle π c I.card (Word.digit p z) n) := by
  have he := (walk_branch c (Digits.read_digit hz)).comp (close_branch h I.card)
  simp only [mul_one,Nat.mul_zero,Nat.add_zero,Word.digit_sum] at he
  exact he

theorem cycle_active' (h : Twist π (evolve c n) c')
    (f : ℕ → J → ℕ) (t : ℕ) (hn : 0 < n) :
    Active t (cycle π c t f n) :=
  then_branch (walk_active c f t hn) (close_branch h t)

end GpFruit.Raw.Canonical
end
