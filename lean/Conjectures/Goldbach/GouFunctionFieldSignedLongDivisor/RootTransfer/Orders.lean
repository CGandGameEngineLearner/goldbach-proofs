import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.Truncation
import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.Compat.SymmetricPowers

/-!
# Coefficient and matrix estimates for finite shifts

At fixed parameters, all translated entries are integral. Bounds are
uniform in the dimension because the norm of a sum is at most the largest
norm of a summand.
-/

noncomputable section
open scoped Classical BigOperators Kronecker Topology
open MvPolynomial Finset Filter TgfqtShortProof Dwork

namespace TgfqtShortProof.orderBound

variable {p : ℕ} [Fact p.Prime] {u v : ℝ} {x y : ℂ_[p]}

theorem add (hx : orderBound x u) (hy : orderBound y u) : orderBound (x+y) u :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem neg (hx : orderBound x u) : orderBound (-x) u := by
  unfold orderBound
  rw [norm_neg]
  exact hx

theorem sub (hx : orderBound x u) (hy : orderBound y u) : orderBound (x-y) u := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem prod {I : Type} {f : I → ℂ_[p]} {t : I → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, orderBound (f i) (t i)) :
    orderBound (∏ i ∈ s, f i) (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (orderBound.one (p:=p))
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    exact (h _ (mem_insert_self _ _)).mul (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem pow (hx : orderBound x u) (k : ℕ) : orderBound (x^k) (k*u) := by
  induction k with
  | zero => simpa using (orderBound.one (p:=p))
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hx

theorem vanishes {f : ℕ → ℂ_[p]} (h : ∀ r : ℕ, ∀ᶠ N in atTop, orderBound (f N) r) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (p:ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ (prime_real_lower p))
  obtain ⟨r,hr⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  filter_upwards [h r] with N hN
  rw [dist_zero_right]
  apply lt_of_le_of_lt hN
  rw [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast,← inv_pow]
  exact hr

end TgfqtShortProof.orderBound

namespace RootTransfer

variable {σ I : Type} {p N : ℕ} [Fact p.Prime] {u v : ℝ}

abbrev Pol (σ : Type) (p : ℕ) [Fact p.Prime] := MvPolynomial σ ℂ_[p]

def level (P : Pol σ p) (u : ℝ) := ∀ d, orderBound (P.coeff d) u

namespace level

variable {P Q : Pol σ p}

theorem weaken (h : level P u) (hle : v ≤ u) : level P v := fun d => (h d).mono hle

theorem zero (u : ℝ) : level (0 : Pol σ p) u := by
  intro d
  exact orderBound.zero _

theorem const {a : ℂ_[p]} (h : orderBound a u) : level (C a : Pol σ p) u := by
  intro d
  rw [coeff_C]
  split
  · exact h
  · exact orderBound.zero _

theorem one : level (1 : Pol σ p) 0 := by
  simpa only [map_one] using (const (σ:=σ) (orderBound.one (p:=p)))

theorem var (i : σ) : level (X i : Pol σ p) 0 := by
  intro d
  rw [coeff_X]
  split
  · exact orderBound.one
  · exact orderBound.zero _

theorem add (h : level P u) (h' : level Q u) : level (P+Q) u := by
  intro d
  exact (h d).add (h' d)

theorem sub (h : level P u) (h' : level Q u) : level (P-Q) u := by
  intro d
  rw [coeff_sub]
  exact (h d).sub (h' d)

theorem mul (h : level P u) (h' : level Q v) : level (P*Q) (u+v) := by
  intro d
  rw [coeff_mul]
  exact orderBound.sum fun x _ => (h _).mul (h' _)

theorem pow (h : level P u) (k : ℕ) : level (P^k) (k*u) := by
  induction k with
  | zero => simpa using (level.one (p:=p) (σ:=σ))
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

theorem prod {s : Finset I} {f : I → Pol σ p} {t : I → ℝ}
    (h : ∀ i ∈ s, level (f i) (t i)) :
    level (∏ i ∈ s, f i) (∑ i ∈ s, t i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (level.one (p:=p) (σ:=σ))
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    exact (h _ (mem_insert_self _ _)).mul (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem mon {H : σ → Pol σ p} (h : ∀ i, level (H i) u) (d : Idx σ) :
    level (mono H d) (d.degree * u) := by
  rw [mono,Finsupp.degree_apply,Nat.cast_sum,Finset.sum_mul]
  exact level.prod fun i _ => (h i).pow _

theorem drift_bound {x : σ → ℂ_[p]} (hx : ∀ i, orderBound (x i) 0) (i : σ) :
    level (drift x i) 0 := (const (hx i)).add (var _)

theorem translated {x : σ → ℂ_[p]} (hx : ∀ i, orderBound (x i) 0) (h : level P u) :
    level (move x P) u := by
  intro d
  rw [move,subst_expansion]
  refine orderBound.sum fun e _ => ((h e).mul (mon (drift_bound hx) e d)).mono ?_
  simp

end level

def entries (M : Matrix I I ℂ_[p]) (u : ℝ) := ∀ i j, orderBound (M i j) u

namespace entries

variable {A B : Matrix I I ℂ_[p]}

theorem add (ha : entries A u) (hb : entries B u) : entries (A+B) u :=
  fun i j => (ha i j).add (hb i j)

theorem zero (u : ℝ) : entries (0 : Matrix I I ℂ_[p]) u :=
  fun _ _ => orderBound.zero _

theorem one [DecidableEq I] : entries (1 : Matrix I I ℂ_[p]) 0 := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact orderBound.one
  · exact orderBound.zero _

variable [Fintype I]

theorem mul (ha : entries A u) (hb : entries B v) : entries (A*B) (u+v) := by
  intro i j
  rw [Matrix.mul_apply]
  exact orderBound.sum fun k _ => (ha i k).mul (hb k j)

theorem mul_right (ha : entries A u) (hb : entries B 0) : entries (A*B) u := by
  simpa only [add_zero] using ha.mul hb

theorem mul_left (ha : entries A 0) (hb : entries B v) : entries (A*B) v := by
  simpa only [zero_add] using ha.mul hb

theorem trace (ha : entries A u) : orderBound A.trace u :=
  orderBound.sum fun i _ => ha i i

variable [DecidableEq I] {F G S : ℕ → Matrix I I ℂ_[p]}

theorem product (hf : ∀ b, entries (F b) 0) (m : ℕ) : entries (forward F m) 0 := by
  induction m with
  | zero => exact one
  | succ m ih => exact (hf m).mul_right ih

theorem propagate {m : ℕ} (hf : ∀ b, entries (F b) 0) (hg : ∀ b, entries (G b) 0)
    (h : ∀ b < m, entries (F b * S b - S (b+1) * G b) u) :
    entries (forward F m * S 0 - S m * forward G m) u := by
  induction m with
  | zero => simpa only [forward,one_mul,mul_one,sub_self] using (zero (p:=p) (I:=I) u)
  | succ m ih =>
    have hl := (hf m).mul_left (ih fun b hb => h b (by omega))
    have hr := (h m (Nat.lt_succ_self _)).mul_right (product hg m)
    have he : forward F (m+1) * S 0 - S (m+1) * forward G (m+1) =
        F m * (forward F m * S 0 - S m * forward G m) +
        (F m * S m - S (m+1) * G m) * forward G m := by
      rw [forward,forward]
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
      abel
    rw [he]
    exact hl.add hr

theorem compare_trace {m : ℕ} (hf : ∀ b, entries (F b) 0) (hg : ∀ b, entries (G b) 0)
    (h : ∀ b < m, entries (F b * S b - S (b+1) * G b) u) (hS : S m = S 0)
    {V : Matrix I I ℂ_[p]} (hv : entries V 0) (hinv : S 0 * V = 1) :
    orderBound ((forward F m).trace - (forward G m).trace) u := by
  have ha := ((propagate hf hg h).mul_right hv).trace
  have hinv' := mul_eq_one_comm.mp hinv
  rw [hS,Matrix.sub_mul,Matrix.trace_sub,Matrix.mul_assoc,hinv,mul_one,
    Matrix.trace_mul_cycle,hinv',one_mul] at ha
  exact ha

end entries

theorem transport_integral [DecidableEq I] {x : σ → ℂ_[p]} (hx : ∀ i, orderBound (x i) 0) :
    entries (transport I N x) 0 := by
  intro i j
  simp only [transport,Matrix.kroneckerMap_apply,shift,subst,Matrix.of_apply,Matrix.one_apply]
  split
  · rw [one_mul]
    exact (level.mon (level.drift_bound hx) i.2.val j.2.val).mono (by simp)
  · rw [zero_mul]
    exact orderBound.zero _

theorem block_integral {H : σ → Pol σ p} {W : Matrix I I (Pol σ p)}
    (hh : ∀ a, level (H a) 0) (hw : ∀ i j, level (W i j) 0) :
    entries (block N H W) 0 := by
  intro i j
  exact (((hw i.1 j.1).mul (level.mon hh i.2.val)) j.2.val).mono (by simp)

variable [Fintype I] [DecidableEq I] [Finite σ]

theorem eventual_link {H : σ → Pol σ p} {W : Matrix I I (Pol σ p)}
    {x : σ → ℂ_[p]} (y : σ → ℂ_[p]) (hx : ∀ i, orderBound (x i) 0)
    (hh : ∀ a, level (H a) (1/2)) (hw : ∀ i j, level (W i j) 0) (r : ℕ) :
    ∀ᶠ N in atTop, entries (block N H W * transport I N x -
      transport I N y * block N (centre x y H) (W.map (move x))) r := by
  have hcut : ∀ᶠ N in atTop, ∀ i j : I, ∀ d : Cut σ (2*r),
      (W i j * mono H d.val).totalDegree ≤ N := by
    exact Filter.eventually_all.mpr fun _ => Filter.eventually_all.mpr fun _ =>
      Filter.eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [hcut] with N hN
  intro i j
  rw [Matrix.sub_apply]
  by_cases h : i.2.val.degree ≤ 2*r
  · rw [intertwine_low H W x y i j (hN i.1 j.1 (Cut.mk i.2.val h)),sub_self]
    exact orderBound.zero _
  have hr : level (W i.1 j.1 * mono H i.2.val) r := by
    apply ((hw i.1 j.1).mul (level.mon hh i.2.val)).weaken
    have h' : ((2*r:ℕ):ℝ) < i.2.val.degree := by exact_mod_cast lt_of_not_ge h
    push_cast at h'
    linarith
  rw [block_transport,transport_centre]
  apply orderBound.sub _ (level.translated hx hr j.2.val)
  exact orderBound.sum fun d _ =>
    ((hr d.val).mul (level.mon (level.drift_bound hx) d.val j.2.val)).mono (by simp)

theorem trace_translation {H : ℕ → σ → Pol σ p} {W : ℕ → Matrix I I (Pol σ p)}
    {x : ℕ → σ → ℂ_[p]} {m : ℕ} (hx : ∀ b i, orderBound (x b i) 0) (hcycle : x m = x 0)
    (hh : ∀ b a, level (H b a) (1/2)) (hw : ∀ b i j, level (W b i j) 0) :
    Tendsto (fun N => (forward (fun b => block N (H b) (W b)) m).trace -
      (forward (fun b => block N (centre (x b) (x (b+1)) (H b))
        ((W b).map (move (x b)))) m).trace) atTop (𝓝 0) := by
  apply orderBound.vanishes
  intro r
  have ha := (Filter.eventually_all_finset (range m)).mpr
    (fun b _ => eventual_link (x (b+1)) (hx b) (hh b) (hw b) r)
  filter_upwards [ha] with N hN
  refine entries.compare_trace (S:=fun b => transport I N (x b)) ?_ ?_
    (fun b hb => hN b (mem_range.mpr hb)) (congrArg (transport I N) hcycle)
    (transport_integral (x:=-x 0) (fun i => (hx 0 i).neg)) (transport_inv _)
  · exact fun b => block_integral (fun a => (hh b a).weaken (by norm_num)) (hw b)
  · intro b
    apply block_integral
    · exact fun a => (level.translated (hx b) ((hh b a).weaken (by norm_num))).sub
        (level.const (hx (b+1) a))
    · exact fun i j => level.translated (hx b) (hw b i j)

end RootTransfer
