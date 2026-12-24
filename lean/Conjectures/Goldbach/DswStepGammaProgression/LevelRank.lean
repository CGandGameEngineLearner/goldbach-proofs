import Conjectures.Goldbach.DswStepGammaProgression.WholeRank
import Conjectures.Goldbach.DswStepGammaProgression.GPPaint

/- Nearby -/
section
noncomputable section
open Finset Filter Topology GammaDwork
open scoped Classical
namespace GammaProg.Full
variable {K B A J : Type} [Field K] [Fintype B] [Fintype A] [Fintype J]
variable {p : ℕ} [Fact p.Prime]

open RH RH.Toric
lemma independent (F : Subfield ℂ_[p]) (hF : Countable F) (J : Type) [Fintype J] :
    ∃ y : J → ℂ_[p], AlgebraicIndependent F y := by
  obtain ⟨e⟩ := PhasePath.cp_equiv p
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis F ℂ_[p]
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ_[p] := by
    rw [Cardinal.mk_congr e.toEquiv,Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have he := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt
    _ hT Cardinal.mk_le_aleph0 hc
  have hl : Cardinal.mk J ≤ Cardinal.mk T := by
    rw [← Cardinal.lift_injective he]
    exact Cardinal.mk_le_aleph0.trans hc.le
  obtain ⟨g⟩ := hl
  exact ⟨_,hT.1.comp g g.injective⟩

theorem nearby (a : B → ℂ_[p]) (s : B → ℂ_[p]ˣ) (v : J → ℂ_[p]) (hv : ∀ j, v j ≠ 0)
    (r : J → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ (β : J → ℂ_[p]) (w : J → ℂ_[p]), General a s β ∧
      (∀ j, ‖w j‖ < r j) ∧ ∀ j, (β j:ℂ_[p]) = (1+w j)*v j := by
  let S := Set.range a ∪ Set.range (fun i => (s i:ℂ_[p])) ∪ Set.range v
  have hf : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let F := Subfield.closure S
  have hF : Countable F := Cardinal.mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max S).trans (max_le hf.countable.le_aleph0 le_rfl)
  have hS : S ⊆ F := Subfield.subset_closure
  obtain ⟨y,hy⟩ := independent F hF J
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : ‖(p:ℂ_[p])‖ < 1 := by rw [norm_p_padicComplex];exact inv_lt_one_of_one_lt₀ hp
  have ht (j) : Tendsto (fun n : ℕ => (p:ℂ_[p])^n * y j) atTop (𝓝 0) :=
    by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h0).mul_const (y j)
  choose n hn using fun j => ((ht j).norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ_[p])‖ < r j by rw [norm_zero]; exact hr j))).exists
  let w (j) := (p:ℂ_[p])^n j * y j
  have hi : AlgebraicIndependent F (fun j => (1+w j)*v j) := by
    apply Table.exchange_card hy rfl
    intro W hw j
    have hj : v j ∈ W := W.algebraMap_mem (⟨v j,hS (.inr ⟨j,rfl⟩)⟩ : F)
    have hu := W.div_mem (hw j) hj
    rw [mul_div_cancel_right₀ _ (hv j)] at hu
    have hm := W.sub_mem hu W.one_mem
    rw [add_sub_cancel_left] at hm
    have hz : (p:ℂ_[p])^n j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hb := W.div_mem hm (W.pow_mem (W.natCast_mem p) (n j))
    change ((p:ℂ_[p])^n j * y j) / (p:ℂ_[p])^n j ∈ W at hb
    rwa [mul_div_cancel_left₀ _ hz] at hb
  refine ⟨fun j => (1+w j)*v j,w,
    ⟨F,fun i => hS (.inl (.inl ⟨i,rfl⟩)),fun i => hS (.inl (.inr ⟨i,rfl⟩)),hi⟩,hn,fun _ => rfl⟩
end Full
end GammaProg
end
end

/- Gauge -/
section
noncomputable section
namespace GammaProg.Gauge
open Finset GammaDwork
variable {p : ℕ} [Fact p.Prime] {E D : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
  [NormedAddCommGroup D] [NormedSpace ℂ_[p] D] [CompleteSpace E] [CompleteSpace D]
variable (X : E →L[ℂ_[p]] E) (Y : D →L[ℂ_[p]] D)

def fall : ℕ → E →L[ℂ_[p]] E
  | 0 => 1
  | n+1 => (X - (n:ℂ_[p]) • 1) * fall n

omit [CompleteSpace E] in
lemma fall_zero (x : E) : fall X 0 x = x := rfl

omit [CompleteSpace E] in
lemma fall_succ (n : ℕ) (x : E) :
    fall X (n+1) x = X (fall X n x) - (n:ℂ_[p]) • fall X n x := rfl

omit [CompleteSpace E] in
lemma bounded (n : ℕ) : ‖fall X n‖ ≤ (‖X‖+1)^n := by
  have h : ‖(1:E →L[ℂ_[p]] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  induction n with
  | zero => rw [pow_zero];exact h
  | succ n ih =>
    rw [fall,pow_succ']
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_sub_le _ _).trans ?_) ih
      (norm_nonneg _) (by positivity))
    apply add_le_add le_rfl
    exact (norm_smul_le _ _).trans
      ((mul_le_mul (IsUltrametricDist.norm_natCast_le_one ℂ_[p] n) h (norm_nonneg _) zero_le_one).trans (by norm_num))

def coeff (w : ℂ_[p]) (n : ℕ) := w ^ n / (n.factorial : ℂ_[p])

def term (w : ℂ_[p]) (n : ℕ) := coeff w n • fall X n

def rad : ℝ := (1/4) / ((p : ℝ) ^ ((1 : ℝ) / ((p : ℝ) - 1)) * (‖X‖+1))

omit [CompleteSpace E] in
lemma rad_pos : 0 < rad X := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold rad
  positivity

variable {X Y} {w : ℂ_[p]}

omit [CompleteSpace E] in
lemma norm_term (hw : ‖w‖ < rad X) (n : ℕ) : ‖term X w n‖ ≤ (1/4:ℝ)^n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (norm_smul_le _ _).trans ((mul_le_mul (norm_div_factorial_le w n)
    (bounded X n) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (by positivity) ((lt_div_iff₀ (by positivity)).mp hw).le n

def move (X : E →L[ℂ_[p]] E) (w : ℂ_[p]) := ∑' n, term X w n

lemma conv (hw : ‖w‖ < rad X) : HasSum (term X w) (move X w) :=
  (Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)) (norm_term hw)).hasSum

omit [CompleteSpace E] in
lemma term_zero : term X w 0 = 1 := by simp [term,coeff,fall]

lemma bij (hw : ‖w‖ < rad X) : Function.Surjective (move X w) := by
  have ht : HasSum (fun n => term X w (n+1)) (move X w - 1) := by
    rw [hasSum_nat_add_iff]
    simpa [term_zero] using conv hw
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_right (1/4)
  have he : ‖1 - move X w‖ < 1 := by
    rw [norm_sub_rev]
    refine (ht.norm_le_of_bounded hh (fun i => by rw [← pow_succ]; exact norm_term hw _)).trans_lt ?_
    norm_num
  have hi := isUnit_one_sub_of_norm_lt_one he
  rw [sub_sub_cancel] at hi
  obtain ⟨u,hu⟩ := hi
  intro x
  refine ⟨(↑u⁻¹ : E →L[ℂ_[p]] E) x,?_⟩
  rw [← hu,← mul_apply_eq_comp,Units.mul_inv]
  rfl

lemma eval (hw : ‖w‖ < rad X) (x : E) :
    HasSum (fun n => coeff w n • fall X n x) (move X w x) :=
  (conv hw).map (ContinuousLinearMap.apply ℂ_[p] E x)
    (ContinuousLinearMap.apply ℂ_[p] E x).continuous

variable {L : D →L[ℂ_[p]] E}

omit [CompleteSpace E] [CompleteSpace D] in
lemma passive (h : ∀ x, X (L x) = L (Y x)) (x : D) (n : ℕ) :
    fall X n (L x) = L (fall Y n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fall_succ,ih,h,fall_succ,map_sub,map_smul]

lemma stable (hw : ‖w‖ < rad X) (hw' : ‖w‖ < rad Y)
    (h : ∀ x, X (L x) = L (Y x)) (x : D) : move X w (L x) = L (move Y w x) := by
  refine (eval hw _).unique ?_
  simpa only [Function.comp_def,map_smul,passive h] using (eval hw' x).map L L.continuous

omit [CompleteSpace E] [CompleteSpace D] in
lemma active (h : ∀ x, X (L x) = L (Y x) + L x) (x : D) (n : ℕ) :
    fall X (n+1) (L x) = L (fall Y (n+1) x) + ((n+1:ℕ):ℂ_[p]) • L (fall Y n x) := by
  induction n with
  | zero => simp [fall_succ,fall_zero,h]
  | succ n ih =>
    rw [fall_succ X (n+1),ih,map_add,map_smul,h,h,fall_succ Y (n+1),map_sub,map_smul]
    have hh := congrArg L (fall_succ Y n x)
    rw [map_sub,map_smul] at hh
    generalize fall Y (n+1) x = z at hh ⊢
    rw [hh]
    push_cast
    module

lemma factor (w : ℂ_[p]) (n : ℕ) :
    coeff w (n+1) * ((n+1:ℕ):ℂ_[p]) = w * coeff w n := by
  unfold coeff
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ']
  have hn : ((n+1:ℕ):ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [mul_comm ((n+1:ℕ):ℂ_[p]), ← div_div,div_mul_cancel₀ _ hn,mul_div_assoc]

lemma scale (hw : ‖w‖ < rad X) (hw' : ‖w‖ < rad Y)
    (h : ∀ x, X (L x) = L (Y x) + L x) (x : D) :
    move X w (L x) = (1+w) • L (move Y w x) := by
  let f (n : ℕ) := coeff w n • L (fall Y n x)
  have hf : HasSum f (L (move Y w x)) := by
    simpa only [Function.comp_def,map_smul,f] using (eval hw' x).map L L.continuous
  have he : HasSum (fun n => coeff w n • fall X n (L x) - f n) (w • L (move Y w x)) := by
    have ht := hf.const_smul w
    have hwf : ∀ n, coeff w (n+1) • fall X (n+1) (L x) - f (n+1) = w • f n := by
      intro n
      rw [active h,smul_add,smul_smul,factor,mul_smul]
      exact add_sub_cancel_left _ _
    have hg := (hasSum_nat_add_iff (f := fun n => coeff w n • fall X n (L x) - f n) 1).mp
      (by simpa only [hwf] using ht)
    simpa [f,fall_zero] using hg
  rw [add_smul,one_smul,add_comm]
  exact sub_eq_iff_eq_add.mp (((eval hw (L x)).sub hf).unique he)

lemma kernel {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
    (hw : ‖w‖ < rad X) (P : E →L[ℂ_[p]] V) (h : ∀ x, P x = 0 → P (X x) = 0)
    (x : E) (hx : P x = 0) : P (move X w x) = 0 := by
  have hz (n) : P (fall X n x) = 0 := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [fall_succ,map_sub,h _ ih,map_smul,ih,smul_zero,sub_zero]
  have ht := (eval hw x).map P P.continuous
  simpa only [Function.comp_def,map_smul,hz,smul_zero,tsum_zero] using ht.tsum_eq.symm
end Gauge
end GammaProg
end
end

/- Stable -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg GammaProg.Gauge
open scoped Classical
namespace GpFruit.Stage
open Silent.Tate Word.Slots
variable {p d k : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)

omit [DecidableEq B] in
lemma var_trim (i : Option B) (x : Sheet p A B 0) (hx : trim p A B 0 x = 0) :
    trim p A B 0 (mulVar i x) = 0 := by
  change Fiber.Shell.P p A (none : Option B) x = 0 at hx
  change Fiber.Shell.P p A (none : Option B) (mulVar i x) = 0
  change Fiber.Shell.Space p A (Option B) at x
  erw [Fiber.Shell.P_iff _ i] at hx ⊢
  rw [← mul_apply_eq_comp,← pow_succ,pow_succ',mul_apply_eq_comp]
  exact Fiber.Shell.var_rel i _ hx

omit [DecidableEq B] in
lemma trim_pass (i : Option B) (x : Sheet p A B 0) :
    trim p A B 0 (mulVar i (trim p A B 0 x)) = trim p A B 0 (mulVar i x) := by
  have h := var_trim i (trim p A B 0 x - x) (by rw [map_sub,trim_sq,sub_self])
  rwa [map_sub,map_sub,sub_eq_zero] at h

omit [Fintype A] [DecidableEq B] in
lemma reorder_move (σ : Perm A) (i : Option B) (x : Sheet p A B 0) :
    reorder σ (mulVar i x) = mulVar i (reorder σ x) := by
  suffices h : ((reorder σ).comp (mulVar i) : Maps p A B 0 0) =
      (mulVar i).comp (reorder σ) from DFunLike.congr_fun h x
  apply ext_basis
  intro a m
  simp only [ContinuousLinearMap.comp_apply,mulVar,reorder_basis,shift_basis]

omit [DecidableEq B] in
lemma project_pass (i : Option B) (x : Sheet p A B 0) :
    project e p B 0 (mulVar i x) = trim p A B 0 (mulVar i (project e p B 0 x)) := by
  simp only [project,Nuclear.average_apply,acting_apply,permute,ContinuousLinearMap.comp_apply,
    map_smul,map_sum,reorder_move,trim_pass]

omit [DecidableEq B] in
lemma var_project (i : Option B) (x : Sheet p A B 0) (hx : project e p B 0 x = 0) :
    project e p B 0 (mulVar i x) = 0 := by rw [project_pass,hx,map_zero,map_zero]

abbrev startM (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)
    (j : Option (Option B)) : Maps p A B 1 0 := plain A hb S (Nat.succ_le_succ (Nat.zero_le _)) j

lemma var_plain (j : Option (Option B)) (i : Option B) (x : Sheet p A B 1) :
    mulVar i (startM A hb S j x) = startM A hb S j (mulVar i x) +
      (if some i = j then startM A hb S j x else 0) := by
  have H := Drift.allRows_var A (Drift.translate p j) (step hb S (t:=0) (Nat.succ_le_succ (Nat.zero_le _)) j) i x
  change startM A hb S j (mulVar i x) = (1:ℂ_[p]) • mulVar i (startM A hb S j x) +
    Raw.shiftBy p j i • startM A hb S j x at H
  rw [H,one_smul,Raw.shiftBy]
  split <;> simp

def Witness (v : Option B → ℂ_[p]) (F : Sheet p A B 0 →L[ℂ_[p]] V) :=
  (∀ x, project e p B 0 x = 0 → F x = 0) ∧
    ∀ (i : Option B) (x : Sheet p A B 1),
      F (startM A hb S (some i) x) = v i • F (startM A hb S none x)

def speed (p : ℕ) [Fact p.Prime] (A : Type) (i : Option B) : ℝ :=
  min (rad (mulVar i : Maps p A B 0 0)) (rad (mulVar i : Maps p A B 1 1))

omit [Fintype A] [DecidableEq B] in
lemma speed_pos (i : Option B) : 0 < speed p A i := lt_min (rad_pos _) (rad_pos _)

variable {e S hb} {v : Option B → ℂ_[p]} {F : Sheet p A B 0 →L[ℂ_[p]] V}

lemma Witness.shift (h : Witness e hb S v F) {i : Option B} {w : ℂ_[p]} (hwi : ‖w‖ < speed p A i) :
    ∃ G, Witness e hb S (fun j => if i = j then (1+w)*v j else v j) G ∧
      Set.range G = Set.range F := by
  let X := (mulVar i : Maps p A B 0 0)
  let Y := (mulVar i : Maps p A B 1 1)
  have hx : ‖w‖ < rad X := lt_of_lt_of_le hwi (min_le_left _ _)
  have hy : ‖w‖ < rad Y := lt_of_lt_of_le hwi (min_le_right _ _)
  refine ⟨F.comp (move X w),⟨fun x hp => h.1 _ (kernel hx _ (var_project e i) x hp),?_⟩,?_⟩
  · intro j x
    have hn : ∀ z, X (startM A hb S none z) = startM A hb S none (Y z) := by
      intro z
      simpa only [reduceCtorEq,ite_false,add_zero] using var_plain hb S none i z
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,stable hx hy hn]
    by_cases hj : i = j
    · subst j
      have hj' : ∀ z, X (startM A hb S (some i) z) =
          startM A hb S (some i) (Y z) + startM A hb S (some i) z := by
        intro z
        simpa only [ite_true] using var_plain hb S (some i) i z
      simp only [ite_true]
      rw [Gauge.scale hx hy hj',map_smul,h.2,mul_smul]
    · have hj' : ∀ z, X (startM A hb S (some j) z) = startM A hb S (some j) (Y z) := by
        intro z
        simpa only [Option.some.injEq,ite_eq_right hj,add_zero] using var_plain hb S (some j) i z
      simp only [ite_eq_right hj]
      rw [stable hx hy hj',h.2]
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨move X w x,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := bij hx x
      exact ⟨z,rfl⟩

lemma Witness.vary (h : Witness e hb S v F) (w : Option B → ℂ_[p])
    (hw : ∀ i, ‖w i‖ < speed p A i) (I : Finset (Option B)) :
    ∃ G, Witness e hb S (fun j => if j ∈ I then (1+w j)*v j else v j) G ∧
      Set.range G = Set.range F := by
  induction I using Finset.induction_on with
  | empty => exact ⟨F,by simpa only [notMem_empty,ite_false] using h,rfl⟩
  | @insert i I hi ih =>
    obtain ⟨G,hG,hE⟩ := ih
    obtain ⟨D,hD,hR⟩ := hG.shift (hw i)
    refine ⟨D,?_,hR.trans hE⟩
    convert hD using 1
    funext j
    by_cases he : i = j
    · subst j
      simp [hi]
    · simp [he,Ne.symm he]

lemma Witness.generic (h : Witness e hb S v F) (hv : ∀ j, v j ≠ 0)
    (a : B → ℂ_[p]) (s : B → ℂ_[p]ˣ) :
    ∃ (β : Option B → ℂ_[p]) (G : Sheet p A B 0 →L[ℂ_[p]] V), Full.General a s β ∧
      Witness e hb S (fun i => (β i:ℂ_[p])) G ∧ Set.range G = Set.range F := by
  obtain ⟨β,w,hβ,hw,he⟩ := Full.nearby a s v hv (speed p A) (speed_pos (p:=p) (A:=A))
  obtain ⟨G,hG,hE⟩ := h.vary w hw univ
  exact ⟨β,G,hβ,by simpa only [he,mem_univ,ite_true] using hG,hE⟩
end Stage
end GpFruit
end
end

/- Heights -/
section
-- Weight comparisons adapted from DswStepPerturbedSawinSum/Dictionary by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {β : Option B → ℂ_[p]} {F : Ball p (Letters B A 0) →L[ℂ_[p]] V}

lemma Witness.pass {v : Option B → ℂ_[p]} (H : Witness e hb S v F)
    (x : Sheet p A B 0) : F (project e p B 0 x) = F x := by
  have hz := H.1 _ (show project e p B 0 (project e p B 0 x - x) = 0
    by rw [map_sub,project_idem,sub_self])
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hz)

omit [DecidableEq B] in
lemma small_part {F : Ball p (Letters B A 0) →L[ℂ_[p]] V} {W : Submodule ℂ_[p] V}
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (x : Ball p (Letters B A 0)) (hx : ∀ y : Letters B A 0, h ≤ measure B A 0 y → x y = 0) :
    F x ∈ W := by
  let a := (heights B A).finite 0 h
  have he : truncProj a.toFinset x = x := by
    apply WeightedC0.ext
    intro z
    rw [truncProj_apply]
    split
    · rfl
    · rename_i hz
      exact (hx z (le_of_not_ge fun h' => hz (a.mem_toFinset.mpr h'))).symm
  rw [← he,trunc_columns,map_sum]
  apply W.sum_mem
  intro y _
  rw [map_smul]
  by_cases hl : h ≤ measure B A 0 y
  · rw [hx y hl,zero_smul]
    exact W.zero_mem
  exact W.smul_mem _ (hw _ (lt_of_not_ge hl))

abbrev born (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)
    (j : Option (Option B)) : Ball p (Letters B A 1) →L[ℂ_[p]] Ball p (Letters B A 0) :=
  startM A hb S j

variable (A hb S) in
lemma part_low (j : Option (Option B)) (x : Letters B A 1)
    (y : Letters B A 0) (hy : measure B A 1 x ≤ measure B A 0 y) :
    (pack p _ (Model.lift (Sigil.shelves B) A 0
      (inked hb S (padicValSubring p).subtype 0 j) (unitVec ℂ_[p] x))
     - born A hb S j (basis p x)) y = 0 := by
  have ht : 0+1 ≤ Fintype.card B+1 := by omega
  erw [← plainEntry_top A hb S _ ht,WeightedC0.sub_apply,pack_apply,
    Sigil.portion_apply,sub_eq_zero]
  rcases hy.eq_or_lt with he | he
  · rw [ite_eq_left he.symm]
    exact Bounded.entry ((heights B A).finite _) (plain_bounded A hb S ht j) x y
  rw [ite_eq_right he.ne']
  exact ((plain_bounded A hb S ht j).lower x y he).symm

lemma Witness.letter {W : Submodule ℂ_[p] V}
    (H : Witness e hb S (fun i => (β i:ℂ_[p])) F)
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (i : Option B) (x : Letters B A 1) (hx : measure B A 1 x = h) :
    F (pack p _ (Model.edge (Sigil.shelves B)
      (stencil hb S (padicValSubring p).subtype) β A 0 i (unitVec ℂ_[p] x))) ∈ W := by
  have hp (j : Option (Option B)) := small_part hw _ (fun y hy =>
    part_low A hb S j x y (hx.trans_le hy))
  simp only [map_sub] at hp
  have he := W.sub_mem (hp (some i)) (W.smul_mem (β i : ℂ_[p]) (hp none))
  erw [H.2,smul_sub,sub_sub_sub_cancel_right] at he
  erw [Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,map_sub,map_smul]
  exact he

lemma Witness.edge {W : Submodule ℂ_[p] V}
    (H : Witness e hb S (fun i => (β i:ℂ_[p])) F)
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (i : Option B) (x : Model.Dict (Sigil.shelves B) A ℂ_[p] 1)
    (hx : Model.Pure (Model.weight (Sigil.shelves B) 1) h x) :
    F (pack p _ (Model.edge (Sigil.shelves B)
      (stencil hb S (padicValSubring p).subtype) β A 0 i x)) ∈ W := by
  have he : x = ∑ z ∈ x.support, x z • unitVec ℂ_[p] z := by
    simp only [unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single x).symm
  rw [he,map_sum,map_sum,map_sum]
  refine W.sum_mem fun z hz => ?_
  rw [map_smul,map_smul,map_smul]
  exact W.smul_mem _ (H.letter hw i z (hx z (Finsupp.mem_support_iff.mp hz)))

variable [LinearOrder (Option B)]

lemma Witness.boundary {W : Submodule ℂ_[p] V}
    (H : Witness e hb S (fun i => (β i:ℂ_[p])) F)
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (y : Model.Chain (Sigil.shelves B) A (Option B) ℂ_[p] 0 1)
    (hy : Model.Level (Sigil.shelves B) 0 h 1 y) :
    F (pack p _ (Model.boundary (Sigil.shelves B)
      (stencil hb S (padicValSubring p).subtype) β 0 0 y ∅)) ∈ W := by
  rw [boundary_with _ _ _ _ _ _ (inferInstance : DecidableEq (Option B)),
    map_sum,map_sum]
  refine W.sum_mem fun i _ => ?_
  rw [map_smul,map_smul]
  exact W.smul_mem _ (H.edge hw i _ (hy.2 _))

variable (e hb S) in
lemma groundPro (h : ℕ) : Projection (still e hb S) false h :=
  Projection.of_basis (fun _ _ => proj_support e p) (fun x => proj_vanish e x) _ _

variable (e hb S) in
lemma groundChar : Character (still e hb S) e false :=
  character_of_rows e fun g x => proj_point (p:=p) (t:=0) (B:=B) e g x


omit [DecidableEq B] in
lemma lifts {C : Data p (Option B) (Letters B A)} {side : Bool}
    (hp : Projection C side h) {D : Model.Arrows (Sigil.shelves B) ℂ_[p] (Option B)}
    {T : Ball p (Letters B A (bottom side)) → Prop}
    (hs : Column.Preserves (Sigil.shelves B) D β A (bottom side) h)
    (HL : ∀ y : Model.Chain (Sigil.shelves B) A (Option B) ℂ_[p] (bottom side) 1,
      Model.Level (Sigil.shelves B) (bottom side) h 1 y →
      T (C.proj (bottom side) (pack p _
        (Model.boundary (Sigil.shelves B) D β (bottom side) 0 y ∅))))
    (z : Column.Y (Sigil.shelves B) e (Option B) ℂ_[p] (bottom side) h 1) :
    T (hp.factor e (Option B) (Column.f e hs 0 z)) := by
  obtain ⟨x,rfl⟩ := Column.representatives (Sigil.shelves B) e z
  rw [Column.f_classMap,Projection.factor_map,← Column.lower_project,Column.lower_apply]
  exact HL _ (Column.level (Sigil.shelves B)
    (Column.project (Sigil.shelves B) e (Option B) ℂ_[p] (bottom side) h 1 x))

set_option maxHeartbeats 360000 in
lemma Witness.relation {W : Submodule ℂ_[p] V}
    (H : Witness e hb S (fun i => (β i:ℂ_[p])) F)
    (hw : ∀ x : Letters B A 0, measure B A 0 x < h → F (basis p x) ∈ W)
    (hs : Column.Preserves (Sigil.shelves B)
      (stencil hb S (padicValSubring p).subtype) β A 0 h)
    (z : Column.Y (Sigil.shelves B) e (Option B) ℂ_[p] 0 h 1) :
    F ((groundPro e hb S h).factor e (Option B) (Column.f e hs 0 z)) ∈ W := by
  refine lifts (T:=fun z => F z ∈ W) (groundPro e hb S h) hs ?_ z
  intro y hy
  exact (H.pass _).symm ▸ H.boundary hw y hy
end Stage
end GpFruit
end
end

/- LevelRank -/
section
-- Weight comparisons adapted from DswStepPerturbedSawinSum/Dictionary by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {β : Option B → ℂ_[p]} {F : Ball p (Letters B A 0) →L[ℂ_[p]] V}

variable [LinearOrder (Option B)]

def spanAt (F : Ball p (Letters B A 0) →L[ℂ_[p]] V) (h : ℕ) : Submodule ℂ_[p] V :=
  Submodule.span ℂ_[p] {v | ∃ x, measure B A 0 x < h ∧ v = F (basis p x)}

omit [LinearOrder (Option B)] [DecidableEq B] in
lemma atSpan (x : Letters B A 0) (hx : measure B A 0 x < h) :
    F (basis p x) ∈ spanAt F h :=
  Submodule.subset_span ⟨x,hx,rfl⟩

variable (A hb S) in
abbrev topSymbol (β : Option B → ℂ_[p]) (h : ℕ) :=
  Column.preserves_full A β h Fintype.card_option rfl
    (stencil_correct hb S (padicValSubring p).subtype)

variable (e hb S) in
abbrev expense (β : Option B → ℂ_[p]) (h : ℕ) :=
  finrank ℂ_[p] (Column.Y (Sigil.shelves B) e (Option B) ℂ_[p] 0 h 0 ⧸
    LinearMap.range (Column.f e (topSymbol A hb S β h) 0))

theorem Witness.levels (H : Witness e hb S (fun i => (β i:ℂ_[p])) F) (h : ℕ) :
    Nuclear.Within (spanAt F h) (∑ j ∈ range h, expense e hb S β j) := by
  induction h with
  | zero =>
    rw [range_zero,sum_empty]
    apply Nuclear.Within.zero.sub
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (Nat.not_lt_zero _ hx).elim
  | succ h ih =>
    rw [sum_range_succ]
    refine ih.layer (Column.f e (topSymbol A hb S β h) 0)
      (F.toLinearMap.comp ((groundPro e hb S h).factor e (Option B)))
      (H.relation (fun x hx => atSpan x hx) _) ?_ le_rfl
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    rcases (Nat.le_of_lt_succ hx).eq_or_lt with he | he
    · obtain ⟨y,hy⟩ := (groundPro e hb S h).hits e (Option B) (groundChar e hb S) x he
      apply Submodule.mem_sup_right
      refine ⟨y,?_⟩
      erw [LinearMap.comp_apply,hy]
      exact H.pass _
    exact Submodule.mem_sup_left (atSpan x he)

omit [LinearOrder (Option B)] [DecidableEq B] in
lemma bounded_spans {N : ℕ} (hbnd : ∀ h, Nuclear.Within (spanAt F h) N) :
    Nuclear.Within F.toLinearMap.range N := by
  let size (h : ℕ) := finrank ℂ_[p] (spanAt F h)
  have hf : (Set.range size).Finite :=
    (Set.finite_Iic N).subset (by rintro _ ⟨h,rfl⟩; exact (hbnd h).2)
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := hf.isCompact.exists_isGreatest (Set.range_nonempty _)
  have hz (x : Letters B A 0) : F (basis p x) ∈ spanAt F n := by
    let m := n + measure B A 0 x + 1
    have hm := (hbnd m).1
    have he : spanAt F n = spanAt F m := by
      apply Submodule.eq_of_le_of_finrank_le _ (hn ⟨m,rfl⟩)
      apply Submodule.span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      exact atSpan y (by dsimp [m];omega)
    rw [he]
    exact atSpan x (by dsimp [m];omega)
  refine (hbnd n).sub ?_
  rintro _ ⟨x,rfl⟩
  have hn' := (hbnd n).1
  have hc := (spanAt F n).isClosed_of_finiteDimensional
  apply hc.mem_of_tendsto ((RH.Toric.hasSum_points x).map F F.continuous)
  exact Filter.Eventually.of_forall fun s => (spanAt F n).sum_mem fun j _ => by
    rw [Function.comp_apply,map_smul]
    exact (spanAt F n).smul_mem _ (hz j)

variable [LinearOrder A] {e' : A ≃ Fin d ⊕ Fin (r-d)}

theorem Witness.h0 {v : Option B → ℂ_[p]}
    (H : Witness e' hb S v F) (hv : ∀ i, v i ≠ 0)
    (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B) :
    Nuclear.Within F.toLinearMap.range
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  let φ := (padicValSubring p).subtype
  obtain ⟨β,G,hβ,hG,he⟩ := H.generic hv (Sigil.alpha φ S) (Sigil.scales φ S)
  have he' : F.toLinearMap.range = G.toLinearMap.range := SetLike.ext' he.symm
  rw [he']
  apply bounded_spans
  intro h
  obtain ⟨hf,hm⟩ := hG.levels h
  exact ⟨hf,hm.trans (Full.sum_bound e' Fintype.card_option hr hd
    (Fiber.Symbol.alpha_nodes φ S) (Or.inl hβ) (stencil_correct hb S φ) (range h))⟩
end Stage
end GpFruit
end
end
