import Conjectures.Goldbach.DswStepGammaProgression.GlobalRank

/- Mahler -/
section
noncomputable section
open GammaDwork GammaProg.Gauge Finset
open scoped Classical
namespace GammaProg.Mahler
variable {p a l i n : ℕ} [Fact p.Prime]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E] [IsUltrametricDist E]
variable {F X : E →L[ℂ_[p]] E}

lemma norm_q (p l : ℕ) [Fact p.Prime] : ‖((p^l:ℕ):ℂ_[p])‖ = ((p^l:ℕ):ℝ)⁻¹ := by
  rw [Nat.cast_pow,Nat.cast_pow,norm_pow,norm_p_padicComplex,inv_pow]

lemma factor_gap (ha : a < p^l) (hi : i < p^l) (he : a ≠ i) :
    ‖((p^l:ℕ):ℂ_[p])‖ < ‖(a:ℂ_[p]) - i‖ := by
  have hne : (a:ℤ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  have h := Freq.integer_product (p:=p) _ hne
  have hl : ‖(((a:ℤ)-i:ℤ):ℂ)‖ < ((p^l:ℕ):ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |(a:ℤ)-i| < (p^l:ℕ) by rw [abs_lt];omega)
  rw [norm_q]
  have hq : 0 < ((p^l:ℕ):ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos l
  rw [← one_div,div_lt_iff₀ hq]
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at h
  exact h.trans_lt (mul_lt_mul_of_pos_left hl (norm_pos_iff.mpr (sub_ne_zero.mpr
    (by exact_mod_cast he))))

def digit (X : E →L[ℂ_[p]] E) (q a : ℕ) := (q:ℂ_[p]) • X + (a:ℂ_[p]) • (1 : E →L[ℂ_[p]] E)

lemma op_ultra (A B : E →L[ℂ_[p]] E) : ‖A+B‖ ≤ max ‖A‖ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  change ‖A x+B x‖ ≤ _
  rw [max_mul_of_nonneg _ _ (norm_nonneg x)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (A.le_opNorm x) (B.le_opNorm x))

lemma small_factor (hX : ‖X‖ ≤ 1) (ha : a < p^l) (hi : i < p^l) :
    ‖digit X (p^l) a - (i:ℂ_[p]) • 1‖ ≤ ‖((a+p^l-i:ℕ):ℂ_[p])‖ := by
  have hx : ‖((p^l:ℕ):ℂ_[p]) • X‖ ≤ ‖((p^l:ℕ):ℂ_[p])‖ :=
    (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hX)
  have hl : ‖((a:ℂ_[p])-i) • (1:E →L[ℂ_[p]] E)‖ ≤ ‖(a:ℂ_[p])-i‖ :=
    by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (show ‖(1:E →L[ℂ_[p]] E)‖ ≤ 1 from ContinuousLinearMap.norm_id_le)
  rw [digit,add_sub_assoc,← sub_smul,Nat.cast_sub (by omega),Nat.cast_add,add_sub_right_comm]
  refine (op_ultra _ _).trans (max_le ?_ ?_)
  · by_cases he : a = i
    · simpa only [he,sub_self,zero_add] using hx
    rw [norm_add_eq_of_norm_lt (factor_gap ha hi he)]
    exact hx.trans (factor_gap ha hi he).le
  · by_cases he : a = i
    · rw [he,sub_self,zero_smul,norm_zero]
      exact norm_nonneg _
    rw [norm_add_eq_of_norm_lt (factor_gap ha hi he)]
    exact hl

lemma factorial_bound (hX : ‖X‖ ≤ 1) (ha : a < p^l) (hn : n ≤ p^l) :
    ‖fall (digit X (p^l) a) n‖ ≤ ‖(n.factorial:ℂ_[p])‖ := by
  have hh : ‖fall (digit X (p^l) a) n‖ ≤ ‖((a+p^l).descFactorial n:ℂ_[p])‖ := by
    induction n with
    | zero =>
      rw [fall,Nat.descFactorial_zero,Nat.cast_one,norm_one (α:=ℂ_[p])]
      exact ContinuousLinearMap.norm_id_le
    | succ i ih =>
      rw [fall,Nat.descFactorial_succ,Nat.cast_mul,norm_mul (α:=ℂ_[p])]
      exact (norm_mul_le _ _).trans (mul_le_mul (small_factor hX ha hn) (ih (by omega))
        (norm_nonneg _) (norm_nonneg _))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,norm_mul (α:=ℂ_[p])] at hh
  exact hh.trans (mul_le_of_le_one_right (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _))

def weight (X : E →L[ℂ_[p]] E) (n : ℕ) :=
  (n.factorial:ℂ_[p])⁻¹ • fall X n

lemma weight_bound (hX : ‖X‖ ≤ 1) (ha : a < p^l) (hn : n ≤ p^l) :
    ‖weight (digit X (p^l) a) n‖ ≤ 1 := by
  have hn' : (n.factorial:ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [weight,norm_smul,norm_inv,← div_eq_inv_mul]
  exact (div_le_one (norm_pos_iff.mpr hn')).mpr (factorial_bound hX ha hn)

lemma pass (hf : ∀ v, F (X v) = digit X (p^l) a (F v)) (n : ℕ) (v : E) :
    F (weight X n v) = weight (digit X (p^l) a) n (F v) := by
  have h (n) : F (fall X n v) = fall (digit X (p^l) a) n (F v) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [fall_succ,map_sub,map_smul,hf,ih,fall_succ]
  unfold weight
  rw [smul_apply,map_smul,h,smul_apply]

variable {z : ℂ_[p]} {φ : E →L[ℂ_[p]] ℂ_[p]} {j b : ℕ}

structure Branch (X : E →L[ℂ_[p]] E) (l : ℕ) (F : E →L[ℂ_[p]] E) : Prop where
  short : ‖F‖ ≤ 1
  digit_action : ∃ a < p^l, ∀ v, F (X v) = digit X (p^l) a (F v)

lemma Branch.comp {G : E →L[ℂ_[p]] E} (hf : Branch X l F) (hg : Branch X j G) :
    Branch X (l+j) (G.comp F) := by
  refine ⟨(G.opNorm_comp_le F).trans ((mul_le_of_le_one_left (norm_nonneg _) hg.short).trans hf.short),?_⟩
  obtain ⟨a,ha,hF⟩ := hf.digit_action
  obtain ⟨c,hc,hG⟩ := hg.digit_action
  refine ⟨a + p^l*c,?_,fun v => ?_⟩
  · rw [pow_add]
    exact (Nat.add_lt_add_right ha _).trans_le (by
      rw [add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hc)
  simp only [ContinuousLinearMap.comp_apply,hF,digit,add_apply,
    smul_apply,one_apply_eq_self,map_add,map_smul,hG,Nat.cast_add,Nat.cast_mul,pow_add]
  module

def Expansion (X : E →L[ℂ_[p]] E) (l : ℕ) (φ : E →L[ℂ_[p]] ℂ_[p]) (z : ℂ_[p]) :=
  ∃ (I : Type) (_ : Fintype I) (F : I → E →L[ℂ_[p]] E),
    (∀ i, Branch X l (F i)) ∧ ∀ v, z * φ v = ∑ i, φ (F i v)

lemma Expansion.comp {w : ℂ_[p]} (h : Expansion X l φ z) (k : Expansion X j φ w) :
    Expansion X (l+j) φ (w*z) := by
  obtain ⟨I,hI,F,hf,hz⟩ := h
  obtain ⟨J,hJ,G,hg,hw⟩ := k
  refine ⟨I × J,inferInstance,fun i => (G i.2).comp (F i.1),
    fun i => (hf i.1).comp (hg i.2),fun v => ?_⟩
  rw [mul_assoc,hz,mul_sum,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => hw _

lemma Expansion.iterate (h : Expansion X b φ z) (j : ℕ) : Expansion X (b*j) φ (z^j) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    refine ⟨Unit,inferInstance,fun _ => 1,fun _ => ⟨ContinuousLinearMap.norm_id_le,
      0,by simp,fun v => ?_⟩,fun v => ?_⟩ <;> simp [digit]
  | succ j ih =>
    rw [Nat.mul_succ,pow_succ']
    exact ih.comp h

lemma Expansion.estimate (h : Expansion X l φ z) (hX : ‖X‖ ≤ 1) (hn : n ≤ p^l) (v : E) :
    ‖z * φ (weight X n v)‖ ≤ ‖φ‖ * ‖v‖ := by
  obtain ⟨I,hI,F,hf,hz⟩ := h
  rw [hz]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  obtain ⟨a,ha,h⟩ := (hf i).digit_action
  rw [pass h]
  refine (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((weight _ _).le_of_opNorm_le (weight_bound hX ha hn) _).trans
    (by rw [one_mul];simpa only [one_mul] using (F i).le_of_opNorm_le (hf i).short v)

lemma Expansion.moment (h : Expansion X b φ z) (hz : z ≠ 0) (hX : ‖X‖ ≤ 1)
    (hn : n ≤ p^(b*j)) : ‖φ.comp (weight X n)‖ ≤ ‖φ‖ * (‖z‖⁻¹)^j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [ContinuousLinearMap.comp_apply, mul_right_comm,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hz) _),mul_comm _ (‖z‖^j),← norm_pow,← norm_mul]
  exact (h.iterate j).estimate hX hn v

lemma Expansion.polynomial (h : Expansion X b φ z) (hz : z ≠ 0) (hX : ‖X‖ ≤ 1) (hb : 0 < b) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖φ.comp (weight X n)‖ ≤ C * n ^ k := by
  have hq := one_lt_pow₀ (Fact.out : p.Prime).one_lt hb.ne'
  have hq' : (1:ℝ) < (p^b:ℕ) := by exact_mod_cast hq
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (‖z‖⁻¹) hq'
  refine ⟨‖φ‖ * ‖z‖⁻¹,k,by positivity,fun n hn => ?_⟩
  have hl : n ≤ p^(b*((Nat.log (p^b) n).succ)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self hq n).le
  refine (h.moment hz hX hl).trans ?_
  rw [pow_succ',← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hk.le _).trans ?_
  rw [pow_right_comm]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self (p^b) hn.ne') _

open Filter Topology
lemma Expansion.decay (h : Expansion X b φ z) (hz : z ≠ 0) (hX : ‖X‖ ≤ 1) (hb : 0 < b)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < 1) :
    Tendsto (fun n : ℕ => ‖φ.comp (weight X n)‖ * r^n) atTop (𝓝 0) := by
  obtain ⟨C,k,hC,hb'⟩ := h.polynomial hz hX hb
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k hr hl).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb' n hn) (pow_nonneg hr _)
end Mahler
end GammaProg
end
end

/- EigenDigit -/
section
noncomputable section
namespace GpFruit.Stage
open Finset Equiv GammaDwork GammaProg GammaProg.Mahler Silent.Tate Digits
open scoped Classical
variable {p n d k : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
variable {φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]} {z : ℂ_[p]}

def Direct (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B)
    (S : Stage p B) (φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p]) :=
  (∀ x, project e p B 0 x = 0 → φ x = 0) ∧ (∀ i x, φ (diff A hb S 0 i x) = 0)

lemma of_edges (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)
    (φ : Sheet p A B 0 →L[ℂ_[p]] ℂ_[p])
    (hp : ∀ x, project e p B 0 x = 0 → φ x = 0) (he : ∀ i x, φ (diff A hb S 0 i x) = 0) :
    Direct e hb S φ := ⟨hp,he⟩

lemma Direct.trim_fix (h : Direct e hb S φ) (x : Sheet p A B 0) :
    φ (trim p A B 0 x) = φ x :=
  sub_eq_zero.mp ((map_sub φ _ _).symm.trans (h.1 _ (by rw [map_sub,project_trim,sub_self])))

variable [LinearOrder (Option B)] [NeZero n]
variable (hp : 2 ≤ p)

def piece (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B)
    (h : Move S S n 1) (a : Darts (p^n) (∅ : Finset (Option B))) : Maps p A B 0 0 :=
  ink S.scalar 1 ∅ (Grid.digits a.val) •
    Drift.allRows A (Drift.cartier p 1 (p^n) (Grid.digits a.val))
      (selected hp hb h (available (card_empty (α:=Option B))) card_empty a).base

lemma short_piece (hb : 1 ≤ Fintype.card B) (h : Move S S n 1)
    (a : Darts (p^n) (∅ : Finset (Option B))) (i : Option B) :
    Branch (mulVar i) n (piece hp A hb h a) := by
  unfold piece
  refine ⟨?_,Grid.digits a.val i,(a.val i).isLt,fun x => ?_⟩
  · rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_ink (scalar_le S) _ _ _)).trans ?_
    exact Drift.allRows_bound _ _ (norm_base hb _ hp _)
  have he := Drift.allRows_var A (Drift.cartier p 1 (p^n) (Grid.digits a.val))
    (selected hp hb h (available (card_empty (α:=Option B))) card_empty a).base i x
  rw [smul_apply,he,smul_add]
  simp only [digit,add_apply,smul_apply,one_apply_eq_self,Drift.cartier,Perm.one_apply,map_smul]
  module

lemma Direct.expand (h : Direct e hb S φ) (hs : Move S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) (i : Option B) :
    Expansion (mulVar i) n φ z := by
  refine ⟨_,inferInstance,piece hp A hb hs,fun a => short_piece hp hb hs a i,fun x => ?_⟩
  rw [← he,transfer_eq A hp hb hs card_empty]
  simp only [blend,sum_apply,smul_apply,map_sum,piece,map_smul,
    branch,fanout,ContinuousLinearMap.comp_apply,h.trim_fix]
  exact sum_congr Orbit.agree (fun _ _ => rfl)

lemma Direct.moments (h : Direct e hb S φ) (hs : Move S S n 1)
    (he : ∀ x, φ (transfer A hp hb S S n 1 0 ∅ x) = z * φ x) (hz : z ≠ 0)
    (i : Option B) :
    ∃ (C : ℝ) (l : ℕ), 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ‖φ.comp (Mahler.weight (mulVar i) m)‖ ≤ C * m ^ l := by
  apply (h.expand hp hs he i).polynomial hz _ (NeZero.pos n)
  exact WeightedC0.norm_mkCLM_le _ _ _ _
end Stage
end GpFruit
end
end

/- Dual -/
section
noncomputable section
open Finset Module GammaDwork
open scoped Classical
namespace GpFruit.Nuclear
variable {p N m : ℕ} [Fact p.Prime] {z : ℂ_[p]} {R : ℝ}

theorem Witness.dual {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ_[p] X]
    {T : Module.End ℂ_[p] X} (h : Witness T z m) (hm : 0 < m)
    (hn : Within (⊤ : Submodule ℂ_[p] X) N) :
    ∃ φ : X →L[ℂ_[p]] ℂ_[p], φ ≠ 0 ∧ ∀ x, φ (T x) = z⁻¹ * φ x := by
  obtain ⟨hf,_⟩ := hn
  let _ : FiniteDimensional ℂ_[p] X :=
    FiniteDimensional.of_injective (LinearMap.id.codRestrict
      (⊤ : Submodule ℂ_[p] X) (fun _ => Submodule.mem_top))
        (fun _ _ he => congrArg Subtype.val he)
  obtain ⟨W,hW,_,hl,hw⟩ := h
  have hg : T.HasGenEigenvalue z⁻¹ (finrank ℂ_[p] X) := by
    change T.genEigenspace z⁻¹ _ ≠ ⊥
    rw [← T.maxGenEigenspace_eq_genEigenspace_finrank]
    intro he
    rw [he] at hl
    rw [eq_bot_iff.mpr hl,finrank_bot] at hw
    omega
  have he : (T - z⁻¹ • 1).ker ≠ ⊥ := by
    rw [← Module.End.eigenspace_def]
    exact Module.End.hasEigenvalue_of_hasGenEigenvalue hg
  have hr : (T - z⁻¹ • 1).range.dualAnnihilator ≠ ⊥ :=
    fun hr => he (LinearMap.ker_eq_bot_iff_range_eq_top.mpr
      (Submodule.dualAnnihilator_eq_bot_iff.mp hr))
  obtain ⟨f,hs,hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  refine ⟨f.toContinuousLinearMap,fun h => hf (congrArg ContinuousLinearMap.toLinearMap h),fun x => ?_⟩
  have hv := (Submodule.mem_dualAnnihilator _).mp hs _ ⟨x,rfl⟩
  change f (T x - z⁻¹ • x) = 0 at hv
  rw [map_sub,map_smul,sub_eq_zero,smul_eq_mul] at hv
  exact hv

namespace Cube.Data
open Flat Rank.Tate
variable {J : Type} [Fintype J] [LinearOrder J] {X : ℕ → Type} (C : Data p J X)

lemma commute_origin (x : Ball p (X 0)) :
    C.total.endOp 0 (C.baseF x) = C.baseF (C.T 0 ∅ x) := by
  change C.baseK.mkQ (C.fullOp 0 (put (origin J) x)) =
    C.baseK.mkQ (put (origin J) (C.T 0 ∅ x))
  have hh := C.move (origin J) (put (origin J) x)
  rw [origin_eq (facePerm C.π 0 (origin J)),get_put] at hh
  rw [← put_origin (C.fullOp 0 (put (origin J) x)),hh]
  rfl

theorem positive_dual (j : J) (hN : Within (⊤ : Submodule ℂ_[p] C.baseSpace) N)
    (hr : 0 < R) (hl : C.High false R) (hq : C.High true R) (hz : z ≠ 0)
    (ht : 1 < ‖z⁻¹‖ * R) (hm : 0 < C.total.folded.even.dim z - C.total.folded.odd.dim z) :
    ∃ φ : Ball p (X 0) →L[ℂ_[p]] ℂ_[p], φ ≠ 0 ∧
      (∀ x, C.proj 0 x = 0 → φ x = 0) ∧ (∀ i x, φ (C.D 0 i x) = 0) ∧
      ∀ x, φ (C.T 0 ∅ x) = z⁻¹ * φ x := by
  have hc := C.baseK_closed
  have hw : Witness (C.total.endOp 0) z (C.total.folded.localChain z).hdim :=
    C.total.bottom_witness 0 (C.kill_rest j hr hl hq) hz ht
  have hw' : Witness (X:=C.baseSpace) (C.total.endOp 0) z (C.total.folded.localChain z).hdim := hw
  obtain ⟨f,hf,he⟩ := hw'.dual (hm.trans_le (C.total.folded.local_euler hz)) hN
  refine ⟨f.comp C.baseF,?_,?_,?_,?_⟩
  · intro h
    apply hf
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := C.baseF_onto y
    exact DFunLike.congr_fun h x
  · intro x hx
    rw [ContinuousLinearMap.comp_apply,C.baseF_zero _ hx,map_zero]
  · intro i x
    rw [ContinuousLinearMap.comp_apply,C.baseF_edge,map_zero]
  intro x
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← C.commute_origin]
  exact he (C.baseF x)
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- LiftPositive -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]
variable {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} {z : ℂ_[p]}


open GpFruit.Rank.Tate
open GpFruit.Digits (send)
lemma scalar_iterate {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} (C : Data p J X)
    (φ : Ball p (X 0) →L[ℂ_[p]] ℂ_[p])
    (he : ∀ x, φ (C.T 0 ∅ x) = z * φ x) (m : ℕ) (x : Ball p (X 0)) :
    φ (C.iterate 0 ∅ m x) = z ^ m * φ x := by
  induction m with
  | zero => rw [Data.iterate,pow_zero,one_mul];rfl
  | succ m ih =>
    have hh : send (C.π^m) (∅ : Finset J) = ∅ := by simp [send]
    rw [Data.iterate,hh,ContinuousLinearMap.comp_apply,he,ih,pow_succ',mul_assoc]

theorem to_witness (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (signal b n d τ x y) r a c) (hz : z ∈ r) (ha : 0 < a z)
    (hw : Limited p b (n-(t+1)) z) :
    let S := place h.distinct y 0
    ∃ φ : Stage.Sheet p (Positions n d) (Fin t) 0 →L[ℂ_[p]] ℂ_[p],
      φ ≠ 0 ∧ Stage.Direct (Equiv.refl (Positions n d)) ht S φ ∧
      ∀ v, φ (Stage.transfer _ hp ht S S (b*D) 1 0 ∅ v) = z^D * φ v := by
  let C := board n d hp ht h
  let w := z⁻¹ * sign p τ n
  have hm : 0 < C.total.folded.even.dim w - C.total.folded.odd.dim w := by
    rw [((signed h hp ht hd (by omega : d < n)).orders hd₀ hz).1,scale_dim,scale_dim] at ha
    exact ha
  have hl : 1 < ‖w⁻¹‖ * GpFruit.radius p (n-(t+1))^b := by
    unfold w
    rw [norm_inv,norm_mul,norm_inv,sign_norm,mul_one,inv_inv]
    exact hw
  have hb := Stage.ground_bound ht (place h.distinct y 0)
    (r:=n) (d:=d) (Equiv.refl (Positions n d)) (prior_stage h)
    (by simpa) (by simpa) C rfl rfl
  have hall := board_high hp ht h (by omega : d ≤ n) hn
  obtain ⟨φ,hφ,hk,hdiff,he⟩ := C.positive_dual none hb (pow_pos (GpFruit.radius_pos _ _) _)
    (hall false) (hall true) (mul_ne_zero (inv_ne_zero hw.ne) (sign_ne _ _ _)) hl hm
  exact ⟨φ,hφ,Stage.of_edges _ ht _ φ hk hdiff,by
    intro v
    have hi := scalar_iterate C φ he D v
    have hm' := (board_runs (n:=n) (d:=d) hp ht h D).iter 0 ∅ rfl
    change (board n d hp ht (h.power D)).T 0 ∅ = C.iterate 0 ∅ D at hm'
    rw [← hm',inv_pow,show w^D = (z^D)⁻¹ by unfold w; rw [mul_pow,
      sign_split p n hD,mul_one,inv_pow],inv_inv] at hi
    change φ (Stage.transfer _ hp ht (place h.distinct y 0) (place h.distinct y 0)
      (b*D) (rotate (τ^D)) 0 ∅ v) = _ at hi
    rwa [show rotate (τ^D) = 1 by ext i; simp [hD,rotate,permCongr_apply]] at hi⟩

open GpFruit.Silent.Tate

theorem lift_moments (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hd : d < t) (hn : t+1 ≤ n) (hD : τ^D = 1)
    (hd₀ : PowerData (signal b n d τ x y) r a c) (hz : z ∈ r) (ha : 0 < a z)
    (hw : Limited p b (n-(t+1)) z) :
    let S := place h.distinct y 0
    ∃ φ : Stage.Sheet p (Positions n d) (Fin t) 0 →L[ℂ_[p]] ℂ_[p],
      φ ≠ 0 ∧ Stage.Direct (Equiv.refl (Positions n d)) ht S φ ∧
      (∀ v, φ (Stage.transfer _ hp ht S S (b*D) 1 0 ∅ v) = z^D * φ v) ∧
      ∀ i : Option (Fin t), ∃ (C : ℝ) (l : ℕ), 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
        ‖φ.comp (Mahler.weight (mulVar i) m)‖ ≤ C * m ^ l := by
  obtain ⟨φ,hφ,hv,he⟩ := to_witness hp ht h hd hn hD hd₀ hz ha hw
  have hs := (place_cycle (h.power D).based).move
  rw [show rotate (τ^D) = 1 by ext i; simp [hD,rotate,permCongr_apply]] at hs
  exact ⟨φ,hφ,hv,he,hv.moments hp hs he (pow_ne_zero D hw.ne)⟩
end Labels
end GammaProg
end
end
