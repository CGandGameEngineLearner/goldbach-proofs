import Conjectures.Goldbach.DswStepGammaProgression.GaugeRows
import Conjectures.Goldbach.DswStepGammaProgression.LevelRank

/- The shared-variable tensor product at the bottom. -/
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Silent.Tate
variable {p : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B]
variable {π : Perm (Option B)} {q : ℂ_[p]} {a : Option B → ℂ_[p]}
variable {L : Operator p (Option B) (Option B)}

def mix (x : Family p A B) := diagonal (Rank.Tensor.combine 1 x)

lemma mix_common (π : Perm (Option B)) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U : A → Operator p (Option B) (Option B)) (e : A → Option B) :
    common 1 π hq ha U (basis p e 0) = mix (fun i => U i (basis p (e i) 0)) := by
  rw [common,branch_constant]
  rfl

lemma mix_apply (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hl : Semilinear L π q a)
    (x : Family p A B) :
    cross A π hq ha L (mix x) = mix (fun i => L (x i)) := by
  let U (i : A) := branch π hq ha (fun _ : Option B => x i)
  have hu (i) : Semilinear (U i) π q a := branch_semilinear _ _ _ _
  let e := fun _ : A => (none : Option B)
  have he : common 1 π hq ha U (basis p e 0) = mix x := by
    rw [mix_common]
    simp only [U,branch_constant]
  rw [cross_common,← he,← ContinuousLinearMap.comp_apply,
    common_comp 1 1 hq ha (fun _ => hl) hq ha hu,one_mul,mix_common]
  simp only [U,ContinuousLinearMap.comp_apply,branch_constant]

lemma mix_basis (e : A → Option B) (m : (A × Option B) →₀ ℕ) :
    mix (fun i => basis p (e i) (rowExp (1:Perm A) m i)) =
      diagonal (basis p e m) := by
  apply congrArg diagonal
  apply WeightedC0.ext
  intro y
  exact (Factors.one (p:=p) (e,m) y).symm

lemma mix_onto [Nonempty A] (e : A → Option B) (m : Option B →₀ ℕ) :
    ∃ x : Family p A B, (∀ i, ‖x i‖ ≤ 1) ∧ mix x = basis p e m := by
  obtain ⟨i⟩ := ‹Nonempty A›
  refine ⟨fun j => basis p (e j) (rowExp (1:Perm A) (m.mapDomain (Prod.mk i)) j),
    fun j => (basis_norm _ _).le,?_⟩
  rw [mix_basis,← rename_basis,diagonal_section]

lemma mix_zero [Nonempty A] : mix (fun _ : A => (0 : Coeffs p (Option B) (Option B))) = 0 := by
  have he : Rank.Tensor.combine (1:Perm A) (fun _ => (0 : Coeffs p (Option B) (Option B))) = 0 := by
    apply WeightedC0.ext
    rintro ⟨e,m⟩
    change ∏ i : A, (0:Coeffs p (Option B) (Option B)) (e i,rowExp (1:Perm A) m i) = 0
    simp
  rw [mix,he,map_zero]

lemma mix_project (x y : Family p A B)
    (h : ∀ i, ∃ z, x i - y i = columnBoundary p B z) :
    Fiber.Shell.P p A none (mix x) = Fiber.Shell.P p A none (mix y) := by
  letI := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  rw [← sub_eq_zero,← map_sub,Fiber.Shell.P_zero]
  apply Fiber.Shell.W_rel
  rw [← shift_zero (mix x - mix y)]
  refine change_all x y h ?_ _
  intro i z
  rw [rowBoundary_eq]
  exact Fiber.Shell.insert_mem _ _

lemma product_close {κ : ℝ} (hk : 0 ≤ κ) (s : Finset A) (f g : A → ℂ_[p])
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1)
    (h : ∀ i, ‖f i - g i‖ ≤ κ) : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ κ := by
  induction s using Finset.induction with
  | empty => rw [prod_empty,prod_empty,sub_self,norm_zero]; exact hk
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,← sub_add_sub_cancel _ (f a * ∏ i ∈ s, g i),
      ← mul_sub,← sub_mul]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul,norm_mul,norm_prod]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (hf a)).trans ih)
      ((mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => hg i))).trans (h a))

lemma mix_close {κ : ℝ} (hk : 0 ≤ κ) {x y : Family p A B}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (he : ∀ i, ‖x i - y i‖ ≤ κ) :
    ‖mix x - mix y‖ ≤ κ := by
  rw [mix,mix,← map_sub]
  apply (WeightedC0.norm_le_iff hk).mpr
  rintro ⟨e,n⟩
  rw [PosReal.one_val,mul_one]
  apply diagonal_le hk
  intro m _
  let v := rowExp (1:Perm A) m
  change ‖(∏ i, x i (e i,v i)) - ∏ i, y i (e i,v i)‖ ≤ _
  exact product_close hk _ _ _
    (fun i => (Rank.Tate.term_norm _ _).trans (hx i))
    (fun i => (Rank.Tate.term_norm _ _).trans (hy i))
    (fun i => (Rank.Tate.term_norm (x i - y i) (e i,v i)).trans (he i))

end GpFruit.Silent.Tate


namespace GpFruit.Stage
open Silent.Tate (mix mix_close mix_project mix_onto mix_zero)
open Raw.Canonical.Gauge (err err_lt err_pos pair approximate_pair)
open Digits
variable {p : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
variable {S D : Stage p B}
variable (hb : 1 ≤ Fintype.card B) (h : Move S D 2 1)

abbrev Dart (p : ℕ) (B : Type) := Darts (p*p) (∅ : Finset (Option B))

def blank (p : ℕ) [Fact p.Prime] (B : Type) : Dart p B :=
  ⟨fun _ => ⟨0,Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : p.Prime).pos⟩,
    fun _ h => (notMem_empty _ h).elim⟩

lemma blank_iff (a : Dart p B) : Grid.digits a.val = 0 ↔ a = blank p B := by
  constructor
  · intro he
    exact Subtype.ext (funext fun i => Fin.ext (congrFun he i))
  rintro rfl
  rfl

def startBack (hb : 1 ≤ Fintype.card B) (S : Stage p B) :=
  Rank.Tate.extend (panel hb S 0 (Nat.zero_le _)).split.back

lemma read_inverse (S : Stage p B) (x : Free p B 0) :
    read hb S 0 (Nat.zero_le _) (startBack hb S (read hb S 0 (Nat.zero_le _) x)) =
      read hb S 0 (Nat.zero_le _) x := read_fixed hb S _ _ (read_live hb S _ _)

lemma read_unit (S : Stage p B) {x : Free p B 0} (hn : ‖x‖ ≤ 1) :
    ‖read hb S 0 (Nat.zero_le _) x‖ ≤ 1 :=
  ((read hb S 0 (Nat.zero_le _)).le_opNorm _).trans
    (mul_le_one₀ (Rank.Tate.norm_extend _) (norm_nonneg _) hn)

abbrev firstBoard (a : Dart p B) := pairBoard hb h card_empty a

lemma one_approx (x : Free p B 0) (hn : ‖x‖ ≤ 1) :
    ∃ y : Free p B 0, ∀ a : Dart p B,
      ‖read hb D 0 (Nat.zero_le _) ((firstBoard hb h a).base y) -
        read hb D 0 (Nat.zero_le _) (if a = blank p B then x else 0)‖ ≤ err p := by
  let z := read hb D 0 (Nat.zero_le _) x
  have hz : ‖D.encode 0 z‖ ≤ 1 := ((D.encode 0).le_opNorm _).trans
    (mul_le_one₀ (D.encode_norm 0) (norm_nonneg _) (read_unit hb D hn))
  obtain ⟨v,hv,he⟩ := approximate_pair S.coeff (D.encode_live 0 z) hz
  refine ⟨startBack hb S (Float.proj S.chart 0 v),fun a => ?_⟩
  have hh := he (Grid.digits a.val) (fun i => (a.val i).isLt)
  simp only [blank_iff] at hh
  have hh' := ((D.decode 0).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (D.decode_norm 0)).trans hh)
  rw [map_sub,apply_ite (D.decode 0),map_zero,D.decode_encode (read_live hb D _ x)] at hh'
  rw [firstBoard,pairRead,startBack,read_fixed hb S _ _ (Float.projected _ _ _),
    route_apply h (Raw.Canonical.Gauge.legal_zero (a:=Grid.digits a.val) (fun j => (a.val j).isLt)) hv,apply_ite (read hb D 0 _),map_zero]
  exact hh'

lemma small_lift (D : Stage p B) (x y : Free p B 0) (hn : ‖x‖ ≤ 1)
    (hxy : ‖read hb D 0 (Nat.zero_le _) y - read hb D 0 (Nat.zero_le _) x‖ ≤ err p) :
    ∃ z : Free p B 0, read hb D 0 (Nat.zero_le _) y = read hb D 0 (Nat.zero_le _) z ∧
      ‖z‖ ≤ 1 ∧ ‖z-x‖ ≤ err p := by
  let L := startBack hb D
  let v := read hb D 0 (Nat.zero_le _) y - read hb D 0 (Nat.zero_le _) x
  have hv : ‖L v‖ ≤ err p := (L.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Rank.Tate.norm_extend _)).trans hxy)
  refine ⟨L v + x,?_,(WeightedC0.norm_add_le_max _ _).trans (max_le
    (hv.trans (err_lt p).le) hn),by rw [add_sub_cancel_right];exact hv⟩
  simp only [v,L,map_add,map_sub,read_inverse,sub_add_cancel]

lemma trim_equal (D : Stage p B) (x y : A → Free p B 0)
    (h : ∀ i, read hb D 0 (Nat.zero_le _) (x i) = read hb D 0 (Nat.zero_le _) (y i)) :
    trim p A B 0 (mix x) = trim p A B 0 (mix y) :=
  mix_project x y (fun i => read_rel hb D _ (h i))

lemma spread_mix (a : Dart p B) (x : A → Free p B 0) :
    spreadPair hb h A card_empty a (mix x) =
    trim p A B 0 (mix (fun i => (firstBoard hb h a).base (x i))) := by
  let f := Drift.cartier p 1 (p*p) (Grid.digits a.val)
  exact congrArg (trim p A B 0)
    (Silent.Tate.mix_apply f.hp f.hd (firstBoard hb h a).base_var x)

lemma approx_spread [Nonempty A] (x : A → Free p B 0) (hn : ∀ i, ‖x i‖ ≤ 1) :
    ∃ y : A → Free p B 0, ∀ a : Dart p B,
      ‖spreadPair hb h A card_empty a (mix y) -
        (if a = blank p B then trim p A B 0 (mix x) else 0)‖ ≤ err p := by
  choose y hy using fun i => one_approx hb h (x i) (hn i)
  refine ⟨y,fun a => ?_⟩
  let w := fun i => if a = blank p B then x i else 0
  have hw (i) : ‖w i‖ ≤ 1 := by
    unfold w
    split
    · exact hn i
    simp
  choose z hz hz' hh using fun i => small_lift hb D (w i) _ (hw i) (hy i a)
  have hm : (if a = blank p B then trim p A B 0 (mix x) else 0) = trim p A B 0 (mix w) := by
    by_cases ha : a = blank p B
    · simp only [w,ha,ite_true]
    simp only [w,ha,ite_false]
    exact ((congrArg (trim p A B 0) (mix_zero (A:=A) (p:=p) (B:=B))).trans (map_zero _)).symm
  rw [spread_mix,trim_equal hb D _ z hz,hm]
  erw [← map_sub (trim p A B 0)]
  exact ((trim p A B 0).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (trim_norm _ _ _ _)).trans
      (mix_close (err_pos p).le hz' hw hh))


variable [LinearOrder (Option B)] [Nonempty A]

lemma weighted_close {I K : Type} [Fintype I] [DecidableEq I] (f : I → ℂ_[p]) (i : I)
    (T : Raw.Space p K) (U : I → Raw.Space p K) (hf : f i = 1) (hn : ∀ a, ‖f a‖ ≤ 1)
    (hy : ∀ a, ‖U a - (if a = i then T else 0)‖ ≤ err p) :
    ‖(∑ a, f a • U a) - T‖ ≤ err p := by
  have hg : (∑ a : I, f a • (if a = i then T else 0)) = T := by
    rw [sum_eq_single i]
    · rw [if_pos rfl,hf,one_smul]
    · intro a _ ha; rw [if_neg ha,smul_zero]
    · simp
  change ‖(∑ a : I, f a • U a) - T‖ ≤ _
  rw [← hg,← sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (err_pos p).le
  intro a _
  rw [← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hn a)).trans (hy a)

lemma blank_unit (S : Stage p B) :
    Digits.ink S.scalar 1 ∅ (Grid.digits (blank p B).val) = 1 := by
  change Digits.ink S.scalar 1 ∅ 0 = 1
  rw [Digits.ink,twist_one]
  simp

lemma blend_estimate {K J : Type} [Fintype J] [LinearOrder J] {q : ℕ}
    (β : J → ℂ_[p]) (hβ : ∀ i, ‖β i‖ ≤ 1) (I : Finset J)
    (T : Raw.Space p K) (U : Darts q I → Raw.Space p K) (i : Darts q I)
    (hi : Digits.ink β 1 I (Grid.digits i.val) = 1)
    (hy : ∀ a, ‖U a - (if a = i then T else 0)‖ ≤ err p) :
    ‖blend β 1 I U - T‖ ≤ err p :=
  weighted_close (fun a : Darts q I => Digits.ink β 1 I (Grid.digits a.val)) i T U hi
    (fun a => norm_ink hβ 1 I (Grid.digits a.val)) hy

omit [Nonempty A] in
lemma blend_close (S : Stage p B) (T : Sheet p A B 0)
    (U : Dart p B → Sheet p A B 0)
    (hy : ∀ a, ‖U a - (if a = blank p B then T else 0)‖ ≤ err p) :
    ‖blend S.scalar 1 ∅ U - T‖ ≤ err p := by
  refine blend_estimate (K:=Tiles A B 0) S.scalar S.scalar_le ∅ T U (blank p B) (blank_unit S) ?_
  intro a
  by_cases h : a = blank p B
  · simpa only [h,ite_true] using hy a
  simpa only [h,ite_false] using hy a

omit [Nonempty A] in
lemma convert_apply (x : Sheet p A B 0) :
    convertRows hb h A x = blend S.scalar 1 ∅
      (fun a => spreadPair hb h A card_empty a x) := by
  simp only [convertRows,blend,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]

lemma approx_convert (i : Tiles A B 0) :
    ∃ y : Sheet p A B 0,
      ‖convertRows hb h A y - trim p A B 0 (Rank.Tate.basis p i)‖ ≤ err p := by
  obtain ⟨x,hx,he⟩ := mix_onto (p:=p) (show A → Option B from i.1) i.2
  obtain ⟨y,hy⟩ := approx_spread hb h x hx
  let T := trim p A B 0 (mix x)
  refine ⟨mix y,?_⟩
  have he' : trim p A B 0 (Rank.Tate.basis p i) = T := congrArg (trim p A B 0) he.symm
  let Y : Sheet p A B 0 := mix y
  change ‖convertRows hb h A Y - _‖ ≤ _
  rw [he',convert_apply]
  exact blend_close S T _ hy

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

lemma convert_rank (F : Sheet p A B 0 →L[ℂ_[p]] V) {n : ℕ}
    (ht : ∀ x, F (trim p A B 0 x) = F x)
    (hr : Nuclear.Within (F.comp (convertRows hb h A)).toLinearMap.range n) :
    Nuclear.Within F.toLinearMap.range n := by
  let Z := (F.comp (convertRows hb h A)).toLinearMap.range
  have hz : FiniteDimensional ℂ_[p] Z := hr.1
  have hc := Z.isClosed_of_finiteDimensional
  choose u hu using fun i : Tiles A B 0 => approx_convert hb h i
  let d := fun i => trim p A B 0 (Rank.Tate.basis p i) - convertRows hb h A (u i)
  have hd (i) : ‖d i‖ ≤ err p * PosReal.one.val := by
    unfold d
    rw [norm_sub_rev,PosReal.one_val,mul_one]
    exact hu i
  let D₀ : Maps p A B 0 0 := WeightedC0.mkCLM d _ (err_pos p).le hd
  have hn : ‖D₀‖ < 1 := (WeightedC0.norm_mkCLM_le d _ (err_pos p).le hd).trans_lt (err_lt p)
  let E := 1 - D₀
  have hm (i : Tiles A B 0) : F (E (Rank.Tate.basis p i)) ∈ Z := by
    have he : D₀ (Rank.Tate.basis p i) = d i := mk_points _ _ _ _
    refine ⟨u i,?_⟩
    change F (convertRows hb h A (u i)) = F (Rank.Tate.basis p i - D₀ (Rank.Tate.basis p i))
    rw [he]
    unfold d
    rw [map_sub,map_sub,ht,sub_sub_cancel]
  have hm' (x : Sheet p A B 0) : F (E x) ∈ Z := by
    have hs := (hasSum_points x).map (F.comp E) (F.comp E).continuous
    apply hc.mem_of_tendsto hs
    exact Filter.Eventually.of_forall fun s => Z.sum_mem fun i _ => by
      change F (E (x i • Rank.Tate.basis p i)) ∈ Z
      rw [map_smul,map_smul]
      exact Z.smul_mem _ (hm i)
  apply hr.sub
  rintro _ ⟨x,rfl⟩
  obtain ⟨w,hw⟩ := isUnit_one_sub_of_norm_lt_one hn
  have he : E ((↑w⁻¹ : Maps p A B 0 0) x) = x := by
    rw [show E = ↑w from hw.symm,← ContinuousLinearMap.mul_apply,Units.mul_inv]
    rfl
  rw [← he]
  exact hm' _

end GpFruit.Stage
end
