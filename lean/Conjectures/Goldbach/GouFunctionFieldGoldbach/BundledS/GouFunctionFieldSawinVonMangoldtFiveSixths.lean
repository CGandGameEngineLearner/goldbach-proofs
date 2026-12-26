import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Boost
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouSafeMathlibImports

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Wedge
section
/- Determinants under a one-step approximation by a finite test set. -/
section
noncomputable section
open Finset Equiv Matrix GammaDwork
open scoped Classical
namespace GpFruit.Mesh
variable {p n : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y]

abbrev Vec (p n : ℕ) [Fact p.Prime] := Fin n → ℂ_[p]
abbrev Mat (p n : ℕ) [Fact p.Prime] := Matrix (Fin n) (Fin n) ℂ_[p]

def line (A : Mat p n) (i : Fin n) : Vec p n →ₗ[ℂ_[p]] ℂ_[p] where
  toFun v := (A.updateRow i v).det
  map_add' := det_updateRow_add A i
  map_smul' a x := det_updateRow_smul A i a x

def DetBound (D : Vec p n → Prop) (M : ℝ) :=
  ∀ A : Mat p n, (∀ i, D (A i)) → ‖A.det‖ ≤ M

def Earns (D E : Vec p n → Prop) (S : Y → Vec p n) (r : ℝ) :=
  ∀ f : Vec p n →ₗ[ℂ_[p]] ℂ_[p], ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
    (∀ x, D x → ‖f x‖ ≤ M) → (∀ y, ‖f (S y)‖ ≤ N) →
      ∀ x, E x → ‖f x‖ ≤ max N (r*M)

lemma duplicate {A : Mat p n} {J : Finset (Fin n)} {S : Y → Vec p n}
    (hj : Fintype.card Y < J.card) (hy : ∀ i ∈ J, ∃ y, A i = S y) : A.det = 0 := by
  choose f hf using (fun i : J => hy i.val i.prop)
  have ht : Fintype.card Y < Fintype.card J := by rwa [Fintype.card_coe]
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f ht
  exact det_zero_of_row_eq (show i.val ≠ j.val from fun h => hij (Subtype.ext h))
    ((hf i).trans ((congrArg S he).trans (hf j).symm))

variable {D E : Vec p n → Prop} {S : Y → Vec p n} {r M : ℝ}

lemma induct_rows (hr : 0 ≤ r) (hr' : r ≤ 1) (hM : 0 ≤ M) (hd : DetBound D M)
    (he : Earns D E S r) (hs : ∀ y, D (S y))
    (I J : Finset (Fin n)) (hij : Disjoint I J) (A : Mat p n)
    (hi : ∀ i ∈ I, E (A i)) (hj : ∀ i ∈ J, ∃ y, A i = S y)
    (ho : ∀ i ∉ I, D (A i)) :
    ‖A.det‖ ≤ r^(I.card+J.card-Fintype.card Y)*M := by
  induction I using Finset.induction_on generalizing J A with
  | empty =>
    by_cases ht : Fintype.card Y < J.card
    · rw [duplicate ht hj,norm_zero]
      positivity
    rw [card_empty,zero_add,Nat.sub_eq_zero_of_le (le_of_not_gt ht),pow_zero,one_mul]
    exact hd A (fun i => ho i (notMem_empty _))
  | @insert i I hx ih =>
    rw [card_insert_of_notMem hx]
    have hm := disjoint_insert_left.mp hij
    let a := I.card+J.card-Fintype.card Y
    let b := I.card+1+J.card-Fintype.card Y
    have h1 (w : Vec p n) (hw : D w) (l : Fin n) (hl : l ∉ I) : D (A.updateRow i w l) := by
      by_cases h : l=i
      · simpa [h] using hw
      rw [updateRow_ne h]
      exact ho l (by simp [h,hl])
    have h2 (w : Vec p n) (l : Fin n) (hl : l ∈ I) : E (A.updateRow i w l) := by
      rw [updateRow_ne (show l ≠ i by rintro rfl;contradiction)]
      exact hi l (mem_insert_of_mem hl)
    have h3 (w : Vec p n) (l : Fin n) (hl : l ∈ J) : ∃ y, A.updateRow i w l = S y := by
      rw [updateRow_ne (show l ≠ i by rintro rfl;exact hm.1 hl)]
      exact hj _ hl
    have ha (w : Vec p n) (hw : D w) : ‖line A i w‖ ≤ r^a*M :=
      ih J hm.2 _ (h2 w) (h3 w) (h1 w hw)
    have hb (y : Y) : ‖line A i (S y)‖ ≤ r^b*M := by
      have hd' : Disjoint I (insert i J) := disjoint_insert_right.mpr ⟨hx,hm.2⟩
      have hv (l) (hl : l ∈ insert i J) : ∃ z, A.updateRow i (S y) l = S z := by
        rcases mem_insert.mp hl with rfl|hl
        · exact ⟨y,updateRow_self⟩
        exact h3 _ _ hl
      have hh := ih (insert i J) hd' _ (h2 (S y)) hv (h1 _ (hs y))
      rw [card_insert_of_notMem hm.1,show I.card+(J.card+1)-Fintype.card Y=b from by unfold b;omega] at hh
      exact hh
    have h := he (line A i) _ _ (by positivity : 0 ≤ r^a*M) (by positivity : 0 ≤ r^b*M)
      ha hb _ (hi i (mem_insert_self _ _))
    have hh : line A i (A i) = A.det := congrArg Matrix.det (updateRow_eq_self A i)
    rw [hh,← mul_assoc,← pow_succ'] at h
    exact h.trans (max_le le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hr hr' (by unfold a;omega)) hM))

theorem earn (hr : 0 ≤ r) (hr' : r ≤ 1) (hM : 0 ≤ M) (hd : DetBound D M)
    (he : Earns D E S r) (hs : ∀ y, D (S y)) :
    DetBound E (r^(n-Fintype.card Y)*M) := by
  intro A hA
  simpa using induct_rows hr hr' hM hd he hs univ ∅ (by simp) A
    (fun i _ => hA i) (by simp) (by simp)
end GpFruit.Mesh
end
end


/- Keep the unprojected rows through each step of Frobenius. -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Digits Rank.Tate
open Silent.Tate (cross_common reorder)
open Raw.Canonical (rate rate_pos rate_lt_one)

variable {p l d k : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D : Stage p B} {π : Perm (Option B)}
variable (A : Type) [Fintype A] (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B)
variable [NeZero l] (h : Move S D l π)

lemma travel_rows (f : Drift p (Option B)) {L : Lanes p B 0 0}
    (hf : f.affine L) (hq : ‖f.scale‖ ≤ rate p)
    (hl : Travel (rate p) (wordWeight (depth B 0)) L) :
    Travel (rate p) (Stage.weight A B 0) (Drift.allRows A f L) := by
  rw [Drift.allRows,cross_common]
  exact (Rank.Multi.both_cost (B:=fun _ : A => Seat B 0) 1 f.perm
    (rate_pos p).le (rate_lt_one p).le hq f.hd (fun _ => depth B 0)
    (fun _ => L) (fun _ => hl)).2

def uncut (a : Darts (p^l) (∅ : Finset (Option B))) : Maps p A B 0 0 :=
  Drift.allRows A (Drift.cartier p π (p^l) (Grid.digits a.val))
    (selected hp hb h (available (B:=B) (I:=∅) card_empty) card_empty a).base

lemma uncut_cost (a : Darts (p^l) (∅ : Finset (Option B))) :
    Travel (rate p) (Stage.weight A B 0) (uncut A hp hb h a) :=
  travel_rows A (f:=Drift.cartier p π (p^l) (Grid.digits a.val))
    (selected_var hp hb h _ card_empty a) (charge_le p l)
    (is_costed hb _ hp (selected hp hb h _ card_empty a))

lemma uncut_comm (a : Darts (p^l) (∅ : Finset (Option B))) (σ : Perm A) (x : Sheet p A B 0) :
    reorder σ (uncut A hp hb h a x) = uncut A hp hb h a (reorder σ x) :=
  by
    unfold uncut
    rw [← ContinuousLinearMap.comp_apply,Drift.allRows_reorder A σ
      (f:=Drift.cartier p π (p^l) (Grid.digits a.val))
      (selected_var hp hb h (available (B:=B) (I:=∅) card_empty) card_empty a)]
    rfl

variable [LinearOrder (Option B)]

def full (h : Move S D l π) : Maps p A B 0 0 :=
  blend S.scalar π ∅ (uncut A hp hb h)

lemma trimmed (x : Sheet p A B 0) :
    trim p A B 0 (full A hp hb h x) = Stage.transfer A hp hb S D l π 0 ∅ x := by
  rw [transfer_eq A hp hb h card_empty,full,blend,blend]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul]
  rfl

lemma full_comm (σ : Perm A) (x : Sheet p A B 0) :
    reorder σ (full A hp hb h x) = full A hp hb h (reorder σ x) := by
  simp only [full,blend,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    map_sum,map_smul,uncut_comm]

lemma full_cost :
    Travel (rate p) (Stage.weight A B 0) (full A hp hb h) := by
  unfold full blend
  exact Nuclear.branch_sum _ _ _ (fun _ _ => norm_ink (scalar_le S) _ _ _)
    (fun a _ => uncut_cost A hp hb h a)

def forward (h : Move S D l π) : Ground p d k B →L[ℂ_[p]] Ground p d k B := Stage.transfer (Loc d k) hp hb S D l π 0 ∅

lemma forward_rep {x : Ground p d k B} (hx : IntegralSym x) :
    ∃ y : Ground p d k B, Still y ∧ (∀ v w, ‖y (w,v)‖ ≤ rate p ^ v.degree) ∧
      ∀ F : Meter p d k B, Factors F → F (forward (d:=d) (k:=k) hp hb (S:=S) (D:=D) (l:=l) (π:=π) h x) = F y := by
  refine ⟨full (Loc d k) hp hb h x,?_,?_,?_⟩
  · intro σ
    exact (full_comm (Loc d k) hp hb h (roll d σ) x).trans
      (congrArg (full (Loc d k) hp hb h) (hx.1 σ))
  · intro v w
    refine output_bound (full (Loc d k) hp hb h) x (w,v) (pow_nonneg (rate_pos p).le _) ?_
    intro i
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ((term_norm x i).trans hx.2)) ?_
    have hw := full_cost (Loc d k) hp hb h i (w,v)
    rw [weight_zero] at hw
    exact hw
  intro F hf
  apply hf.eq
  erw [← project_trim (t:=0) (Equiv.refl (Loc d k)) (full (Loc d k) hp hb h x),trimmed (Loc d k) hp hb h x]
  rfl

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Digits Rank.Tate
open Raw.Canonical (rate rate_pos rate_lt_one)
variable {p d k s t n l m : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D G : Stage p B} {π τ : Perm (Option B)}
variable (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) [LinearOrder (Option B)]

abbrev Sensor (p d k n : ℕ) [Fact p.Prime] (B : Type) := Ground p d k B →L[ℂ_[p]] Vec p n

def Admissible (S : Stage p B) (T : Sensor p d k n B) : Prop :=
  ∀ f : Vec p n →ₗ[ℂ_[p]] ℂ_[p],
    Factors (f.toContinuousLinearMap.comp T) ∧ Kills hb S (f.toContinuousLinearMap.comp T)

def Inputs (T : Sensor p d k n B) (w : Vec p n) :=
  ∃ x, IntegralSym x ∧ T x = w

lemma blank (π : Perm (Option B)) : send π ∅ = ∅ :=
  card_eq_zero.mp (send_card π ∅)

lemma admissible_comp [NeZero l] {T : Sensor p d k n B} (h : Steps S D l π) (ht : Admissible hb D T) :
    Admissible hb S (T.comp (forward hp hb h.move)) := by
  intro f
  obtain ⟨hf,he⟩ := ht f
  let F := f.toContinuousLinearMap.comp T
  constructor
  · intro x hx
    apply hf
    change project _ _ _ _ (Stage.transfer (Loc d k) hp hb S D l π 0 ∅ x) = 0
    rw [project_transfer _ _ _ h.move card_empty,hx,map_zero]
  · intro i x
    have hh := h.chain (A:=Loc d k) hp hb 0 ∅ card_empty i (notMem_empty _) x
    simp only [blank,Fiber.Koszul.parity,filter_empty,card_empty,pow_zero,one_smul] at hh
    change F (Stage.transfer (Loc d k) hp hb S D l π 0 ∅ (Stage.diff _ hb S _ _ x)) = 0
    rw [hh]
    exact he _ _

lemma forward_comp [NeZero l] [NeZero m] (h : Move S D l π) (g : Move D G m τ) :
    forward (d:=d) (k:=k) hp hb (h.comp g) =
      (forward hp hb g).comp (forward hp hb h) := by
  unfold forward
  erw [transfer_comp (Loc d k) hp hb h g (I:=∅) card_empty,blank]
  rfl

lemma one_earn {h : ℕ} (ht : Fintype.card B = t) (hk : d+k = Fintype.card (Option B)+s)
    {T : Sensor p d k n B} (g : Move S D 1 π) (hv : Admissible hb D T)
    {b : ℕ → padicValSubring p} (ha : Apart (Sum.elim (points D) b)) :
    Earns (Inputs T) (Inputs (T.comp (forward hp hb g)))
      (fun z : TestIndex B d s t h => T (examples D b k z)) (rate p ^ (h+1)) := by
  rintro f M N hm hn hi ht' w ⟨x,hx,rfl⟩
  let F : Meter p d k B := f.toContinuousLinearMap.comp T
  obtain ⟨hf,he⟩ := hv f
  obtain ⟨y,hy,hc,hxy⟩ := forward_rep hp hb g hx
  change ‖F (forward hp hb g x)‖ ≤ _
  rw [hxy F hf]
  have him : ∀ u, IntegralSym u → ‖F u‖ ≤ M := fun u hu => hi (T u) ⟨u,hu,rfl⟩
  have hin : ∀ z : TestIndex B d s t h, ‖F (examples D b k z)‖ ≤ N := ht'
  exact propagate (S:=D) (F:=F) hb ht hk ha hf he hm hn him hin y hy hc

omit [LinearOrder (Option B)] in
lemma same_size (ht : Fintype.card B = t) (d s h : ℕ) (i : Fintype (TestIndex B d s t h)) :
    @Fintype.card _ i = count t d s h :=
  (congrArg (fun z => @Fintype.card (TestIndex B d s t h) z) (Subsingleton.elim i _)).trans
    (exact_size B ht d s h)

omit [LinearOrder (Option B)] in
lemma tick_bound {h : ℕ} (ht : Fintype.card B = t)
    {M : ℝ} {T : Sensor p d k n B} {E : Vec p n → Prop} (b : ℕ → padicValSubring p)
    (hM : 0 ≤ M) (hd : DetBound (Inputs T) M)
    (he : Earns (Inputs T) E (fun z : TestIndex B d s t h => T (examples D b k z))
      (rate p ^ (h+1))) :
    DetBound E ((rate p ^ (h+1))^(n-count t d s h)*M) := by
  have h0 := earn (pow_nonneg (rate_pos p).le _)
    (pow_le_one₀ (rate_pos p).le (rate_lt_one p).le) hM hd he
    (fun z => ⟨examples D b k z,examples_int (S:=D) (k:=k) b z,rfl⟩)
  rwa [same_size ht d s h] at h0

lemma march_one {h : ℕ} (ht : Fintype.card B = t) (hk : d+k = Fintype.card (Option B)+s)
    {T : Sensor p d k n B} (g : Move S D 1 π) (hv : Admissible hb D T)
    {M : ℝ} (hM : 0 ≤ M) (hd : DetBound (Inputs T) M) :
    DetBound (Inputs (T.comp (forward hp hb g))) ((rate p ^ (h+1))^(n-count t d s h)*M) := by
  obtain ⟨b,ha⟩ := enlarge (separated D)
  exact tick_bound (D:=D) (s:=s) (h:=h) ht b hM hd (one_earn hp hb ht hk g hv ha)

theorem march {h : ℕ} (ht : Fintype.card B = t) (hk : d+k = Fintype.card (Option B)+s)
    {T : Sensor p d k n B} (g : Steps S D l π) (hv : Admissible hb D T)
    {M : ℝ} (hM : 0 ≤ M) (hd : DetBound (Inputs T) M) :
    DetBound (Inputs (T.comp (forward hp hb g.move)))
      (((rate p ^ (h+1))^(n-count t d s h))^l*M) := by
  induction g generalizing M T with
  | unit g =>
    rw [pow_one]
    exact march_one hp hb ht hk g hv hM hd
  | @join S D G π τ l m f g ih ig =>
    let _ : NeZero l := ⟨f.pos.ne'⟩
    let _ : NeZero m := ⟨g.pos.ne'⟩
    rw [forward_comp hp hb f.move g.move,← ContinuousLinearMap.comp_assoc,pow_add,mul_assoc]
    exact ih (admissible_comp hp hb g hv)
      (mul_nonneg (pow_nonneg (pow_nonneg (pow_nonneg (rate_pos p).le _) _) _) hM)
      (ig hv hM hd)
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Silent.Tate (reorder reorder_comp)
open Raw.Canonical (rate rate_pos rate_lt_one)

variable {p d k s t n l : ℕ} [Fact p.Prime] {B : Type} [Fintype B]

def steady (x : Ground p d k B) : Ground p d k B :=
  ((Fintype.card (Perm (Fin k)) : ℂ_[p])⁻¹) • ∑ σ : Perm (Fin k), reorder (roll d σ) x

lemma roll_mul (d : ℕ) (σ τ : Perm (Fin k)) : roll d σ * roll d τ = roll d (σ*τ) := by
  ext i
  cases i <;> rfl

lemma still_steady (x : Ground p d k B) : Still (steady x) := by
  intro σ
  rw [steady,map_smul,map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => ?_)
  rw [← ContinuousLinearMap.comp_apply,reorder_comp,roll_mul]
  rfl

lemma steady_proj (x : Ground p d k B) : project (Equiv.refl (Loc d k)) p B 0 (steady x) =
    project (Equiv.refl (Loc d k)) p B 0 x := by
  have he (σ : Perm (Fin k)) :
      project (Equiv.refl (Loc d k)) p B 0 (reorder (roll d σ) x) =
      project (Equiv.refl (Loc d k)) p B 0 x := by
    have h := proj_reorder (p:=p) (B:=B) (t:=0) (Equiv.refl (Loc d k)) (1,σ) x
    have hu : Word.Slots.char ℂ_[p] ((1 : Perm (Fin d)),σ) = 1 := by simp [Word.Slots.char]
    rw [hu,one_smul] at h
    exact h
  let T : Ground p d k B →L[ℂ_[p]] Ground p d k B := project (Equiv.refl (Loc d k)) p B 0
  change T (steady x) = T x
  have hh (σ : Perm (Fin k)) : T (reorder (roll d σ) x) = T x := he σ
  rw [steady,map_smul,map_sum]
  simp only [hh,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ_[p],smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_smul]

lemma shrink (u : Fin n → Ground p d k B) :
    ∃ a : ℂ_[p], a ≠ 0 ∧ ∀ i, IntegralSym (a • steady (u i)) := by
  let r := ‖fun i => steady (u i)‖+1
  have hr : 0 < r := by unfold r;positivity
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hr) (rate_lt_one p)
  refine ⟨(p:ℂ_[p])^l,pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero),?_⟩
  intro i
  refine ⟨(still_steady _).scale _,?_⟩
  rw [norm_smul,norm_pow,norm_p_padicComplex]
  have hk : ‖steady (u i)‖ ≤ r :=
    (norm_le_pi_norm (fun i => steady (u i)) i).trans (by unfold r;linarith)
  exact (mul_le_mul hl.le hk (norm_nonneg _) (inv_pos.mpr hr).le).trans (inv_mul_cancel₀ hr.ne').le

lemma opening (T : Sensor p d k n B) : DetBound (Inputs T) (‖T‖^n) := by
  intro A hA
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro σ _
  rw [norm_mul,norm_sign_cast,one_mul,norm_prod]
  have he (i j : Fin n) : ‖A i j‖ ≤ ‖T‖ := by
    obtain ⟨x,hx,he⟩ := hA i
    rw [← he]
    exact (norm_le_pi_norm (T x) j).trans ((T.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx.2))
  simpa using Finset.prod_le_prod₀ (s:=univ) (fun i _ => norm_nonneg (A (σ i) i))
    (fun i _ => he (σ i) i)

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate
open Raw.Canonical (rate rate_pos rate_lt_one)
variable {p d k s t n l : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S : Stage p B} {π : Perm (Option B)}
variable (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) [LinearOrder (Option B)]

def pace (p t d s h n l : ℕ) :=
  ((rate p ^ (h+1))^(n-count t d s h))^l

lemma iterate_det {h : ℕ} (ht : Fintype.card B = t) (hk : d+k = Fintype.card (Option B)+s)
    [NeZero l] {T : Sensor p d k n B} (g : Steps S S l π) (hv : Admissible hb S T) (j : ℕ) :
    Admissible hb S (T.comp ((forward hp hb g.move)^j)) ∧
    DetBound (Inputs (T.comp ((forward hp hb g.move)^j))) (pace p t d s h n l ^ j * ‖T‖^n) := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,one_mul]
    exact ⟨hv,opening T⟩
  | succ j ih =>
    rw [pow_succ,pow_succ' (pace _ _ _ _ _ _ _),mul_assoc]
    change Admissible hb S ((T.comp ((forward hp hb g.move)^j)).comp (forward hp hb g.move)) ∧ _
    have hh : 0 ≤ pace p t d s h n l := by
      have := rate_pos p
      unfold pace
      positivity
    exact ⟨admissible_comp hp hb g ih.1, march hp hb ht hk g ih.1 (by positivity) ih.2⟩

lemma geometric {a b c M : ℝ} (hb : 0 < b) (hc : 0 < c)
    (h : ∀ j : ℕ, c*a^j ≤ b^j*M) : a ≤ b := by
  by_contra! hbad
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (M/c) ((one_lt_div hb).mpr hbad)
  rw [div_pow,div_lt_div_iff₀ hc (pow_pos hb _),mul_comm M,mul_comm _ c] at hk
  exact hk.not_ge (h k)

lemma matrix_limit {T : Sensor p d k n B} {V : Ground p d k B →L[ℂ_[p]] Ground p d k B}
    {R : ℝ} (hR : 0 < R)
    (ha : ∀ j : ℕ, Admissible hb S (T.comp (V^j)) ∧
      DetBound (Inputs (T.comp (V^j))) (R^j * ‖T‖^n))
    (A : Mat p n) (u : Fin n → Ground p d k B)
    (hu : ∀ (j : ℕ) i, T ((V^j) (u i)) = (A^j).mulVec (Pi.single i 1)) :
    ‖A.det‖ ≤ R := by
  obtain ⟨a,ha',h⟩ := shrink u
  refine geometric hR (pow_pos (norm_pos_iff.mpr ha') n) (M:=‖T‖^n) ?_
  intro j
  let G := T.comp (V^j)
  have hs (i : Fin n) : G (steady (u i)) = G (u i) := by
    funext z
    exact ((ha j).1 (LinearMap.proj z)).1.eq (steady_proj (u i))
  have ht : ∀ i, Inputs G ((a • (A^j).transpose : Mat p n) i) := by
    intro i
    refine ⟨a • steady (u i),h i,?_⟩
    rw [map_smul,hs]
    change a • T ((V^j) (u i)) = _
    rw [hu,Matrix.mulVec_single_one]
    rfl
  have hv := (ha j).2 _ ht
  rw [Matrix.det_smul,Matrix.det_transpose,Matrix.det_pow,Fintype.card_fin,norm_mul,
    norm_pow,norm_pow] at hv
  exact hv

lemma convert_det {r a : ℝ} {L : ℕ} (hr : 1 ≤ r) (h : a ≤ (r⁻¹)^(n-L)) :
    a*r^n ≤ r^L := by
  have hp : 0 < r := by linarith
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg hp.le n)).trans
  rw [inv_pow,inv_mul_le_iff₀ (pow_pos hp _),← pow_add]
  exact pow_le_pow_right₀ hr (by omega)

lemma pace_bound {h : ℕ} {a : ℝ} (ha : a ≤ pace p t d s h n l) :
    a * (((p:ℝ)^(h+1))^l)^n ≤ (((p:ℝ)^(h+1))^l)^(count t d s h) := by
  have hr : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  apply convert_det (one_le_pow₀ (one_le_pow₀ hr))
  rw [← inv_pow,← inv_pow,← pow_mul,mul_comm l,pow_mul]
  exact ha

end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate Nuclear Nuclear.Cube
open Raw.Canonical (rate rate_pos rate_lt_one)
variable {p d k s t l : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S : Stage p B} {π : Perm (Option B)}
variable (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) [LinearOrder (Option B)]
variable [NeZero l] (g : Steps S S l π)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ_[p] X] [FiniteDimensional ℂ_[p] X]

theorem to_budget (ht : Fintype.card B = t) (hk : d+k = Fintype.card (Option B)+s)
    (U : Module.End ℂ_[p] X) (L : Ground p d k B →L[ℂ_[p]] X) (ho : Function.Surjective L)
    (hf : ∀ x, project (Equiv.refl (Loc d k)) p B 0 x = 0 → L x = 0)
    (he : ∀ i x, L (Stage.diff (Loc d k) hb S 0 i x) = 0)
    (hu : ∀ x, U (L x) = L (forward hp hb g.move x)) (h : ℕ) :
    HasBudget U (((p:ℝ)^(h+1))^l) (count t d s h) := by
  intro n e hi A ha
  obtain ⟨w,hw⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let T : Sensor p d k n B := w.toContinuousLinearMap.comp L
  have hv : Admissible hb S T := by
    intro f
    constructor
    · intro x hx
      change f (w (L x)) = 0
      rw [hf x hx,map_zero,map_zero]
    intro i x
    change f (w (L _)) = 0
    rw [he,map_zero,map_zero]
  have hp0 : 0 < pace p t d s h n l := by
    have := rate_pos p
    unfold pace
    positivity
  have hrep (i : Fin n) := ho (e (Pi.single i 1))
  choose u hrep using hrep
  apply pace_bound
  refine matrix_limit hb hp0 (iterate_det hp hb ht hk g hv) A u ?_
  intro j i
  let V := forward (d:=d) (k:=k) hp hb g.move
  have hx (m : ℕ) : L ((V^m) (u i)) = e ((A^m).mulVec (Pi.single i 1)) := by
    induction m with
    | zero =>
      rw [pow_zero,pow_zero,Matrix.one_mulVec]
      exact hrep _
    | succ m ih =>
      rw [pow_succ',pow_succ' A,← Matrix.mulVec_mulVec,← ha,← ih,hu]
      rfl
  change w (L ((V^j) (u i))) = _
  rw [hx]
  exact DFunLike.congr_fun hw _

theorem terminal {r : ℕ} (ht : Fintype.card B = t) (hk : d+k = Fintype.card (Option B)+s)
    (C : Data p (Option B) (Tiles (Loc d k) B))
    (hp' : C.proj 0 = project (Equiv.refl (Loc d k)) p B 0)
    (hd : C.D 0 = Stage.diff (Loc d k) hb S 0)
    (ho : ∀ x, C.T 0 ∅ x = forward hp hb g.move x)
    (hN : Within (⊤ : Submodule ℂ_[p] C.baseSpace) r) (h : ℕ) :
    HasBudget (C.total.endOp 0) (((p:ℝ)^(h+1))^l) (count t d s h) := by
  have hc := C.baseK_closed
  letI := hN.1
  letI : FiniteDimensional ℂ_[p] C.baseSpace :=
    FiniteDimensional.of_injective (LinearMap.id.codRestrict
      (⊤ : Submodule ℂ_[p] C.baseSpace) (fun _ => Submodule.mem_top))
        (fun _ _ h => congrArg Subtype.val h)
  refine to_budget hp hb g (X:=C.baseSpace) ht hk (C.total.endOp 0) C.baseF C.baseF_onto ?_ ?_ ?_ h
  · intro x hx
    exact C.baseF_zero x (hp' ▸ hx)
  · intro i x
    rw [← hd]
    exact C.baseF_edge i x
  intro x
  exact (C.commute_origin x).trans (congrArg C.baseF (ho x))
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Mesh
open Stage Rank.Tate Nuclear Nuclear.Cube
variable {p d k s t l : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S : Stage p B} {π : Perm (Option B)}
variable (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) [LinearOrder (Option B)]
variable [NeZero l] (g : Steps S S l π)

theorem price {r : ℕ} (ht : Fintype.card B = t) (hk : d+k = Fintype.card (Option B)+s)
    (C : Data p (Option B) (Tiles (Loc d k) B))
    (hp' : C.proj 0 = project (Equiv.refl (Loc d k)) p B 0)
    (hd : C.D 0 = Stage.diff (Loc d k) hb S 0)
    (ho : ∀ x, C.T 0 ∅ x = forward hp hb g.move x)
    (hN : Within (⊤ : Submodule ℂ_[p] C.baseSpace) r) (h : ℕ)
    (hh : ∀ side, C.High side (GpFruit.radius p s ^ l))
    (Z : Finset ℂ_[p])
    (hu : ∀ z ∈ Z, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * GpFruit.radius p s ^ l)
    (hl : ∀ z ∈ Z, 1 < ‖z⁻¹‖ * ((p:ℝ)^(h+1))^l) :
    (∏ z ∈ Z, (‖z⁻¹‖ * ((p:ℝ)^(h+1))^l)^(C.total.folded.localChain z).hdim) ≤
      (((p:ℝ)^(h+1))^l)^(count t d s h) := by
  have hb' := terminal hp hb g ht hk C hp' hd ho hN h
  exact hb'.product (by positivity) Z _ hl (fun z hz => C.total.bottom_witness 0
    (C.kill_rest none (pow_pos (GpFruit.radius_pos p s) _) (hh false) (hh true))
    (hu z hz).1 (hu z hz).2)
end GpFruit.Mesh
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]

theorem priced (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (hd : d ≤ t) (hn : t+1 ≤ n)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * GpFruit.radius p (n-(t+1))^b)
    (hl : ∀ z ∈ u, 1 < ‖z⁻¹‖ * ((p:ℝ)^(j+1))^b) :
    (∏ z ∈ u, (‖z⁻¹‖ * ((p:ℝ)^(j+1))^b)^((period n d hp ht h).localChain z).hdim) ≤
      (((p:ℝ)^(j+1))^b)^(Mesh.count t d (n-(t+1)) j) := by
  let C := Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)
  have hc := place_clear h.distinct h.units 0
  have ha := Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin t)) = t+1 by simp)
  have hh (side) : C.High side (GpFruit.radius p (n-(t+1))^b) :=
    Stage.high _ hp ht ha (cardPos (show d ≤ n by omega)) (by simpa using hn)
      side (place_cycle h.based) hc
  have h0 := Stage.ground_ext ht (place h.distinct y 0)
    (r:=n) (d:=d) (Equiv.refl (Positions n d)) (prior_stage h) (by simpa) (by simpa) C rfl rfl
  have hk : d+(n-d) = Fintype.card (Option (Fin t))+(n-(t+1)) := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  exact Mesh.price hp ht (place_cycle h.based) (Fintype.card_fin t) hk C rfl rfl
    (fun _ => rfl) h0 j hh u hu hl

theorem positive_cost (h : Regular b τ x y) (hp : 2 ≤ p) (ht₀ : 1 ≤ t)
    (hd : d ≤ t) (hn : t+1 ≤ n)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd₀ : PowerData (probe b n d τ x y) r a c)
    (u : Finset ℂ_[p]) (hr : u ⊆ r)
    (hu : ∀ z ∈ u, Limited p b (n-(t+1)) z)
    (hl : ∀ z ∈ u, 1 < ‖z‖ * ((p:ℝ)^(j+1))^b) :
    (∏ z ∈ u, (‖z‖ * ((p:ℝ)^(j+1))^b)^(a z)) ≤
      (((p:ℝ)^(j+1))^b)^(Mesh.count t d (n-(t+1)) j) := by
  have ht : 1 ≤ Fintype.card (Fin t) := by rw [Fintype.card_fin];omega
  let f (z : ℂ_[p]) := z⁻¹ * sign p τ n
  have hf : Function.Injective f := fun _ _ hij =>
    inv_injective (mul_right_cancel₀ (sign_ne p τ n) hij)
  have he (z : ℂ_[p]) : ‖(f z)⁻¹‖ = ‖z‖ := by
    unfold f
    rw [norm_inv,norm_mul,norm_inv,sign_norm,mul_one,inv_inv]
  have hm : ∀ z ∈ u.image f, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * GpFruit.radius p (n-(t+1))^b := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    refine ⟨mul_ne_zero (inv_ne_zero (hu w hw).ne) (sign_ne _ _ _),?_⟩
    rw [he]
    exact hu w hw
  have hb : ∀ z ∈ u.image f, 1 < ‖z⁻¹‖ * ((p:ℝ)^(j+1))^b := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [he]
    exact hl w hw
  have hs := priced (d:=d) h hp ht hd hn _ hm hb
  rw [prod_image hf.injOn] at hs
  refine le_trans (prod_le_prod₀ (fun _ _ => by positivity) (fun z hz => ?_)) hs
  rw [he,((signed_probe h hp ht hd (by omega : d < n)).orders hd₀ (hr hz)).1,scale_dim,scale_dim]
  exact pow_le_pow_right₀ (hl z hz).le ((period n d hp ht h).local_euler
    (mul_ne_zero (inv_ne_zero (hu z hz).ne) (sign_ne _ _ _)))
end GammaProg.Labels
end
end


section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ}
variable {T : ℕ → ℤ} {q R U D S : ℝ} {n m h j L : ℕ}

lemma dual_radius (hD : 0 < D) (hU : 1 ≤ U) (he : R = U*D)
    (hc : (∏ z ∈ light D s, (‖z‖ * D)^(a z)) ≤ D^L) :
    ‖rootProduct s a‖ * R^(∑ x ∈ s,a x) ≤ U^(∑ x ∈ light R s,a x) * D^L := by
  have hu := zero_lt_one.trans_le hU
  have hr : 0 < R := by rw [he];positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (pow_nonneg hu.le _))
  unfold rootProduct light
  rw [norm_prod,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,
    ← prod_mul_distrib,prod_filter,prod_filter,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro z hz
  rw [norm_pow,← mul_pow]
  by_cases hd : 1 < ‖z‖*D
  · have hh : 1 < ‖z‖*R := by
      rw [he,mul_left_comm]
      exact hd.trans_le (le_mul_of_one_le_left (by positivity) hU)
    rw [ite_eq_left hd,ite_eq_left hh,← mul_pow,he,mul_left_comm]
  rw [ite_eq_right hd,mul_one]
  split
  · rw [he,mul_left_comm]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hu.le (le_of_not_gt hd)) _
  exact pow_le_one₀ (by positivity) (by rename_i hh;exact le_of_not_gt hh)


lemma exponents (hq : 1 < q)
    (hb : (q^(m+2))^n ≤ (q^(m+1-j))^h * (q^(j+1))^L * (Real.sqrt q ^ m)^n) :
    (m+4)*n ≤ 2*(m+1-j)*h + 2*(j+1)*L := by
  have hp := zero_lt_one.trans hq
  have hh := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,mul_pow,pow_right_comm _ n 2,pow_right_comm _ h 2,pow_right_comm _ L 2,
    pow_right_comm _ n 2,pow_right_comm _ m 2,Real.sq_sqrt hp.le,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add] at hh
  have he := (pow_le_pow_iff_right₀ hq).mp hh
  linarith

theorem PowerData.weigh (h : PowerData T s a b) (hq : 1 < q) (hj : j ≤ m+1)
    (hg : ∀ ι : ℂ_[p] ≃+* ℂ, ∀ x ∈ s, 0 < a x → ‖ι x‖ ≤ Real.sqrt q ^ m)
    (hc : (∏ z ∈ light (q^(j+1)) s, (‖z‖ * q^(j+1))^(a z)) ≤ (q^(j+1))^L) :
    (m+4)*(∑ x ∈ s,a x) ≤ 2*(m+1-j)*(∑ x ∈ light (q^(m+2)) s,a x) + 2*(j+1)*L := by
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hp := zero_lt_one.trans hq
  have he : q^(m+2) = q^(m+1-j)*q^(j+1) := by rw [← pow_add,show m+1-j+(j+1)=m+2 by omega]
  have ha := dual_radius (by positivity) (one_le_pow₀ hq.le) he hc
  have hb := h.arch_bound ι (show 0 ≤ Real.sqrt q ^ m by positivity)
    (fun x hx hz => hg ι _ hx (Nat.pos_of_ne_zero hz))
  have hh := mul_le_mul ha hb (norm_nonneg _) (by positivity)
  rw [mul_right_comm _ ((q^(m+2))^_) _] at hh
  apply exponents hq
  exact (le_mul_of_one_le_left (by positivity) (h.det_bound ι)).trans hh

end GammaProg.Freq
end
end

section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

theorem weighed (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hr : PowerData (probe b (t+1+s) d τ x y) r a c)
    (hj : j ≤ s+1) :
    (s+4) * (∑ z ∈ r,a z) ≤ 2*(s+1-j)*Ranks.score (t+1) d s + 2*(j+1)*Mesh.count t d s j := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  let q : ℝ := ((p^b:ℕ):ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr (one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne b))
  have hR : q^(s+2) = GpFruit.radius p s ^ b := by
    unfold q
    rw [GpFruit.radius,GpFruit.Raw.Canonical.rate,inv_pow (p:ℝ) (s+2),inv_inv,Nat.cast_pow,pow_right_comm]
  have hD : q^(j+1) = ((p:ℝ)^(j+1))^b := by unfold q; rw [Nat.cast_pow,pow_right_comm]
  have hx (z : ℂ_[p]) (hz : z ∈ light (q^(j+1)) r) : Limited p b (t+1+s-(t+1)) z := by
    rw [Nat.add_sub_cancel_left]
    unfold Limited
    rw [← hR]
    exact ((mem_filter.mp hz).2 : 1 < ‖z‖ * q^(j+1)).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le (by omega)) (norm_nonneg _))
  have hy (z : ℂ_[p]) (hz : z ∈ light (q^(j+1)) r) : 1 < ‖z‖*((p:ℝ)^(j+1))^b := by
    rw [← hD]
    exact (mem_filter.mp hz).2
  have hz := positive_cost h hp ht hd (Nat.le_add_right (t+1) s) hr _
    (filter_subset _ _) hx hy
  rw [Nat.add_sub_cancel_left,← hD] at hz
  have hm := hr.weigh hq hj (positive_height hp h ht hd hr) hz
  rw [hR] at hm
  refine hm.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  have hs := low_plus_ext h hp ht hd (Nat.le_add_right (t+1) s)
    (light (GpFruit.radius p s ^ b) r) ?_ hr (filter_subset _ _)
  · simpa only [Nat.add_sub_cancel_left] using hs
  intro z hz
  rw [Nat.add_sub_cancel_left]
  exact (mem_filter.mp hz).2

end GammaProg.Labels
end
end


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Prices
section
/- Comparison of the test count with the total number of columns. -/
noncomputable section
open Finset
open scoped Classical Nat
namespace GammaProg.Prices
open GammaProg.Small
variable {t u v l x h q d : ℕ}

def cost (x l t : ℕ) := 4*x^2 * (t+x).choose x * (t+l).choose l
def room (l t : ℕ) := (2*t-1+l).choose l

lemma cost_step (x l t : ℕ) :
    cost x l (t+1) * ((t+1)^2) = cost x l t * ((t+x+1)*(t+l+1)) := by
  have step (n : ℕ) : (t+1+n).choose n * (t+1) = (t+n).choose n * (t+n+1) := by
    rw [Nat.choose_mul_succ_eq,show t+n+1-n=t+1 by omega,show t+1+n=t+n+1 by omega]
  unfold cost
  rw [show ∀ a b c z : ℕ, a*b*c*z^2 = a*(b*z)*(c*z) from fun a b c z => by ring,
    step,step]
  ring

lemma room_step (ht : 1 ≤ t) (l : ℕ) :
    room l (t+1) * (2*t*(2*t+1)) = room l t * ((2*t+l)*(2*t+l+1)) := by
  have a := Nat.choose_mul_succ_eq (2*t-1+l) l
  have b := Nat.choose_mul_succ_eq (2*t+l) l
  rw [show 2*t-1+l+1=2*t+l by omega,show 2*t+l-l=2*t by omega] at a
  rw [show 2*t+l+1-l=2*t+1 by omega] at b
  rw [room,room,show 2*(t+1)-1+l=2*t+l+1 by omega,mul_comm (2*t),← mul_assoc,
    ← b,mul_right_comm,← a,mul_assoc]

def rising (x l t : ℕ) :=
  (t+x+1)*(t+l+1)*(2*t*(2*t+1)) ≤ (2*t+l)*(2*t+l+1)*(t+1)^2

lemma next_up (ht : 1 ≤ t) (hr : rising x l t) (h : cost x l t ≤ room l t) :
    cost x l (t+1) ≤ room l (t+1) := by
  apply le_of_mul_le_mul_right _ (show 0 < ((t+1)^2 * (2*t*(2*t+1))) by positivity)
  rw [← mul_assoc,cost_step,mul_assoc,mul_comm ((t+1)^2),← mul_assoc (room _ _),
    room_step ht,mul_assoc (room _ _)]
  exact Nat.mul_le_mul h hr

lemma next_down (ht : 1 ≤ t) (hr : ¬rising x l t)
    (h : cost x l (t+1) ≤ room l (t+1)) : cost x l t ≤ room l t := by
  apply le_of_mul_le_mul_right _ (show 0 < ((2*t+l)*(2*t+l+1)*(t+1)^2) by positivity)
  refine (Nat.mul_le_mul_left (cost x l t) (le_of_not_ge hr)).trans ?_
  rw [← mul_assoc,← cost_step,← mul_assoc (room _ _),← room_step ht,mul_assoc (cost _ _ _),mul_assoc (room _ _),
    mul_comm ((t+1)^2)]
  exact Nat.mul_le_mul_right _ h

def ridge (x a t : ℕ) :=
  (60*x^2+56*x+10 + a*(16*x+7+a))*t^2 +
  (180*x^2+114*x+16 + a*(38*x+12+2*a))*t + (10*x+2+a)^2+(10*x+2+a)

lemma rising_iff (x a t : ℕ) :
    rising x (10*x+2+a) t ↔ 4*x*t^3 ≤ ridge x a t := by
  let L := 10*x+2+a
  let A := (t+x+1)*(t+L+1)*(2*t*(2*t+1))
  let B := (2*t+L)*(2*t+L+1)*(t+1)^2
  have he : A + ridge x a t = B + 4*x*t^3 := by unfold A B L ridge; ring
  change A ≤ B ↔ _
  omega

lemma rising_le (hl : 10*x+2 ≤ l) (ht : 1 ≤ t) (hu : t ≤ u)
    (hr : rising x l u) : rising x l t := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [rising_iff] at hr ⊢
  apply le_of_mul_le_mul_right _ (show 0 < u^2 from pow_pos (lt_of_lt_of_le ht hu) _)
  calc
    _ = 4*x*t * u^2 * t^2 := by ring
    _ ≤ 4*x*u * u^2 * t^2 := by gcongr
    _ = 4*x*u^3 * t^2 := by ring
    _ ≤ ridge x a u * t^2 := Nat.mul_le_mul_right _ hr
    _ ≤ ridge x a t * u^2 := by
      unfold ridge
      simp only [add_mul,mul_assoc]
      rw [mul_comm (u^2),show u*t^2=t*(u*t) by ring,show t*u^2=t*(u*u) by ring]
      gcongr

lemma ends (hl : 10*x+2 ≤ l) (hu : 1 ≤ u) (hut : u ≤ t) (htv : t ≤ v)
    (hlo : cost x l u ≤ room l u) (hhi : cost x l v ≤ room l v) :
    cost x l t ≤ room l t := by
  by_cases hr : rising x l t
  · clear htv hhi
    induction t, hut using Nat.le_induction with
    | base => exact hlo
    | succ t hut ih =>
      have hrt := rising_le hl (hu.trans hut) (Nat.le_succ _) hr
      exact next_up (hu.trans hut) hrt (ih hrt)
  have hh (j : ℕ) (hj : t ≤ j) : ¬rising x l j :=
    fun he => hr (rising_le hl (hu.trans hut) hj he)
  induction v, htv using Nat.le_induction with
  | base => exact hhi
  | succ v hv ih =>
    exact ih (next_down (hu.trans (hut.trans hv)) (hh v hv) hhi)


lemma rise_low {c : ℕ} (ht : t ≤ u) (h : c * (t+l).choose l ≤ (u+l).choose l)
    (hv : l ≤ v) : c * (t+v).choose v ≤ (u+v).choose v := by
  induction v, hv using Nat.le_induction with
  | base => exact h
  | succ v hv ih =>
    apply le_of_mul_le_mul_right _ (Nat.succ_pos v)
    rw [← add_assoc,← add_assoc u,mul_assoc,← Nat.add_one_mul_choose_eq,
      ← Nat.add_one_mul_choose_eq,mul_left_comm]
    exact Nat.mul_le_mul (by omega) ih

lemma gain {a b : ℕ} (hab : b ≤ a) (h : a * (t+l) ≤ b * (u+l)) :
    a^l * (t+l).choose l ≤ b^l * (u+l).choose l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← add_assoc,← add_assoc u] at h
    have hi := ih (by rw [mul_add a _ 1,mul_add b _ 1] at h; omega)
    apply le_of_mul_le_mul_right _ (Nat.succ_pos l)
    rw [← add_assoc,← add_assoc u,mul_assoc,mul_assoc (b^_),← Nat.add_one_mul_choose_eq,
      ← Nat.add_one_mul_choose_eq,pow_succ,pow_succ]
    convert Nat.mul_le_mul h hi using 1 <;> ring

lemma lower_small (hx : 1 ≤ x) (ha : x ≤ 7) :
    cost x (10*x+2) (2*x+2) ≤ room (10*x+2) (2*x+2) := by
  unfold cost room
  interval_cases x <;> rw [Nat.choose_eq_factorial_div_factorial (by decide),
    Nat.choose_eq_factorial_div_factorial (by decide),
    Nat.choose_eq_factorial_div_factorial (by decide)] <;> decide

lemma low_step (hx : 8 ≤ x) :
    (x+1)^2 * (3*(x+1)+2).choose (x+1) * 16 ≤ x^2 * (3*x+2).choose x * 169 := by
  have h := choose_shift (3*x+2) x 1 2 (by omega)
  rw [show 3*x+2+(1+2)=3*(x+1)+2 by omega,show 3*x+2-x+1=2*x+3 by omega] at h
  have hb : (x+1)^2 * 16 * (3*x+2+1).ascFactorial 3 ≤
      x^2 * 169 * ((x+1).ascFactorial 1 * (2*x+3).ascFactorial 2) := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hx
    norm_num [Nat.ascFactorial]
    ring_nf
    gcongr <;> omega
  have hp : 0 < (x+1).ascFactorial 1 * (2*x+3).ascFactorial 2 := by
    norm_num [Nat.ascFactorial]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_right_comm _ 16,mul_assoc _ ((3*(x+1)+2).choose _),← h]
  convert Nat.mul_le_mul_right ((3*x+2).choose x) hb using 1 <;> ring

lemma low_geometric (hx : 8 ≤ x) :
    4*x^2 * (3*x+2).choose x * 4^(2*x+1) ≤ 13^(2*x+1) := by
  induction x, hx using Nat.le_induction with
  | base => rw [Nat.choose_eq_factorial_div_factorial (by decide)]; decide
  | succ x hx ih =>
    rw [show 2*(x+1)+1=2*x+1+2 by omega,pow_add 4 _ 2,pow_add 13 _ 2]
    refine le_trans ?_ (Nat.mul_le_mul_right (13^2) ih)
    convert Nat.mul_le_mul_left (4*4^(2*x+1)) (low_step hx) using 1 <;> ring

lemma lower (hx : 1 ≤ x) (hl : 10*x+2 ≤ l) :
    cost x l (2*x+2) ≤ room l (2*x+2) := by
  by_cases ha : x ≤ 7
  · exact rise_low (by omega) (lower_small hx ha) hl
  have h1 := low_geometric (show 8 ≤ x by omega)
  let r := 2*x+2
  have hg := gain (l:=2*x+1) (t:=r) (u:=r+l) (a:=13) (b:=4) (by omega)
    (by unfold r; omega)
  have hs := choose_shift (r+l) l 0 (2*x+1) (by omega)
  rw [zero_add,add_zero,Nat.ascFactorial_zero,one_mul,show r+l-l=r by omega] at hs
  have hid : (r+l).choose l * (r+l+(2*x+1)).choose (2*x+1) =
      (r+l+(2*x+1)).choose l * (r+(2*x+1)).choose (2*x+1) := by
    apply mul_left_cancel₀ (Nat.factorial_ne_zero (2*x+1))
    rw [mul_left_comm,← Nat.ascFactorial_eq_factorial_mul_choose,
      mul_left_comm _ ((r+l+(2*x+1)).choose l),← Nat.ascFactorial_eq_factorial_mul_choose,hs]
  have h3 := (Nat.mul_le_mul_right ((r+(2*x+1)).choose (2*x+1)) h1).trans hg
  have h4 := Nat.mul_le_mul_left ((r+l).choose l) h3
  rw [mul_left_comm _ (4^_),hid] at h4
  unfold cost room
  rw [show 2*x+2+x=3*x+2 by omega,show 2*(2*x+2)-1+l=r+l+(2*x+1) by unfold r; omega]
  apply le_of_mul_le_mul_right _
    (show 0 < 4^(2*x+1) * (r+(2*x+1)).choose (2*x+1) from
      Nat.mul_pos (by positivity) (Nat.choose_pos (by omega)))
  convert h4 using 1 <;> unfold r <;> ring


lemma exp_le (hx : 1 ≤ x) :
    ((x:ℝ)+1)^x ≤ 3 * (x:ℝ)^x := by
  have h : 0 < (x:ℝ) := by positivity
  have he : ((x:ℝ)+1)/x ≤ Real.exp (1/x) := by
    rw [add_div,div_self h.ne',add_comm]
    exact Real.add_one_le_exp _
  rw [← div_le_iff₀ (pow_pos h _),← div_pow]
  apply (pow_le_pow_left₀ (by positivity) he x).trans
  rw [← Real.exp_nat_mul,show (x:ℝ)*(1/x)=1 by field_simp]
  exact Real.exp_one_lt_three.le

lemma factorial_lower (hx : 1 ≤ x) :
    3 * ((x:ℝ)/3)^x ≤ (x ! : ℝ) := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have he : (((x:ℝ)+1)/3)^x ≤ (x ! : ℝ) := by
      refine le_trans ?_ ih
      rw [div_pow,div_pow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (exp_le hx) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ (x:ℝ)+1 by positivity)]

lemma choose_bound (hx : 1 ≤ x) (t : ℕ) :
    3 * ((t+x).choose x:ℝ) ≤ (3*((t:ℝ)+x)/x)^x := by
  have hh := mul_le_mul_of_nonneg_left
    (Nat.choose_le_pow_div (α:=ℝ) x (t+x)) (show (0:ℝ) ≤ 3 by norm_num)
  rw [Nat.cast_add] at hh
  refine hh.trans ?_
  rw [show 3*((t:ℝ)+x)/x = ((t:ℝ)+x)/(x/3) by ring,div_pow,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (factorial_lower hx)
    (show 0 ≤ ((t:ℝ)+x)^x by positivity)]

lemma incremental {y M : ℝ} (hy : 0 < y) (hm : 0 < M)
    (h : (x:ℝ)*M ≤ (y+1)*(M-1)) :
    ((y+1)/y)^x ≤ M := by
  have he := one_add_mul_sub_le_pow (a:=y/(y+1)) (by
    exact le_trans (by norm_num) (by positivity : 0 ≤ y/(y+1))) x
  have he' : 1 / M ≤ (y/(y+1))^x := by
    refine le_trans ?_ he
    field_simp
    linarith
  rw [div_pow,div_le_iff₀ (pow_pos hy _)]
  rw [div_pow,div_le_div_iff₀ hm (by positivity)] at he'
  linarith

lemma square_bound (x : ℕ) :
    4*(x:ℝ)^2 ≤ 5*2^x := by
  by_cases hx : x ≤ 3
  · interval_cases x <;> norm_num
  have hx' : 3 ≤ x := by omega
  clear hx
  induction x, hx' using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    have hh : (3:ℝ) ≤ x := by exact_mod_cast hx
    rw [pow_succ (2:ℝ) x,Nat.cast_succ]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (x:ℝ)-3) (show 0 ≤ (x:ℝ)+1 by positivity)]

lemma rate_base (hx : 1 ≤ x) :
    4*(x:ℝ)^2 * (3*(102*x+51)/x)^x ≤ 3*(19/10:ℝ)^(10*x+2) := by
  have hp : 0 < (x:ℝ) := by positivity
  have he : ((2*(x:ℝ)+1)/(2*x))^x ≤ 2 :=
    incremental (by positivity) (by norm_num) (by linarith)
  rw [show 3*(102*(x:ℝ)+51)/x = 306*((2*x+1)/(2*x)) by field_simp; ring,mul_pow]
  have hb := mul_le_mul (square_bound x)
    (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 306^x by positivity)) (by positivity) (by positivity)
  have h0 : (612:ℝ)^x ≤ ((19/10:ℝ)^10)^x := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_add,pow_mul]
  refine hb.trans ?_
  rw [show (5:ℝ)*2^x*(306^x*2) = 10*(612:ℝ)^x by
    rw [show (612:ℝ)=2*306 by norm_num,mul_pow]; ring]
  linarith only [h0,show (0:ℝ) ≤ ((19/10)^10)^x by positivity]

lemma rate_extra (hl : 10*x+2 ≤ l) :
    ((((l:ℝ)+1)/(10*x+3))^3)^x * (19/10:ℝ)^(10*x+2) ≤ (19/10:ℝ)^l := by
  induction l,hl using Nat.le_induction with
  | base =>
    push_cast
    rw [show 10*(x:ℝ)+2+1=10*x+3 by ring,div_self (by positivity),one_pow,one_pow,one_mul]
  | succ l hl ih =>
    have h : 10*(x:ℝ)+2 ≤ l := by exact_mod_cast hl
    have he : ((((l:ℝ)+1)+1)/(l+1))^(3*x) ≤ 19/10 :=
      incremental (by positivity) (by norm_num) (by push_cast; linarith)
    rw [Nat.cast_succ,show ((l:ℝ)+1+1)/(10*x+3) =
      ((l+1+1)/(l+1))*((l+1)/(10*x+3)) by field_simp,
      mul_pow,mul_pow,← pow_mul,mul_assoc,pow_succ' _ l]
    exact mul_le_mul he ih (by positivity) (by norm_num)


lemma size_upper {Q X L V : ℝ} (hx : 0 ≤ X) (hl : 10*X+2 ≤ L)
    (hq : 0 ≤ Q) (he : Q*(2*X+1) ≤ 2*L+7) (hv : 10*V ≤ Q^2*(L+1)) :
    V + X ≤ (102*X+51)*((L+1)/(10*X+3))^3 := by
  have hy : 0 < L+1 := by linarith
  have hq' : Q*(2*X+1)*(10*X+3) ≤ (20*X+11)*(L+1) := by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ 10*X+3 by positivity),hl]
  have h1 := pow_le_pow_left₀ (by positivity) hq' 2
  have h2 : (20*X+11)^2*(10*X+3) ≤ (1000*X+510)*(2*X+1)^2 := by
    nlinarith
  have h3 : V ≤ (100*X+51)*((L+1)/(10*X+3))^3 := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (2*X+1)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h2 (pow_pos hy 3).le,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ (L+1)*(10*X+3) by positivity),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ (10*X+3)^3*(2*X+1)^2 by positivity)]
  have h4 := one_le_pow₀ (n:=3) ((one_le_div (by positivity : 0 < 10*X+3)).mpr
    (show 10*X+3 ≤ L+1 by linarith))
  linarith only [h3,hx,mul_le_mul_of_nonneg_left h4 hx]

lemma outer_cost (hx : 1 ≤ x) (hl : 10*x+2 ≤ l)
    (he : q*(2*x+1) ≤ 2*l+7) (hv : 10*v ≤ q^2*(l+1)) :
    4*(x:ℝ)^2*((v+x).choose x:ℝ) ≤ (19/10:ℝ)^l := by
  have hs : (v:ℝ)+x ≤ (102*x+51)*(((l:ℝ)+1)/(10*x+3))^3 :=
    size_upper (Q:=q) (by positivity) (by exact_mod_cast hl) (by positivity)
      (by exact_mod_cast he) (by exact_mod_cast hv)
  have hp : 0 < (x:ℝ) := by positivity
  have hm := (choose_bound hx v).trans
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 3 by norm_num)) hp.le) x)
  rw [← mul_assoc, mul_div_right_comm,mul_pow] at hm
  let D := ((((l:ℝ)+1)/(10*x+3))^3)^x
  have h1 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*(x:ℝ)^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (rate_base hx) (show 0 ≤ D by unfold D; positivity)
  unfold D at h2
  linarith only [h1,h2,rate_extra hl]

lemma upper (hx : 1 ≤ x) (hl : 10*x+2 ≤ l)
    (he : q*(2*x+1) ≤ 2*l+7) (hv : 10*v ≤ q^2*(l+1)) (hw : 10*(l+1) ≤ v) :
    cost x l v ≤ room l v := by
  have hg := gain (l:=l) (t:=v) (u:=2*v-1) (a:=19) (b:=10) (by omega) (by omega)
  have ha := outer_cost hx hl he hv
  rw [div_pow,le_div_iff₀ (by positivity)] at ha
  have hh : 4*x^2*(v+x).choose x*10^l ≤ 19^l := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ (show 0 < 10^l by positivity)
  unfold room cost
  refine le_trans ?_ hg
  rw [← mul_assoc,mul_comm (10^l)]
  exact Nat.mul_le_mul_right _ hh


variable {s : ℕ}

/- Parameters with a half step of slack after rounding. -/
lemma cutoff (hq : 10 ≤ q) (hw : 2*q < l+5) :
    ∃ x : ℕ, 1 ≤ x ∧ q*(2*x+1) ≤ 2*l+7 ∧ 2*(l+4) ≤ q*(2*x+3) := by
  let x := (2*l+7-q)/(2*q)
  have ha : 2*q*x ≤ 2*l+7-q := Nat.mul_div_le _ _
  have hb : 2*l+7-q < (2*q)*(x+1) := Nat.lt_mul_div_succ _ (by omega)
  refine ⟨x,?_,?_,?_⟩
  · rw [show x = (2*l+7-q)/(2*q) from rfl,Nat.le_div_iff_mul_le (by omega)]
    omega
  · rw [mul_add,mul_one,← mul_assoc,mul_comm q 2]
    omega
  · rw [mul_add q,← mul_assoc,mul_comm q 2]
    rw [mul_add,mul_one] at hb
    omega

lemma early_aux {S T X L Q : ℝ} (hS : 3 ≤ S) (hQ : 10 ≤ Q) (he : S^2 = Q)
    (hx : 1 ≤ X) (h : Q*(2*X+1) ≤ 2*L+7)
    (hearly : 2*L+T+1 < S*(3*T-1)) : 2*X+1 < T := by
  by_contra! ht
  have h1 : 3*S ≤ Q := by nlinarith
  have h2 : 8*S+3 ≤ 3*Q := by linarith
  have h3 := mul_nonneg (by linarith : 0 ≤ 2*Q+2-6*S) (by linarith : 0 ≤ X-1)
  linarith only [h,hearly,h2,h3,
    mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 3*S-1)]

theorem price (hm : Middle (q:ℝ) t s d) (hw : 2*q < s+6)
    (hv : t ≤ q^2*(s+2)/10) :
    ∃ x : ℕ, 1 ≤ x ∧ 10*x+2 ≤ s+1 ∧ 2*(s+5) ≤ q*(2*x+3) ∧
      cost x (s+1) t ≤ B t s := by
  have hq : 10 ≤ q := by exact_mod_cast hm.big
  obtain ⟨x,hx,hh,hg⟩ := cutoff (l:=s+1) hq hw
  have hl : 10*x+2 ≤ s+1 := by
    have := Nat.mul_le_mul_right (2*x+1) hq
    omega
  have ha : (3:ℝ) ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by linarith [hm.big])
  have hu : 2*x+2 ≤ t := by
    have he := early_aux (T:=t) (X:=x) (L:=(s+1:ℕ)) ha hm.big
      (Real.sq_sqrt (by positivity)) (by exact_mod_cast hx) (by exact_mod_cast hh)
      (by push_cast; linarith [hm.early])
    exact Nat.succ_le_iff.mpr (by exact_mod_cast he)
  have hi : 10*(s+1+1) ≤ q^2*(s+2)/10 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have hsq : 100 ≤ q^2 := by nlinarith
    rw [show 10*(s+1+1)*10=100*(s+2) by ring]
    exact Nat.mul_le_mul_right _ hsq
  have hupp := upper hx hl hh (v:=q^2*(s+2)/10)
    (by rw [mul_comm]; exact Nat.div_mul_le_self _ _) hi
  have hd := ends hl (by omega) hu hv (lower hx hl) hupp
  rw [room,show 2*t-1+(s+1)=2*t+s by omega] at hd
  exact ⟨x,hx,hl,hg,hd⟩

lemma choose_power {S : ℝ} (hs : 1 ≤ S)
    (h : S*((l:ℝ)+1) ≤ 2*(t:ℝ)+l+1) :
    S^l ≤ ((t+l).choose l:ℝ) := by
  have hc : S^l * ((0+1:ℕ).ascFactorial l:ℝ) ≤ ((t+1).ascFactorial l:ℝ) := by
    let f := fun i : ℕ => S*(1+i)
    let g := fun i : ℕ => ((t:ℝ)+1+i)
    have hf : S^l * ((0+1:ℕ).ascFactorial l:ℝ) = ∏ i ∈ range l, f i := by
      simp [f,Nat.ascFactorial_eq_prod_range,prod_mul_distrib]
    have hg : ((t+1).ascFactorial l:ℝ) = ∏ i ∈ range l, g i := by
      simp [g,Nat.ascFactorial_eq_prod_range]
    apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
    rw [hf,hg,reflect_sq,reflect_sq]
    have : 0 ≤ S := by linarith
    apply Finset.prod_le_prod₀ (fun i _ => by unfold f; positivity)
    intro i hi
    have he : (i:ℝ)+((l-1-i:ℕ):ℝ)+1 = l := by exact_mod_cast
      (show i+(l-1-i)+1=l by have := mem_range.mp hi; omega)
    unfold f g
    apply paired (by norm_num) (by positivity) (by positivity) hs
    nlinarith
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_factorial_mul_choose,
    zero_add,Nat.choose_self,mul_one,Nat.cast_mul,mul_comm] at hc
  exact le_of_mul_le_mul_left hc (by exact_mod_cast Nat.factorial_pos _)


lemma near_top (hm : Middle (q:ℝ) t s d) :
    2*(((t-d:ℕ):ℝ)+1) ≤ Real.sqrt q * ((s:ℝ)+2) := by
  have hq := hm.big
  have hs : (1:ℝ) ≤ s := Nat.one_le_cast.mpr (by have := hm.two; omega)
  have hS : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith)
  have hd := hm.deg
  by_contra! hh
  have hx := choose_power (l:=s+1) (t:=t-d) hS (by push_cast; linarith)
  rw [show t-d+(s+1)=t+1+s-d by omega] at hx
  have hu := mul_le_mul_of_nonneg_left hx
    (show (0:ℝ) ≤ 39/20 * Real.sqrt q by positivity)
  have ht := (hu.trans_lt hm.late)
  rw [pow_succ] at ht
  have h1 := Real.sq_sqrt (show 0 ≤ (q:ℝ) by positivity)
  have hp : 0 ≤ Real.sqrt q^s := by positivity
  nlinarith only [ht,hp,mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ 39/20*(Real.sqrt q)^2 by linarith) hp]

lemma far_aux {S Q : ℝ} (hq : 10 ≤ Q) (hS : 0 ≤ S) (he : S^2 = Q) :
    5*(Q+1)*S ≤ 2*Q^2 := by
  have ha : 3 ≤ S := by nlinarith
  have hh : 5*(Q+1) ≤ 2*Q*S := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right hh hS,congrArg (fun x => 2*Q*x) he]

lemma far (hm : Middle (q:ℝ) t s d) (hv : q^2*(s+2)/10 < t) :
    (q:ℝ)^(t-d) ≤ t.choose d ∧ (q:ℝ)^(s+1) ≤ B t s := by
  have hq := hm.big
  have hd := hm.deg
  have ht := hm.pos
  rw [Nat.div_lt_iff_lt_mul (by decide),mul_comm t] at hv
  have hv' : (q:ℝ)^2*((s:ℝ)+2) < 10*t := by exact_mod_cast hv
  have hb := far_aux hq (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity))
  constructor
  · have hg : ((q:ℝ)+1)*(((t-d:ℕ):ℝ)+1) ≤ 2*t := by
      linarith only [hv',mul_le_mul_of_nonneg_right hb (show 0 ≤ (s:ℝ)+2 by positivity),
        mul_le_mul_of_nonneg_left (near_top hm) (show 0 ≤ (q:ℝ)+1 by positivity)]
    rw [← Nat.choose_symm hd]
    have he : (d:ℝ)+((t-d:ℕ):ℝ) = t := by exact_mod_cast Nat.add_sub_of_le hd
    have hw := choose_power (t:=d) (l:=t-d) (S:=(q:ℝ)) (by linarith) (by linarith)
    rw [Nat.add_sub_of_le hd] at hw
    exact hw
  have hu : (q:ℝ)*((s:ℝ)+2) ≤ t := by
    linarith only [hv',mul_le_mul_of_nonneg_right
      (show 10*(q:ℝ) ≤ (q:ℝ)^2 by nlinarith) (show 0 ≤ (s:ℝ)+2 by positivity)]
  have hf : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hh : ((2*t-1:ℕ):ℝ)+1=2*t := by exact_mod_cast (by omega : 2*t-1+1=2*t)
  have hw := choose_power (t:=2*t-1) (l:=s+1) (S:=(q:ℝ)) (by linarith)
    (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) s])
  rw [show 2*t-1+(s+1)=2*t+s by omega] at hw
  exact hw

open Polynomial GammaBezoutAux

theorem large {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
    (hm : Middle (Fintype.card K) t s d)
    (hv : (Fintype.card K)^2*(s+2)/10 < t)
    (hg : g.Monic) (he : g.natDegree = t+1) (ha : IsCoprime a g) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤ budget (Fintype.card K) (t+1+s) (t+1) d := by
  obtain ⟨h1,h2⟩ := far hm hv
  have hd := hm.deg
  have hq : (1:ℝ) ≤ Fintype.card K := by linarith [hm.big]
  have h := via_pairs hg ha (show d ≤ t+1+s by omega)
  rw [he,Nat.add_sub_cancel_left] at h
  rw [budget_split (by positivity) hm.pos]
  refine h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity)
    (le_trans (pow_le_pow_right₀ hq (show max s (min d (t+1+s-d)) ≤ t-d+(s+1) by omega))
      ?_)) (by norm_num))
  rw [pow_add]
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_sqrt.mpr hq)))

end GammaProg.Prices
end


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Finish
section
/- Allow the test count to vary with the degree of each signal. -/
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
open GpFruit.Nuclear.Cube GammaProg.Pins GammaProg.Ranks
variable {p b n m s t d j z : ℕ} [Fact p.Prime] [NeZero b]
variable {i k u e l : ℕ}

def terms (t z d u : ℕ) :=
  (t+(z-1)).choose (z-1) * t.choose d * (t+u).choose (u+1)

def charge (t z d l i : ℕ) :=
  if i ≤ l then terms t z d (l-i) else 0

def bill (s z R F : ℕ) := (2*(s+3-z)*R + 2*z*F) / (s+5)

def owed (t s z d i : ℕ) :=
  bill s z (due t s d i) (charge t z d (s+1) i)

def cap (t s z d : ℕ) :=
  (6*(s+3-z)+2)*(t.choose d * Small.B t s) / (3*(s+5))

lemma short_terms (hu : u ≤ z-1) (t e : ℕ) :
    score (t+1) e u ≤ terms (t+1) z e u := by
  refine (score_le _ _ _).trans ((row_upper (by omega : 1 ≤ t+1) e u).trans ?_)
  have hm := Principal.split_multi (u+1) t t
  rw [Nat.multichoose_eq,Nat.multichoose_eq,show u+1+(t+t)-1=2*(t+1)-2+u by omega,
    show u+1+t-1=t+u by omega,← Nat.choose_symm (show t+t ≤ 2*(t+1)-2+u by omega),
    show 2*(t+1)-2+u-(t+t)=u by omega] at hm
  have h1 : (t+u).choose t ≤ (t+1+(z-1)).choose (z-1) := by
    rw [Nat.choose_symm_of_eq_add (show t+u=t+u from rfl)]
    have hf : (t+u).choose u ≤ (t+(z-1)).choose (z-1) := by
      rw [Nat.choose_symm_of_eq_add (show t+u=u+t by omega),
        Nat.choose_symm_of_eq_add (show t+(z-1)=z-1+t by omega)]
      exact Nat.choose_le_choose _ (by omega)
    exact hf.trans (Nat.choose_le_choose _ (by omega))
  have h2 : (t+u).choose t ≤ (t+1+u).choose (u+1) := by
    rw [Nat.choose_symm_of_eq_add (show t+1+u=u+1+t by omega)]
    exact Nat.choose_le_choose _ (by omega)
  unfold terms
  rw [mul_comm _ ((t+1).choose e),mul_assoc]
  exact Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul h1 h2))

lemma bill_add {R F : ℕ} (hh : 10*z+2 ≤ s+1) (M : ℕ) :
    bill s z R F + M ≤ bill s z (R+M) F := by
  rw [bill,bill,Nat.le_div_iff_mul_le (by omega),add_mul]
  have he := Nat.div_mul_le_self (2*(s+3-z)*R + 2*z*F) (s+5)
  linarith only [he,Nat.mul_le_mul_right M (show s+5 ≤ 2*(s+3-z) by omega)]

lemma bill_le {R F N : ℕ} (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1) (hu : u ≤ s+1)
    (ha : (u+4)*N ≤ 2*(u+2)*R)
    (hb : z-1 ≤ u+1 → (u+4)*N ≤ 2*(u+1-(z-1))*R + 2*(z-1+1)*F)
    (hc : u ≤ z-1 → R ≤ F) : N ≤ bill s z R F := by
  have hN : N ≤ 2*R := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u+4 by omega)
    linarith only [ha,Nat.zero_le R]
  rw [bill,Nat.le_div_iff_mul_le (by omega)]
  by_cases h : z-1 ≤ u+1
  · have h1 := hb h
    rw [Nat.sub_add_cancel hz] at h1
    have h2 := Nat.mul_le_mul_left (s+1-u) hN
    rw [show s+3-z=(s+1-u)+(u+1-(z-1)) by omega]
    have he : N*(s+5) = (s+1-u)*N + (u+4)*N := by
      rw [← add_mul,show s+1-u+(u+4)=s+5 by omega,mul_comm]
    rw [he]
    linarith only [h1,h2]
  have h3 := Nat.mul_le_mul_left (2*z) (hc (by omega))
  have h4 := Nat.mul_le_mul_left (s+1-u) hN
  have he : N*(s+5) = (s+1-u)*N + (u+4)*N := by
    rw [← add_mul,show s+1-u+(u+4)=s+5 by omega,mul_comm]
  rw [he]
  have hf : (s+1-u)*R+(u+2)*R = (s+3-z)*R+z*R := by
    rw [← add_mul,← add_mul,show s+1-u+(u+2)=s+3-z+z by omega]
  linarith only [h3,h4,ha,hf]

lemma test_bound {α β : Fin (t+1) → Bar p} (hp : 2 ≤ p) (h : Regular b 1 α β)
    (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1) (hu : u ≤ s+1) (he : e ≤ t) :
    Sheet p (GpFruit.radius p u ^ b) (signal b (t+1+u) e 1 α β)
      (bill s z (row (t+1) e u) (terms (t+1) z e u)) := by
  have hp' : Sheet p (GpFruit.radius p u ^ b) (probe b (t+1+u) e 1 α β)
      (bill s z (score (t+1) e u) (terms (t+1) z e u)) := by
    by_cases ht : 1 ≤ t
    · obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht he u
      apply hr.sheet
      apply bill_le hz hh hu (probe_rank_sharp hp h ht he hr) _ (fun hs => short_terms hs _ _)
      intro hs
      have hw := weighed hp h ht he hr hs
      simpa only [terms,Mesh.count,add_comm (z-1) (t+1),
        Nat.choose_symm_of_eq_add (show t+1+(z-1)=t+1+(z-1) by rfl),
        show t+u+1=t+1+u by omega,mul_assoc] using hw
    have ht0 : t = 0 := by omega
    have he0 : e = 0 := by omega
    subst t e
    apply ((Sheet.zero p _).mono (Nat.zero_le _)).congr
    intro j _
    simp [probe,crown]
  rcases he.eq_or_lt with he|he
  · subst e
    obtain ⟨v,hv,hev⟩ := probe_constant h u
    have h1 := constant_sheet p (GpFruit.radius p u ^ b)
      (T:=fun _ => v) ⟨v,hv,fun _ _ => rfl⟩
    rw [← score_credit]
    exact ((hp'.add h1).mono (bill_add hh _)).congr fun j hj => (hev j hj).symm
  rw [probe_lt he] at hp'
  simpa only [score,ite_eq_right (by omega : e+1 ≠ t+1),Nat.sub_zero] using hp'


lemma charge_sum (ht : 1 ≤ t) (hk : l ≤ k) (z d : ℕ) :
    (∑ i ∈ range (k+1), charge t z d l i) ≤
      (t+(z-1)).choose (z-1) * t.choose d * (t+l+1).choose (l+1) := by
  unfold charge
  rw [← sum_filter]
  have he : (range (k+1)).filter (fun i => i ≤ l) = range (l+1) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    omega
  have hr := sum_range_reflect (terms t z d) (l+1)
  rw [Nat.add_sub_cancel] at hr
  rw [he,hr]
  simp only [terms,← mul_sum]
  apply Nat.mul_le_mul_left
  have hh := hockey (t-1) (l+1)
  rw [sum_range_succ',show t-1+(l+1)+1=t+l+1 by omega] at hh
  simp only [show ∀ i : ℕ, t-1+(i+1)=t+i from fun i => by omega] at hh
  exact le_of_eq_of_le rfl ((Nat.le_add_right _ _).trans_eq hh)

lemma charge_next (t z d l i : ℕ) :
    charge t z d (l+1) (i+1) = charge t z d l i := by
  simp only [charge,Nat.add_le_add_iff_right,Nat.add_sub_add_right]

lemma degree_next (ht : 1 ≤ t) (hd : d ≤ t) :
    t.choose (d-1) ≤ t*t.choose d := by
  cases d with
  | zero => simpa
  | succ d =>
    rw [Nat.add_sub_cancel]
    calc
      _ ≤ t.choose d*(t-d) := Nat.le_mul_of_pos_right _ (by omega)
      _ = t.choose (d+1)*(d+1) := (Nat.choose_succ_right_eq _ _).symm
      _ ≤ _ := by rw [mul_comm t]; gcongr

lemma terms_ratio (hl : 2 ≤ l) (t : ℕ) :
    3*((t+l+1).choose (l+1) + t*(t+l).choose l) ≤ 4*(t+1)*(t+l).choose l := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < l+1 by omega)
  rw [mul_assoc 3,add_mul,← Nat.add_one_mul_choose_eq]
  have hh : 3*((t+l+1)+t*(l+1)) ≤ 4*(t+1)*(l+1) := by nlinarith
  convert Nat.mul_le_mul_right ((t+l).choose l) hh using 1 <;> ring

lemma split_cost (hz : 1 ≤ z) (hl : 2 ≤ l) (t : ℕ) :
    3*z*((t+(z-1)).choose (z-1)*((t+l+1).choose (l+1)+t*(t+l).choose l)) ≤
      Prices.cost z l t := by
  have hh : (t+(z-1)).choose (z-1)*(t+1) ≤ (t+z).choose z*z := by
    have he := Nat.add_one_mul_choose_eq (t+(z-1)) (z-1)
    rw [show t+(z-1)+1=t+z by omega,Nat.sub_add_cancel hz] at he
    rw [← he,mul_comm (t+z)]
    exact Nat.mul_le_mul_left _ (by omega)
  have h1 := Nat.mul_le_mul_left (z*(t+(z-1)).choose (z-1)) (terms_ratio hl t)
  have h2 := Nat.mul_le_mul_right (4*z*(t+l).choose l) hh
  unfold Prices.cost
  linarith only [h1,h2]

lemma total_charge (ht : 1 ≤ t) (hd : d ≤ t) (hz : 1 ≤ z) (hs : 2 ≤ s)
    (hc : Prices.cost z (s+1) t ≤ Small.B t s) (hk : s+1 ≤ k) :
    3*z*((∑ i ∈ range (k+1), charge t z d (s+1) i) +
      ∑ i ∈ range (k+1), charge t z (d-1) (s+1) (i+1)) ≤
      t.choose d * Small.B t s := by
  simp_rw [charge_next]
  have h1 := charge_sum ht hk z d
  have h2 := charge_sum ht (by omega : s ≤ k) z (d-1)
  have h3 := h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (degree_next ht hd)))
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add h1 h3)).trans ?_
  rw [show t+(s+1)=t+s+1 by omega]
  have h4 := (split_cost hz (by omega : 2 ≤ s+1) t).trans hc
  rw [show t+(s+1)=t+s+1 by omega] at h4
  convert Nat.mul_le_mul_left (t.choose d) h4 using 1
  ring


lemma cap_of_sum {N F : ℕ}
    (hn : N*(s+5) ≤ 2*(s+3-z)*(t.choose d * Small.B t s) + 2*z*F)
    (hc : 3*z*F ≤ t.choose d * Small.B t s) : N ≤ cap t s z d := by
  rw [cap,Nat.le_div_iff_mul_le (by positivity)]
  linarith only [hn,hc]

lemma owed_mul (t s z d i : ℕ) :
    owed t s z d i * (s+5) ≤ 2*(s+3-z)*due t s d i + 2*z*charge t z d (s+1) i :=
  Nat.div_mul_le_self _ _

lemma owed_pair (t s z d i : ℕ) :
    (owed t s z d i + if d = 0 then 0 else owed t s z (d-1) (i+1))*(s+5) ≤
      2*(s+3-z)*(due t s d i + if d = 0 then 0 else due t s (d-1) (i+1)) +
      2*z*(charge t z d (s+1) i + charge t z (d-1) (s+1) (i+1)) := by
  have ha := owed_mul t s z d i
  have hb := owed_mul t s z (d-1) (i+1)
  split
  · simp only [add_zero,mul_add]
    linarith only [ha,Nat.zero_le (2*z*charge t z (d-1) (s+1) (i+1))]
  linarith only [ha,hb]

lemma owed_inside (ht : 1 ≤ t) (hd : d < t) (hz : 1 ≤ z) (hs : 2 ≤ s)
    (hc : Prices.cost z (s+1) t ≤ Small.B t s) (hk : k+d=t+1+s) :
    (∑ i ∈ range (k+1), (owed t s z d i + if d = 0 then 0 else owed t s z (d-1) (i+1))) ≤
      cap t s z d := by
  refine cap_of_sum ?_ (total_charge ht hd.le hz hs hc (by omega : s+1 ≤ k))
  rw [← due_count ht hd hk,sum_mul,← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => owed_pair _ _ _ _ _

lemma owed_edge (ht : 1 ≤ t) (hz : 1 ≤ z) (hs : 2 ≤ s)
    (hh : 10*z+2 ≤ s+1) (hc : Prices.cost z (s+1) t ≤ Small.B t s) :
    Nat.multichoose t (s+1) + (∑ i ∈ range (s+2), owed t s z (t-1) (i+1)) ≤
      cap t s z t := by
  refine cap_of_sum ?_ (total_charge ht (le_refl t) hz hs hc (le_refl (s+1)))
  rw [← top_count ht,add_mul,mul_add (2*_),add_assoc]
  have ha := Nat.mul_le_mul_left (Nat.multichoose t (s+1)) (show s+5 ≤ 2*(s+3-z) by omega)
  rw [mul_comm _ (2*_)] at ha
  apply Nat.add_le_add ha
  rw [sum_mul,mul_add (2*z),add_left_comm]
  refine le_add_of_nonneg_of_le (Nat.zero_le _) ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => owed_mul _ _ _ _ _

lemma signal_one_sheet (hp : 2 ≤ p) (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1)
    {α β : Fin t → Bar p} (ha : Regular b 1 α β)
    (he : e < t) (hn : e ≤ n) (hi : i+n=t+1+s) :
    Sheet p (GpFruit.radius p s ^ b)
      (fun j => (((p^b:ℕ):ℤ)^i)^j * signal b n e 1 α β j) (owed t s z e i) := by
  by_cases hl : i ≤ s+1
  · rw [owed,due,charge,ite_eq_left hl,ite_eq_left hl]
    cases t with
    | zero => omega
    | succ t =>
      have h0 := test_bound hp ha hz hh (by omega : s+1-i ≤ s+1) (by omega : e ≤ t)
      rw [show t+1+(s+1-i) = n by omega,GpFruit.radius] at h0
      exact shift_scale h0 (by omega)
  have h0 := outside ha hn (by omega : n ≤ t)
  apply (shift_scale (i:=i) (k:=0) _ (by omega)).mono (Nat.zero_le _)
  simpa only [pow_zero,inv_one,one_pow] using h0

variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

lemma charged_slice (hp : 2 ≤ p) (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1)
    (ha : Regular b 1 x y) (hd : d < t)
    (hk : k+d=t+1+s) (hi : i ≤ k) :
    Sheet p (GpFruit.radius p s ^ b) (fun j =>
      (((p^b:ℕ):ℤ)^i)^j * signal b (k-i+d) d 1 (tail x) (advanced x y i) j +
      if d = 0 then 0 else
        (((p^b:ℕ):ℤ)^(i+1))^j * signal b (k-i+(d-1)) (d-1) 1 (tail x)
          (advanced x y (i+1)) j)
      (owed t s z d i + if d = 0 then 0 else owed t s z (d-1) (i+1)) := by
  have h0 := signal_one_sheet (i:=i) (n:=k-i+d) hp hz hh (advance_regular ha i) hd
    (by omega) (by omega)
  by_cases hd0 : d = 0
  · simpa only [ite_eq_left hd0,add_zero] using h0
  simp only [ite_eq_right hd0]
  exact h0.add (signal_one_sheet hp hz hh (advance_regular ha (i+1))
    (by omega) (by omega) (by omega))

theorem charged_packet (hp : 2 ≤ p) (ht : 1 ≤ t) (hd : d ≤ t) (hs : 2 ≤ s)
    (hz : 1 ≤ z) (hh : 10*z+2 ≤ s+1) (hc : Prices.cost z (s+1) t ≤ Small.B t s)
    (ha : Regular b 1 x y) (hk : k+d=t+1+s) :
    Sheet p (GpFruit.radius p s ^ b) (packet b k d x y) (cap t s z d) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    rw [show k = s+1 by omega]
    let R := GpFruit.radius p s ^ b
    let f (i j : ℕ) := (((p^b:ℕ):ℤ)^(i+1))^j *
        signal b (s+1-i+(t-1)) (t-1) 1 (tail x) (advanced x y (i+1)) j
    have hf (i : ℕ) (hi : i ∈ range (s+2)) : Sheet p R (f i) (owed t s z (t-1) (i+1)) := by
      have hil := mem_range.mp hi
      exact signal_one_sheet hp hz hh (advance_regular ha (i+1)) (by omega)
        (Nat.le_add_left _ _) (by omega)
    have hb := constant_sheet p R (bottom_fixed ha (s+1))
    apply ((hb.add (Sheet.sum _ hf)).mono (owed_edge ht hz hs hh hc)).congr
    intro j _
    simp only [packet,bottomLine,ite_eq_right (by omega : t ≠ 0),sum_add_distrib,f]
  exact (Sheet.sum (range (k+1)) (fun i hi => charged_slice hp hz hh ha hd hk
    (Nat.le_of_lt_succ (mem_range.mp hi)))).mono (owed_inside ht hd hz hs hc hk)


/- Estimate the negative part on each absolute value band. -/
theorem negative_general_charged (hp : 2 ≤ p) (h : Regular b τ x y)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (ht : 1 ≤ t) (hd : d ≤ t)
    (htwo : 2 ≤ s) (hz0 : 1 ≤ z) (hwide : 10*z+2 ≤ s+1)
    (hcost : Prices.cost z (s+1) t ≤ Small.B t s)
    (hd₀ : PowerData (probe b (t+1+s) d τ x y) r a c)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ cap t s z d := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  let _ : NeZero (orderOf τ) := ⟨(orderOf_pos τ).ne'⟩

  have ha := h.power (orderOf τ)
  rw [pow_orderOf_eq_one] at ha
  apply negative_probe hp (by simpa) h (pow_orderOf_eq_one τ) hd (by omega) hd₀ _ ι hu hr
  rw [Nat.add_sub_cancel_left]
  exact charged_packet hp ht hd htwo hz0 hwide hcost ha (by omega)

def reduced_charged (q : ℝ) (t d s z : ℕ) :=
  let first := 2*(s+2)*row (t+1) d s / (s+4)
  let second := cap t s z d
  (first:ℝ) * Real.sqrt q^s + (second:ℝ) * (q/(q-1) * Real.sqrt q^(s+1))

def adjusted_charged (q : ℝ) (t d s z : ℕ) :=
  let first := 2*(s+2)*score (t+1) d s / (s+4)
  let second := cap t s z d
  (first:ℝ) * Real.sqrt q^s + (second:ℝ) * (q/(q-1) * Real.sqrt q^(s+1))

theorem adjusted_bound_charged (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (htwo : 2 ≤ s) (hz0 : 1 ≤ z) (hwide : 10*z+2 ≤ s+1)
    (hcost : Prices.cost z (s+1) t ≤ Small.B t s)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(probe b (t+1+s) d τ x y 1 : ℝ)| ≤ adjusted_charged (p^b:ℕ) t d s z := by
  obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht hd s
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hg := growth_probe h ht hd s
  have hs : 0 < Real.sqrt (p^b:ℕ) := Real.sqrt_pos_of_pos (by linarith)
  have hl : (∑ z ∈ r,a z) ≤ 2*(s+2)*score (t+1) d s / (s+4) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact probe_rank_sharp hp h ht hd hr
  have hc : Band ((p^b:ℕ):ℝ) (fun z => ‖ι z‖) r c
      (cap t s z d) := by
    intro u hu R hR
    exact negative_general_charged hp h ht hd htwo hz0 hwide hcost hr ι hu ⟨R,hR⟩
  have hi (z : ℂ_[p]) (hz : z ∈ r) : 0 < ‖ι z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hr.1 hz))
  refine (hr.at_one ι).trans (add_le_add ?_ (hc.tight hq hi (pow_pos hs _).le ?_))
  · refine (mass r a _ (pow_pos hs s).le ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl) (by positivity))
    exact fun z hz ha => positive_height hp h ht hd hr ι z hz (Nat.pos_of_ne_zero ha)
  exact fun z hz ha => hr.poles ι hs hg hz (.inr ha)


lemma general_mass_charged (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (htwo : 2 ≤ s) (hz0 : 1 ≤ z) (hwide : 10*z+2 ≤ s+1)
    (hcost : Prices.cost z (s+1) t ≤ Small.B t s)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(measured b (t+1+s) d τ x y : ℝ)| ≤ reduced_charged (p^b:ℕ) t d s z := by
  have hh := adjusted_bound_charged hp h ht hd s htwo hz0 hwide hcost hq
  rw [← signal_one]
  rcases hd.eq_or_lt with hd|hd
  · subst d
    have hx := abs_sub_le (signal b (t+1+s) t τ x y 1:ℝ) (probe b (t+1+s) t τ x y 1:ℝ) 0
    simp only [sub_zero] at hx
    refine hx.trans ?_
    refine le_trans (add_le_add (probe_distance h s) hh) ?_
    have hq₀ : 1 ≤ Real.sqrt (p^b:ℕ) := Real.one_le_sqrt.mpr (by linarith)
    have h1 := credit (W:=2*(s+2)) (w:=s+4) (by omega) (by omega)
      (score (t+1) t s) ((t+s).choose s)
    rw [score_credit] at h1
    unfold adjusted_charged reduced_charged
    dsimp only
    rw [← add_assoc,add_comm (((t+s).choose s):ℝ)]
    apply add_le_add_left
    refine le_trans (add_le_add (le_refl _)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (n:=s) hq₀))) ?_
    rw [← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
  rw [probe_lt hd] at hh
  simpa only [adjusted_charged,score,ite_eq_right (by omega : d+1 ≠ t+1),Nat.sub_zero,reduced_charged] using hh

open Polynomial

theorem prog_uniform_charged {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    {g a : K[X]} (hp : 2 ≤ p) (hq : 10 ≤ Fintype.card K) (ht : 1 ≤ t) (hd : d ≤ t)
    (hsq : Squarefree g) (he : g.natDegree = t+1) (ha : IsCoprime a g) (s : ℕ)
    (htwo : 2 ≤ s) (hz0 : 1 ≤ z) (hwide : 10*z+2 ≤ s+1)
    (hcost : Prices.cost z (s+1) t ≤ Small.B t s) :
    |prog (t+1+s) d g a| ≤ reduced_charged (Fintype.card K) t d s z := by
  obtain ⟨l,_,hl⟩ := FiniteField.card K p
  let _ : NeZero (l:ℕ) := ⟨l.pos.ne'⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let f := (IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom
  obtain ⟨π,α,β,hi,hu,hv,hn,hw⟩ := actual_words f hl
    (show d ≤ t+1+s by omega) hsq he ha
  rw [hw,hl]
  rw [hl] at hq
  exact general_mass_charged hp ⟨hi,hu,hv,hn⟩ ht hd s htwo hz0 hwide hcost (by exact_mod_cast hq)
end GammaProg.Labels
end

noncomputable section
open Finset Polynomial GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
open Ranks Labels
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {t s d z : ℕ} {q : ℝ}

lemma charged_balance {A N : ℝ} (hq : 10 ≤ q) (hs : 8 ≤ s)
    (hz : z ≤ s+3) (hw : 2*((s:ℝ)+5) ≤ q*(2*z+3))
    (ha : 0 ≤ A) (h : N * (3*(s+5)) ≤ (6*((s+3-z:ℕ):ℝ)+2) * A) :
    N * (q/(q-1) * Real.sqrt q ^ (s+1)) + 25/18 * A ≤ 2 * A * Real.sqrt q ^ (s+1) := by
  have ht : 0 < q-1 := by linarith
  rw [Nat.cast_sub hz,Nat.cast_add,Nat.cast_ofNat] at h
  have h1 : N * (3*((s:ℝ)+5)) * q ≤ (6*(s+5)-1) * A * (q-1) := by
    linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ q),
      mul_le_mul_of_nonneg_right hw ha, ha]
  have h2 : 25/18 * (3*((s:ℝ)+5)) ≤ Real.sqrt q^(s+1) := by
    have hs' : (8:ℝ) ≤ s := by exact_mod_cast hs
    have hh : 0 ≤ ((s:ℝ)+5)*(s-8) := mul_nonneg (by positivity) (by linarith)
    linarith only [mean_room hq (by omega : 2 ≤ s), hh]
  have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.sqrt_nonneg q) (s+1))
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg ha ht.le)
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < 3*((s:ℝ)+5) by positivity)
  linarith only [h3,h4]

lemma reducing_charged (hq : 10 ≤ q) (hs : 8 ≤ s) (hz : z ≤ s+3)
    (hw : 2*((s:ℝ)+5) ≤ q*(2*z+3)) (ht : 1 ≤ t) :
    reduced_charged q t d s z + 25/18 * ((t.choose d:ℝ) * B t s) ≤
      budget q (t+1+s) (t+1) d := by
  let M := 2*(s+2)*row (t+1) d s / (s+4)
  let N := cap t s z d
  have hm : M ≤ 2 * ((t+1).choose d * A t s) := by
    have ha := row_upper (m:=t+1) (by omega) d s
    rw [show 2*(t+1)-2 = 2*t by omega] at ha
    change row (t+1) d s ≤ (t+1).choose d * A t s at ha
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s+4 by omega)
    have hl : M*(s+4) ≤ 2*(s+2)*row (t+1) d s := Nat.div_mul_le_self _ _
    linarith only [hl,Nat.mul_le_mul_left (2*(s+2)) ha,Nat.zero_le ((t+1).choose d * A t s)]
  have hn : N * (3*(s+5)) ≤ (6*(s+3-z)+2) * (t.choose d * B t s) :=
    Nat.div_mul_le_self _ _
  have he := charged_balance (s:=s) (A:=(t.choose d:ℝ) * B t s) (N:=N) hq hs hz hw
    (by positivity) (by exact_mod_cast hn)
  have hf := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hm)
    (pow_nonneg (Real.sqrt_nonneg q) s)
  push_cast at hf
  rw [budget_split (by linarith) ht]
  change M * Real.sqrt q^s + N * (q/(q-1)*Real.sqrt q^(s+1)) + _ ≤ _
  linarith only [he,hf]

theorem remaining : Remaining K := by
  intro t s d g a hm hw hg he hsq ha
  by_cases hv : t ≤ (Fintype.card K)^2*(s+2)/10
  · obtain ⟨z,hz,hh,hg0,hc⟩ := Prices.price hm hw hv
    let p := ringChar K
    have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
    have hq : 10 ≤ Fintype.card K := by exact_mod_cast hm.big
    have hp := prog_uniform_charged (Fact.out : p.Prime).two_le hq hm.pos hm.deg hsq he ha s
      hm.two hz hh hc
    have hm' := Principal.mean_bound hg he hm.pos hm.deg (by omega) s
    refine (abs_sub _ _).trans ((add_le_add hp hm').trans ?_)
    exact reducing_charged hm.big (by omega) (by omega) (by exact_mod_cast hg0) hm.pos
  exact Prices.large hm (lt_of_not_ge hv) hg he ha

end GammaProg.Small
end


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.DswStepGammaProgression
section
theorem Conjectures.Goldbach.DswStepGammaProgression : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    let phi := fun g : Polynomial K => ((M g.natDegree).filter (fun Y => IsCoprime Y g)).card
    let mean := fun (n d : ℕ) (g : Polynomial K) =>
      (∑ Y ∈ (M n).filter (fun Y => IsCoprime Y g), G d Y) / (phi g : ℝ)
    let prog := fun (n d : ℕ) (g a : Polynomial K) =>
      ∑ Y ∈ (M n).filter (fun Y => g ∣ Y - a), G d Y
    ∀ n m d : ℕ, 2 ≤ m → m ≤ n → d < m → ∀ g ∈ M m, Squarefree g →
    ∀ a : Polynomial K, IsCoprime a g →
      |prog n d g a - mean n d g| ≤
      2 * ((m.choose d : ℝ) * (n+m-2).choose (2*m-2) +
        Real.sqrt q * (m-1).choose d * (n+m-2).choose (2*m-3)) * Real.sqrt (q ^ (n-m))) := by
  classical
  intro K _ _
  dsimp only
  intro n m d hm hn hd g hg hsq a ha
  have hg' : g ∈ GammaBezoutAux.mon m := by
    rw [GammaProg.mon_eq K]
    exact hg
  have h := GammaProg.complete_except GammaProg.Small.remaining hm hn hd hg' hsq ha
  unfold GammaProg.prog GammaProg.mean GammaProg.total GammaProg.phi GammaProg.unitsAt
    GammaProg.G GammaProg.mu GammaProg.budget at h
  rw [GammaProg.mon_eq K] at h
  exact h

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouFunctionFieldSawinVonMangoldtFiveSixths
section
/-!
Sesame7, 2026-12-24. Apache-2.0.
Sawin, Proposition 8.16, at theta = 5/6. See Gou, Wang and Xu, section 7.2.
Uses the verified DswStepGammaProgression of whymustihaveaname (89f874ab8),
including arithmetic by susuqqim. Adapted from my short divisor reduction.
The weight on i = 0 vanishes. For i at least the modulus degree, all unit
classes have the same sum. The remaining binomials cost at most 913 per
unit of degree difference, strictly less than 352 exp(1).
-/
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace Sesame7.Gou

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {f g a N : K[X]} {m n d j : ℕ}

/-- Monic divisors, including both endpoints. -/
def divisors (f : K[X]) : Finset K[X] :=
  (range (f.natDegree + 1)).biUnion fun i => (mon i).filter (· ∣ f)

lemma mem_D (hf : f.Monic) : g ∈ divisors f ↔ g.Monic ∧ g ∣ f := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp h
    exact ⟨(mem_mon_iff.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  · rintro ⟨hg,h⟩
    exact mem_biUnion.mpr ⟨g.natDegree, mem_range.mpr
      (Nat.lt_succ_of_le (natDegree_le_of_dvd h hf.ne_zero)),
      mem_filter.mpr ⟨mem_mon_iff.mpr ⟨hg,rfl⟩,h⟩⟩

lemma sum_D (f : K[X]) (w : K[X] → ℝ) :
    ∑ y ∈ divisors f, w y =
      ∑ j ∈ range (f.natDegree + 1), ∑ y ∈ (mon j).filter (· ∣ f), w y := by
  apply sum_biUnion
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro y hi hj
  exact hij ((mem_mon_iff.mp (mem_filter.mp hi).1).2.symm.trans
    (mem_mon_iff.mp (mem_filter.mp hj).1).2)

lemma sum_D_L (hf : f.Monic) : (∑ y ∈ divisors f, Λ y) = (f.natDegree : ℝ) := by
  rw [sum_D, ← sum_lambda_monic_divisors hf]
  have he : range (f.natDegree + 1) = insert 0 (Icc 1 f.natDegree) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [he, sum_insert (by simp)]
  have hz : ∑ y ∈ (mon 0).filter (· ∣ f), Λ y = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hd := (mem_mon_iff.mp (mem_filter.mp hy).1).2
    simp [Λ, primes, hd, sel]
  rw [hz,zero_add]
  rfl

lemma mul_flip (hf : f.Monic) (hg : g ∈ divisors f) :
    g * (f / g) = f := by
  have h := (mem_D hf).mp hg
  exact EuclideanDomain.mul_div_cancel' h.1.ne_zero h.2

lemma flip_D (hf : f.Monic) (hg : g ∈ divisors f) : f / g ∈ divisors f := by
  rw [mem_D hf]
  have hm := mul_flip hf hg
  exact ⟨((mem_D hf).mp hg).1.of_mul_monic_left (hm.symm ▸ hf),
    ⟨g, by rw [mul_comm,hm]⟩⟩

lemma flip_twice (hf : f.Monic) (hg : g ∈ divisors f) : f / (f / g) = g := by
  apply Eq.symm
  exact EuclideanDomain.eq_div_of_mul_eq_left
    ((mem_D hf).mp (flip_D hf hg)).1.ne_zero (mul_flip hf hg)

lemma D_order (hf : f.Monic) (hg : g ∈ divisors f) :
    divisors (f / g) = (divisors f).filter (fun x => g * x ∣ f) := by
  have hc := (mem_D hf).mp hg
  have hc' := (mem_D hf).mp (flip_D hf hg)
  ext x
  rw [mem_filter,mem_D hf,mem_D hc'.1]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx, dvd_trans h hc'.2⟩, (mul_flip hf hg) ▸ mul_dvd_mul_left g h⟩
  · rintro ⟨⟨hx,-⟩, h⟩
    refine ⟨hx, ?_⟩
    exact (mul_dvd_mul_iff_left hc.1.ne_zero).mp (by rwa [mul_flip hf hg])

lemma D_involution (hf : f.Monic) (w : K[X] → ℝ) :
    ∑ y ∈ divisors f, w (f / y) = ∑ y ∈ divisors f, w y := by
  refine sum_bij' (fun y _ => f / y) (fun y _ => f / y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ => flip_D hf
  · exact fun _ => flip_D hf
  · exact fun _ => flip_twice hf
  · exact fun _ => flip_twice hf

/-- A form of Möbius inversion that keeps the monic representatives. -/
lemma invert_L (μ : K[X] → ℝ)
    (hd : ∀ y : K[X], y.Monic → (∑ t ∈ divisors y, μ t) = if y = 1 then 1 else 0)
    (hf : f.Monic) :
    (∑ c ∈ divisors f, μ c * ((f/c).natDegree : ℝ)) = Λ f := by
  calc
    _ = ∑ c ∈ divisors f, ∑ y ∈ (divisors f).filter (fun y => c * y ∣ f),
            μ c * Λ y := by
      refine sum_congr rfl fun c hc => ?_
      rw [← D_order hf hc, ← mul_sum, sum_D_L ((mem_D hf).mp (flip_D hf hc)).1]
    _ = ∑ y ∈ divisors f, (∑ c ∈ divisors (f/y), μ c) * Λ y := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      rw [D_order hf hy, sum_mul, sum_filter]
      exact sum_congr rfl fun c _ => by rw [mul_comm c y]
    _ = Λ f := by
      have hm : f ∈ divisors f := (mem_D hf).mpr ⟨hf,dvd_refl f⟩
      rw [sum_eq_single_of_mem f hm]
      · rw [hd _ ((mem_D hf).mp (flip_D hf hm)).1, EuclideanDomain.div_self hf.ne_zero,
          ite_eq_left rfl, one_mul]
      intro y hy hne
      rw [hd _ ((mem_D hf).mp (flip_D hf hy)).1, ite_eq_right, zero_mul]
      intro e
      exact hne (by simpa only [e, mul_one] using mul_flip hf hy)

def Canceled (μ : K[X] → ℝ) : Prop :=
  ∀ y : K[X], y.Monic → (∑ t ∈ divisors y, μ t) = if y = 1 then 1 else 0

lemma conv_L (μ : K[X] → ℝ) (hd : Canceled μ) (hf : f.Monic) :
    Λ f = ∑ j ∈ range (f.natDegree + 1), (j:ℝ) *
      ∑ t ∈ (mon j).filter (· ∣ f), μ (f / t) := by
  rw [← invert_L μ hd hf, ← D_involution hf, sum_D]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have h := mem_mon_iff.mp (mem_filter.mp ht).1
  rw [flip_twice hf ((mem_D hf).mpr ⟨h.1,(mem_filter.mp ht).2⟩),h.2,mul_comm]

def weight (f : K[X]) : ℝ :=
  if h : ∃ (p : K[X]) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f = p^k then
    ((Classical.choose h).natDegree : ℝ) else 0

lemma weight_eq (f : K[X]) : weight f = Λ f := by
  unfold weight
  split
  · next h =>
    obtain ⟨k,h1,h2,h3,h4⟩ := Classical.choose_spec h
    exact (congrArg Λ h4 |>.trans (lambda_pow h1 h2 h3)).symm
  · next h =>
    symm
    unfold Λ
    refine sum_eq_zero fun p hp => ?_
    split
    · next he =>
      obtain ⟨k,hk,rfl⟩ := he
      obtain ⟨-,hi,-⟩ := mem_sel.mp hp
      obtain ⟨j,-,hj⟩ := mem_biUnion.mp (mem_sel.mp hp).1
      exact False.elim (h ⟨p,k,(mem_mon_iff.mp hj).1,hi,hk,rfl⟩)
    · rfl

/-- Coprimality costs at most the degree of the fixed polynomial. -/
lemma coprime_cost (hn : 1 ≤ n) (hg : g.Monic) :
    |(∑ y ∈ (mon n).filter (fun y => IsCoprime y g), Λ y) - (Fintype.card K : ℝ)^n| ≤
      g.natDegree := by
  obtain ⟨_,hE,hle⟩ := progression_avg hn hg
  -- Unfold the sum over residue fibres, as in GammaBezoutAux.progression_avg.
  have hdouble :
      ((sel (low (F := K) g.natDegree) (fun b => IsCoprime b g)).sum fun b =>
        (sel (mon (F := K) n) (fun f => g ∣ f - b)).sum Λ) =
      (sel (mon (F := K) n) (fun f => IsCoprime f g)).sum Λ := by
    have hfib : ∀ b ∈ sel (low (F := K) g.natDegree) (fun b => IsCoprime b g),
        sel (mon (F := K) n) (fun f => g ∣ f - b) =
          (sel (mon (F := K) n) (fun f => IsCoprime f g)).filter (fun f => f % g = b) := by
      intro b hb
      rw [mem_sel] at hb
      ext f
      simp only [mem_sel, Finset.mem_filter]
      constructor
      · rintro ⟨hf, hdvd⟩
        have hmod : f % g = b := (dvd_sub_iff_mod_eq hg hb.1).mp hdvd
        exact ⟨⟨hf, isCoprime_mod_iff.mp (hmod ▸ hb.2)⟩, hmod⟩
      · rintro ⟨⟨hf, _⟩, hmod⟩
        exact ⟨hf, (dvd_sub_iff_mod_eq hg hb.1).mpr hmod⟩
    rw [Finset.sum_congr rfl (fun b hb => congr_arg (fun s => s.sum Λ) (hfib b hb))]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.sum_ite_eq]
    have hmem : f % g ∈ sel (low (F := K) g.natDegree) (fun b => IsCoprime b g) := by
      rw [mem_sel] at hf ⊢
      exact ⟨mod_mem_low hg f, isCoprime_mod_iff.mpr hf.2⟩
    simp [hmem]
  rw [hdouble] at hE
  unfold sel at hE hle
  rw [hE, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle

/-- Weighted binomial-theorem estimate, with the weight chosen at the
worst endpoint m = 5 n / 6. -/
lemma choose_exponential {l h : ℕ} (hh : h ≤ l) :
    (l.choose h : ℝ) ≤ (11/10:ℝ)^l * 10^(l-h) := by
  let j := l - h
  have hj : j ∈ range (l+1) := mem_range.mpr (by dsimp [j]; omega)
  have hu := single_le_sum (f := fun i : ℕ => (1/10:ℝ)^i * 1^(l-i) * l.choose i)
    (fun i _ => by positivity) hj
  rw [← add_pow, one_pow, mul_one, show (1/10:ℝ)+1 = 11/10 by norm_num] at hu
  change ((1/10:ℝ) ^ (l-h) * l.choose (l-h)) ≤ _ at hu
  rw [Nat.choose_symm hh,one_div,inv_pow,mul_comm,← div_eq_mul_inv] at hu
  exact (div_le_iff₀ (by positivity : (0:ℝ) < 10^(l-h))).mp hu

lemma choose_product {r i : ℕ} (hm : 2 ≤ m) (hs : 6*m ≤ 5*n)
    (hr : r ≤ m) (hi : 2*m-3 ≤ i) (hu : i ≤ n+m-2) (j : ℕ) :
    (r.choose j : ℝ) * (n+m-2).choose i ≤ 10 * (913:ℝ)^(n-m) := by
  have ha : (r.choose j : ℝ) ≤ 2^(5*(n-m)) := by
    exact_mod_cast (GammaBezoutAux.choose_le_two_pow r j).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 5*(n-m)))
  calc
    _ ≤ (2:ℝ)^(5*(n-m)) * ((11/10:ℝ)^(11*(n-m)) * 10^(n-m+1)) := by
      refine mul_le_mul ha ((choose_exponential hu).trans ?_) (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    _ = 10 * ((2:ℝ)^5 * (11/10)^11 * 10)^(n-m) := by
      rw [pow_mul, pow_mul, pow_succ (10:ℝ), mul_pow, mul_pow]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

def price (q : ℝ) (n m j : ℕ) :=
  2 * ((m.choose j : ℝ) * (n+m-2).choose (2*m-2) +
    Real.sqrt q * (m-1).choose j * (n+m-2).choose (2*m-3)) * Real.sqrt (q ^ (n-m))

def loss (q : ℝ) (n m : ℕ) :=
  20 * (1 + Real.sqrt q) * 913^(n-m) * Real.sqrt (q^(n-m))

lemma price_le {q : ℝ} (hm : 2 ≤ m) (hs : 6*m ≤ 5*n) (j : ℕ) :
    price q n m j ≤ loss q n m := by
  have h₁ := choose_product (i:=2*m-2) hm hs (le_refl m) (by omega) (by omega) j
  have h₂ := choose_product (i:=2*m-3) hm hs (Nat.sub_le m 1) (by omega) (by omega) j
  unfold price loss
  rw [mul_assoc (Real.sqrt q)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg q)]

def count (n : ℕ) (g a : K[X]) :=
  ∑ y ∈ (mon n).filter (fun y => g ∣ y - a), Λ y

def totalL (n : ℕ) (g : K[X]) :=
  ∑ y ∈ (mon n).filter (fun y => IsCoprime y g), Λ y

def φ (g : K[X]) : ℕ := ((mon g.natDegree).filter (fun y => IsCoprime y g)).card

def mark (μ : K[X] → ℝ) (i : ℕ) (y : K[X]) :=
  ∑ t ∈ (mon i).filter (· ∣ y), μ (y / t)

def localSum (μ : K[X] → ℝ) (n i : ℕ) (g a : K[X]) :=
  ∑ y ∈ (mon n).filter (fun y => g ∣ y-a), mark μ i y

def avg (μ : K[X] → ℝ) (n i : ℕ) (g : K[X]) :=
  (∑ y ∈ (mon n).filter (fun y => IsCoprime y g), mark μ i y) / (φ g : ℝ)

lemma L_sum (μ : K[X] → ℝ) (hd : Canceled μ) (P : K[X] → Prop) :
    (∑ y ∈ (mon n).filter P, Λ y) =
      ∑ i ∈ range (n+1), (i:ℝ) * ∑ y ∈ (mon n).filter P, mark μ i y := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨h1,h2⟩ := mem_mon_iff.mp (mem_filter.mp hy).1
  rw [conv_L μ hd h1,h2]
  rfl

lemma AP_eq (μ : K[X] → ℝ) (hd : Canceled μ) :
    count n g a - totalL n g / (φ g : ℝ) =
      ∑ i ∈ range (n+1), (i:ℝ) * (localSum μ n i g a - avg μ n i g) := by
  unfold count totalL
  rw [L_sum μ hd, L_sum μ hd, Finset.sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [mul_sub, mul_div_assoc]; rfl

structure Progression (μ : K[X] → ℝ) : Prop where
  cancel : Canceled μ
  phi : ∀ g : K[X], g.Monic → 0 < φ g
  low : ∀ {g a : K[X]} {n i : ℕ}, g.Monic → Squarefree g → IsCoprime a g →
    2 ≤ g.natDegree → g.natDegree ≤ n → i < g.natDegree →
      |localSum μ n i g a - avg μ n i g| ≤ price (Fintype.card K) n g.natDegree i
  high : ∀ {g a : K[X]} {n i : ℕ}, g.Monic → IsCoprime a g →
    g.natDegree ≤ i → i ≤ n → localSum μ n i g a = avg μ n i g

theorem AP_centered (μ : K[X] → ℝ) (hp : Progression μ)
    (hg : g.Monic) (hsq : Squarefree g) (ha : IsCoprime a g)
    (hs : 6*g.natDegree ≤ 5*n) :
    |count n g a - totalL n g / (φ g : ℝ)| ≤
      ((n:ℝ)+1) * n * loss (Fintype.card K) n g.natDegree := by
  have h0 : 0 ≤ loss (Fintype.card K) n g.natDegree := by unfold loss; positivity
  rw [AP_eq μ hp.cancel]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (n+1), (n:ℝ) * loss (Fintype.card K) n g.natDegree := by
      refine sum_le_sum fun i hi => ?_
      have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      by_cases hlarge : g.natDegree ≤ i
      · rw [hp.high hg ha hlarge hin,sub_self,mul_zero,abs_zero]
        positivity
      by_cases he : i = 0
      · simp only [he,Nat.cast_zero,zero_mul,abs_zero]
        positivity
      have hm : 2 ≤ g.natDegree := by omega
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (Nat.cast_le.mpr hin)
        ((hp.low hg hsq ha hm (by omega) (by omega)).trans (price_le hm hs _))
        (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

lemma absorb_poly : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ((n:ℝ)+1)^4 * (99/100:ℝ)^n ≤ C := by
  obtain ⟨B,hB⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).bddAbove_range
  refine ⟨2 * (|B|+1),by positivity,fun n => ?_⟩
  have h := hB (Set.mem_range_self (f := fun k : ℕ => (k:ℝ)^4 * (99/100:ℝ)^k) (n+1))
  rw [Nat.cast_add, Nat.cast_one, pow_succ (99/100:ℝ) n] at h
  linarith only [h, le_abs_self B, abs_nonneg B]

def mobius (g : K[X]) : ℝ :=
  if Squarefree g then (-1:ℝ)^(UniqueFactorizationMonoid.normalizedFactors g).card else 0

omit [Fintype K] in
lemma mu_eq : (mobius (K:=K)) = GammaProg.mu := by
  exact congrArg (@mobius K _) (Subsingleton.elim _ (Classical.typeDecidableEq K))

lemma progression : Progression (mobius (K:=K)) := by
  rw [mu_eq]
  constructor
  · intro y hy
    rw [sum_D]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    have he := GammaProg.cancel_mu hy
    by_cases ht : y = 1
    · rw [ite_eq_left ht,Complex.ofReal_one]
      rw [ite_eq_left ht] at he
      exact he
    · rw [ite_eq_right ht,Complex.ofReal_zero]
      rw [ite_eq_right ht] at he
      exact he
  · intro g hg
    exact GammaProg.phi_pos hg
  · intro g a n i hg hsq ha hm hn hi
    exact GammaProg.complete_except GammaProg.Small.remaining hm hn hi
      (mem_mon_iff.mpr ⟨hg,rfl⟩) hsq ha
  · intro g a n i hg ha hd hn
    change GammaProg.prog n i g a =
      GammaProg.total n i g / (GammaProg.phi g : ℝ)
    have hpos : (0:ℝ) < GammaProg.phi g := by exact_mod_cast GammaProg.phi_pos hg
    apply (eq_div_iff hpos.ne').mpr
    rw [← GammaProg.sum_prog hg]
    calc
      _ = ∑ _b ∈ GammaProg.unitsAt g, GammaProg.prog n i g a := by
        rw [sum_const,nsmul_eq_mul,mul_comm]; rfl
      _ = _ := by
        refine sum_congr rfl fun b hb => ?_
        have hc : IsCoprime b g := (mem_filter.mp hb).2
        apply Complex.ofReal_injective
        rw [GammaProg.Principal.large_prog hg ha hd hn,GammaProg.Principal.large_prog hg hc hd hn]

def power (q : ℝ) (r : ℕ) :=
  q ^ ((r:ℝ) * (1 - ((1:ℝ) / 2 - Real.logb q (352 * Real.exp 1))))

lemma compare_power {q : ℝ} (hq : 1 < q) (r : ℕ) :
    (913:ℝ)^r * Real.sqrt (q^r) ≤ (99/100:ℝ)^r * power q r := by
  have hq0 : 0 < q := by linarith
  have h : (913:ℝ) ≤ (99/100)*(352 * Real.exp 1) := by linarith [Real.exp_one_gt_d9]
  unfold power
  rw [show 1 - ((1:ℝ) / 2 - Real.logb q (352 * Real.exp 1)) =
      Real.logb q (352 * Real.exp 1) + 1/2 by ring,
    mul_add,Real.rpow_add hq0, Real.rpow_natCast_mul hq0.le r (1/2),
    mul_comm (r:ℝ), Real.rpow_mul_natCast hq0.le,
    Real.rpow_logb hq0 hq.ne' (by positivity), ← Real.sqrt_eq_rpow, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h r) (by positivity)

lemma saw_bound {q : ℝ} (hq : 1 < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ n j : ℕ, 6*j ≤ 5*n →
      ((n:ℝ)+1)*n*loss q n j + j ≤ B * power q (n-j) := by
  obtain ⟨A,hA,ha⟩ := absorb_poly
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨(20*(1+Real.sqrt q)+1)*36*A,by positivity,fun n j hs => ?_⟩
  let r := n-j
  let D := 20*(1+Real.sqrt q)
  let U := (913:ℝ)^r * Real.sqrt (q^r)
  have hn : (n:ℝ)+1 ≤ 6*((r:ℝ)+1) := by
    exact_mod_cast (show n+1 ≤ 6*(r+1) by dsimp [r]; omega)
  have hj : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_sqrt.mpr (one_le_pow₀ hq.le))
  have hu' : 0 < U := by linarith
  have hv : ((n:ℝ)+1)^2 ≤ 36*((r:ℝ)+1)^4 := by
    calc
      _ ≤ (6*((r:ℝ)+1))^2 := by gcongr
      _ = 36*((r:ℝ)+1)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (by decide)) (by norm_num)
  have hp : 0 ≤ power q r := by unfold power; positivity
  have hD : 0 < D := by unfold D; positivity
  have hj' : (j:ℝ) ≤ ((n:ℝ)+1)^2 * U :=
    le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n] : (j:ℝ) ≤ ((n:ℝ)+1)^2)
      (le_mul_of_one_le_right (by positivity) hu)
  calc
    _ = D * (((n:ℝ)+1)*n) * U + j := by unfold loss D U r; ring
    _ ≤ D * ((n:ℝ)+1)^2 * U + ((n:ℝ)+1)^2 * U := by
      apply add_le_add _ hj'
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by rw [sq]; gcongr; linarith) hD.le) hu'.le
    _ = (D+1)*((n:ℝ)+1)^2 * U := by ring
    _ ≤ (D+1)*(36*((r:ℝ)+1)^4) * ((99/100:ℝ)^r * power q r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) (compare_power hq r)
        hu'.le (by positivity)
    _ = (D+1)*36*(((r:ℝ)+1)^4*(99/100:ℝ)^r) * power q r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha r) (by positivity)) hp

lemma low_phi (hg : g.Monic) :
    ((low g.natDegree).filter (fun b => IsCoprime b g)).card = φ g := by
  unfold φ
  refine card_bij (fun b _ => b+g) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hl,x,y,h⟩ := mem_filter.mp hb
    have ht := mem_low_iff_degree_lt.mp hl
    rw [← degree_eq_natDegree hg.ne_zero] at ht
    refine mem_filter.mpr ⟨mem_mon_iff.mpr ⟨hg.add_of_right ht,?_⟩, x,y-x,
      by linear_combination h⟩
    rw [natDegree,degree_add_eq_right_of_degree_lt ht]
    rfl
  · intro a _ b _ hh
    exact add_right_cancel hh
  · intro b hb
    obtain ⟨hb,x,y,h⟩ := mem_filter.mp hb
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hb
    have hd : b.degree = g.degree := by
      rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree hg.ne_zero,he]
    refine ⟨b-g,mem_filter.mpr ⟨mem_low_iff_degree_lt.mpr ?_,x,y+x,
      by linear_combination h⟩,sub_add_cancel b g⟩
    have hh := degree_sub_lt_left hd hm.ne_zero (hm.trans hg.symm)
    rwa [hd,degree_eq_natDegree hg.ne_zero] at hh

def vector (n : ℕ) (c : Fin n → K) := ∑ i : Fin n, monomial i.val (c i)
def headMon (n : ℕ) (c : Fin n → K) := (X:K[X])^n + vector n c

omit [Fintype K] [DecidableEq K] in
lemma vector_inj (n : ℕ) : Function.Injective (vector (K:=K) n) :=
  Subtype.val_injective.comp (degreeLTEquiv K n).symm.injective

lemma vector_phi (hg : g.Monic) (hj : g.natDegree = j) :
    ((univ : Finset (Fin j → K)).filter (fun c => IsCoprime (vector j c) g)).card = φ g := by
  rw [← low_phi hg, hj]
  have h : (low j : Finset K[X]) = univ.image (vector j) := by
    unfold low vector
    simp only [C_mul_X_pow_eq_monomial]
  rw [h,filter_image,card_image_of_injective _ (vector_inj j)]

lemma vector_sum (n : ℕ) (g a : K[X]) :
    (∑ c : Fin n → K, if g ∣ headMon n c - a then weight (headMon n c) else 0) =
      count n g a := by
  have hm : (mon n : Finset K[X]) = univ.image (headMon n) := by
    rw [GammaProg.mon_eq K]
    simp only [C_mul_X_pow_eq_monomial]
    rfl
  have hi : Function.Injective (headMon (K:=K) n) :=
    fun _ _ h => vector_inj n (add_left_cancel h)
  unfold count
  rw [sum_filter, hm, sum_image hi.injOn]
  simp_rw [weight_eq]

lemma ap_bound (hq : 1 < (Fintype.card K:ℝ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n j : ℕ) (g a : K[X]), 2 ≤ j → j ≤ 5*n/6 →
      g.Monic → g.natDegree = j → Squarefree g → IsCoprime a g →
      |count n g a - (Fintype.card K:ℝ)^n / φ g| ≤ B * power (Fintype.card K) (n-j) := by
  obtain ⟨B,hB,h⟩ := saw_bound hq
  refine ⟨B,hB,fun n j g a hj hs hg hd hsq ha => ?_⟩
  have hr : |totalL n g / (φ g:ℝ) - (Fintype.card K:ℝ)^n / φ g| ≤ g.natDegree := by
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (φ g) : (0:ℝ) ≤ (φ g:ℝ))]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast progression.phi g hg :
      (1:ℝ) ≤ φ g)).trans (coprime_cost (by omega : 1 ≤ n) hg)
  have ht := AP_centered mobius progression hg hsq ha (n:=n) (by omega)
  refine (abs_sub_le _ _ _).trans ((add_le_add ht hr).trans ?_)
  rw [hd]
  exact h n j (by omega)

end Sesame7.Gou

open Sesame7.Gou

theorem Conjectures.Goldbach.GouFunctionFieldSawinVonMangoldtFiveSixths : (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F],
      let q : ℝ := Fintype.card F
      Odd (Fintype.card F) → 10 ^ 200 < Fintype.card F →
      let low := fun (k : ℕ) (c : Fin k → F) =>
        ∑ i : Fin k, Polynomial.monomial i.val (c i)
      let mon := fun (k : ℕ) (c : Fin k → F) =>
        (Polynomial.X : Polynomial F) ^ k + low k c
      let lam := fun f : Polynomial F =>
        if h : ∃ (p : Polynomial F) (e : ℕ),
            p.Monic ∧ Irreducible p ∧ 0 < e ∧ f = p ^ e
        then ((Classical.choose h).natDegree : ℝ) else 0
      let δ := (1 : ℝ) / 2 - Real.logb q (352 * Real.exp 1)
      ∃ B : ℝ, 0 < B ∧
        ∀ (n j : ℕ) (g a : Polynomial F), 2 ≤ j → j ≤ 5 * n / 6 →
          g.Monic → g.natDegree = j → Squarefree g → IsCoprime a g →
          let φ : ℝ := ((Finset.univ : Finset (Fin j → F)).filter
            (fun c => IsCoprime (low j c) g)).card
          |(∑ c : Fin n → F, if g ∣ mon n c - a then lam (mon n c) else 0) -
            q ^ n / φ| ≤ B * q ^ (((n - j : ℕ) : ℝ) * (1 - δ))) := by
  classical
  intro F _ _ q _ho hq low₀ mon₀ lam δ
  have hq1 : 1 < (Fintype.card F:ℝ) := by
    exact_mod_cast (lt_trans (by decide : (1:ℕ) < 10^200) hq)
  obtain ⟨B,hB,h⟩ := ap_bound hq1
  refine ⟨B,hB,fun n j g a hj hs hg hd hsq ha => ?_⟩
  intro φ₀
  change |(∑ c : Fin n → F, if g ∣ headMon n c - a then weight (headMon n c) else 0) -
    q^n / ((((Finset.univ : Finset (Fin j → F)).filter
      (fun c => IsCoprime (vector j c) g)).card : ℝ))| ≤ _
  rw [vector_sum,vector_phi hg hd]
  exact h n j g a hj hs hg hd hsq ha

end
end
