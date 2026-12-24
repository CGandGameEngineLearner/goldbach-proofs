import Conjectures.Goldbach.DswStepGammaProgression.Boost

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

