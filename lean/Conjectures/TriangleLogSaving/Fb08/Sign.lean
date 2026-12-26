import Conjectures.TriangleLogSaving.Fb08.Foundation

noncomputable section
open Filter Finset
open scoped Classical
namespace FB08.Signing

def valS (S : Finset ℕ) (x : ℕ) : ℝ := if x ∈ S then 1 else -1

def errS (b : ℕ → ℝ) (Y S T : Finset ℕ) : ℝ :=
  ∑ x ∈ Y, if x ∈ T then valS S x - b x else 0

def potS (b : ℕ → ℝ) (Y S : Finset ℕ) (F : Finset (Finset ℕ)) : ℝ :=
  ∑ T ∈ F, (errS b Y S T)^2

lemma err_id {Y S T : Finset ℕ} (b : ℕ → ℝ) (hT : T ⊆ Y) :
    errS b Y S T = (∑ x ∈ T, valS S x) - ∑ x ∈ T, b x := by
  have h : (Y.filter (· ∈ T)) = T := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hT hx))
  unfold errS
  rw [← sum_filter, h, sum_sub_distrib]

lemma sign_sum (S T : Finset ℕ) :
    (∑ x ∈ T, valS S x) = 2 * ((S ∩ T).card : ℝ) - T.card := by
  have h : T.filter (· ∈ S) = S ∩ T := by ext; simp [and_comm]
  calc
    _ = ∑ x ∈ T, ((if x ∈ S then (2:ℝ) else 0) - 1) := by
      exact sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> norm_num [valS,hx]
    _ = _ := by rw [sum_sub_distrib, ← sum_filter, h]; simp [mul_comm]

lemma dist_val (S T : Finset ℕ) :
    (Nat.dist (2 * (S ∩ T).card) T.card : ℝ) = |∑ x ∈ T, valS S x| := by
  rw [sign_sum]
  rcases le_total (2 * (S ∩ T).card) T.card with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat,
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma step_err {Y S : Finset ℕ} {x : ℕ} (b : ℕ → ℝ) (T : Finset ℕ)
    (hx : x ∉ Y) (hS : S ⊆ Y) :
    errS b (insert x Y) (insert x S) T =
        (if x ∈ T then 1 - b x else 0) + errS b Y S T ∧
    errS b (insert x Y) S T =
        (if x ∈ T then -1 - b x else 0) + errS b Y S T := by
  have hxS : x ∉ S := fun h => hx (hS h)
  have he : errS b Y (insert x S) T = errS b Y S T := by
    refine sum_congr rfl fun y hy => ?_
    have hn : y ≠ x := fun h => hx (h ▸ hy)
    simp [valS, hn]
  unfold errS at *
  rw [sum_insert hx, sum_insert hx, he]
  simp [valS,hxS]

lemma row_cost (a c : ℝ) (p : Prop) [Decidable p] :
    (1+c)*((if p then 1-c else 0)+a)^2 +
    (1-c)*((if p then -1-c else 0)+a)^2 ≤
    2 * a^2 + (if p then 2 else 0) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]
    nlinarith only [sq_nonneg c]
  · simp only [h, ↓reduceIte]
    exact le_of_eq (by ring)

lemma step_cost {Y S : Finset ℕ} {x : ℕ} (b : ℕ → ℝ) (F : Finset (Finset ℕ))
    (hx : x ∉ Y) (hS : S ⊆ Y) :
    (1+b x)*potS b (insert x Y) (insert x S) F +
    (1-b x)*potS b (insert x Y) S F ≤
    2 * potS b Y S F + 2 * (F.filter (x ∈ ·)).card := by
  have hh : 2 * ((F.filter (x ∈ ·)).card:ℝ) = ∑ T ∈ F, if x ∈ T then (2:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  unfold potS
  rw [hh, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  rw [(step_err b T hx hS).1, (step_err b T hx hS).2]
  exact row_cost _ _ _

lemma make_signs (Y : Finset ℕ) (b : ℕ → ℝ) (F : Finset (Finset ℕ))
    (g : ℕ) (hb : ∀ x ∈ Y, |b x| ≤ 1)
    (hg : ∀ x ∈ Y, (F.filter (x ∈ ·)).card ≤ g) :
    ∃ S ⊆ Y, potS b Y S F ≤ (Y.card:ℝ) * g := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp [potS, errS]⟩
  | @insert x Y hx ih =>
    have sub : Y ⊆ insert x Y := subset_insert _ _
    obtain ⟨S,hS,hv⟩ := ih (fun y hy => hb y (sub hy)) (fun y hy => hg y (sub hy))
    have h := step_cost b F hx hS
    have hfg : ((F.filter (x ∈ ·)).card:ℝ) ≤ g := by exact_mod_cast hg x (mem_insert_self _ _)
    have hx' := abs_le.mp (hb x (mem_insert_self _ _))
    have hx₁ : 0 ≤ 1+b x := by linarith only [hx'.1]
    have hx₂ : 0 ≤ 1-b x := by linarith only [hx'.2]
    rcases le_total (potS b (insert x Y) (insert x S) F) (potS b (insert x Y) S F) with l | l
    · refine ⟨_, insert_subset_insert x hS, ?_⟩
      rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
      linarith only [h,hfg,hv,mul_le_mul_of_nonneg_left l hx₂]
    · refine ⟨S,hS.trans sub,?_⟩
      rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
      linarith only [h,hfg,hv,mul_le_mul_of_nonneg_left l hx₁]


lemma sign_of_subset {S S' T : Finset ℕ} (hsub : S ⊆ S')
    (heq : ∀ x, x ∉ T → (x ∈ S' ↔ x ∈ S)) (V : Finset ℕ) :
    |(∑ x ∈ V, valS S' x) - ∑ x ∈ V, valS S x| ≤
    |(∑ x ∈ T, valS S' x) - ∑ x ∈ T, valS S x| := by
  let f (x : ℕ) := valS S' x - valS S x
  have hf : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ S
    · simp [f,valS,hx,hsub hx]
    · by_cases hx' : x ∈ S' <;> norm_num [f,valS,hx,hx']
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  change |∑ x ∈ V, f x| ≤ |∑ x ∈ T, f x|
  rw [abs_of_nonneg (sum_nonneg fun x _ => hf x)]
  refine le_trans ?_ (le_abs_self _)
  have h : ∑ x ∈ V ∩ T, f x = ∑ x ∈ V, f x := by
    refine sum_subset inter_subset_left fun x hx hn => ?_
    have hnt : x ∉ T := fun hxt => hn (mem_inter.mpr ⟨hx,hxt⟩)
    simp [f,valS,heq x hnt]
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => hf x

lemma adjust_signs {S T Y : Finset ℕ} (hS : S ⊆ Y) (hT : T ⊆ Y)
    (k : ℕ) (hk : k ≤ T.card) :
    ∃ S' ⊆ Y, (S' ∩ T).card = k ∧ (∀ x, x ∉ T → (x ∈ S' ↔ x ∈ S)) ∧
      ∀ V : Finset ℕ,
      |(∑ x ∈ V, valS S' x) - ∑ x ∈ V, valS S x| ≤
      |(∑ x ∈ T, valS S' x) - ∑ x ∈ T, valS S x| := by
  obtain ⟨P,hP,he,hc⟩ : ∃ P ⊆ T, P.card = k ∧ (P ⊆ S ∩ T ∨ S ∩ T ⊆ P) := by
    rcases le_total k (S ∩ T).card with h | h
    · obtain ⟨P,hp,he⟩ := exists_subset_card_eq h
      exact ⟨P,hp.trans inter_subset_right,he,Or.inl hp⟩
    · obtain ⟨P,hp,hp',he⟩ := exists_subsuperset_card_eq inter_subset_right h hk
      exact ⟨P,hp',he,Or.inr hp⟩
  let S' := (S \ T) ∪ P
  have hin : S' ∩ T = P := by
    ext x
    simp only [S', mem_inter,mem_union]
    exact ⟨fun ⟨h,hx⟩ => h.elim (fun hy => False.elim ((Finset.mem_sdiff.mp hy).2 hx)) id,
      fun h => ⟨Or.inr h,hP h⟩⟩
  have heq : ∀ x, x ∉ T → (x ∈ S' ↔ x ∈ S) := by
    intro x hx
    have hn : x ∉ P := fun h => hx (hP h)
    simp [S', hx, hn]
  refine ⟨S',union_subset (sdiff_subset.trans hS) (hP.trans hT),by rw [hin,he],heq,?_⟩
  intro V
  rcases hc with hp|hp
  · have hsub : S' ⊆ S := union_subset sdiff_subset (hp.trans inter_subset_left)
    rw [abs_sub_comm, abs_sub_comm (∑ x ∈ T, valS S' x)]
    exact sign_of_subset hsub (fun x hx => (heq x hx).symm) V
  · have hsub : S ⊆ S' := by
      intro x hx
      by_cases h : x ∈ T
      · exact mem_union_right _ (hp (mem_inter.mpr ⟨hx,h⟩))
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    exact sign_of_subset hsub heq V

def piece (n d a : ℕ) := (Q n).filter (fun q => q % d = a)
def strata (n : ℕ) := R n \ A n
def family (n : ℕ) : Finset (Finset ℕ) :=
  ((J n).biUnion fun d => (range d).image (piece n d)) ∪ {A n, strata n, G n}

lemma family_degree (n x : ℕ) :
    ((family n).filter (x ∈ ·)).card ≤ (J n).card + 3 := by
  have sub : (family n).filter (x ∈ ·) ⊆
      (J n).image (fun d => piece n d (x % d)) ∪ {A n, strata n, G n} := by
    intro T h
    obtain ⟨ht,hx⟩ := mem_filter.mp h
    rcases mem_union.mp ht with hy | hy
    · obtain ⟨d,hd,h⟩ := mem_biUnion.mp hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      have he : x % d = a := (mem_filter.mp hx).2
      exact mem_union_left _ (mem_image.mpr ⟨d,hd,by rw [he]⟩)
    · exact mem_union_right _ hy
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_le_three))

lemma sub_Q {n : ℕ} : R n ⊆ Q n := by
  intro q h
  obtain ⟨hq,hp,-⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hq,hp⟩

lemma family_sub {n : ℕ} {T : Finset ℕ} (h : T ∈ family n) : T ⊆ Q n := by
  rcases mem_union.mp h with hy|hy
  · obtain ⟨d,_,h⟩ := mem_biUnion.mp hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact filter_subset _ _
  · simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (filter_subset _ _).trans sub_Q
    · exact sdiff_subset.trans sub_Q
    · exact (filter_subset _ _).trans sub_Q

def margin (n : ℕ) := Real.sqrt ((Q n).card * ((J n).card + (3:ℝ)))

lemma round_once {n : ℕ} {b : ℕ → ℝ} (hb : ∀ x ∈ Q n, |b x| ≤ 1) :
    ∃ S ⊆ Q n, ∀ T ∈ family n,
      |(∑ x ∈ T, valS S x) - ∑ x ∈ T, b x| ≤ margin n := by
  obtain ⟨S,hS,he⟩ := make_signs (Q n) b (family n) ((J n).card + 3) hb
    (fun x _ => family_degree n x)
  refine ⟨S,hS,?_⟩
  intro T ht
  have e := single_le_sum (f := fun V => (errS b (Q n) S V)^2)
    (fun _ _ => sq_nonneg _) ht
  have h : (errS b (Q n) S T)^2 ≤ (Q n).card * ((J n).card + (3:ℝ)) := by
    push_cast at he
    exact e.trans he
  rw [← err_id b (family_sub ht)]
  exact (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rwa [sq_abs])


lemma hA (n : ℕ) : A n ∈ family n := by
  exact mem_union_right _ (by simp)

lemma hB (n : ℕ) : strata n ∈ family n := by
  exact mem_union_right _ (by simp)

lemma hG (n : ℕ) : G n ∈ family n := by
  exact mem_union_right _ (by simp)

lemma hC {n d a : ℕ} (hd : d ∈ J n) (ha : a < d) :
    piece n d a ∈ family n := by
  exact mem_union_left _ (mem_biUnion.mpr ⟨d,hd,mem_image_of_mem _ (mem_range.mpr ha)⟩)

lemma lower_half (k : ℕ) : -1 ≤ 2 * ((k/2:ℕ):ℝ) - k ∧ 2 * ((k/2:ℕ):ℝ) - k ≤ 0 := by
  have h : (k:ℝ) ≤ 2 * ((k/2:ℕ):ℝ) + 1 := by exact_mod_cast (show k ≤ 2*(k/2)+1 by omega)
  have g : 2 * ((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show 2*(k/2) ≤ k by omega)
  constructor <;> linarith only [h,g]

lemma upper_half (k : ℕ) : 0 ≤ 2 * (((k+1)/2:ℕ):ℝ) - k ∧
    2 * (((k+1)/2:ℕ):ℝ) - k ≤ 1 := by
  have h : (k:ℝ) ≤ 2 * (((k+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show k ≤ 2*((k+1)/2) by omega)
  have g : 2 * (((k+1)/2:ℕ):ℝ) ≤ k+1 := by
    exact_mod_cast (show 2*((k+1)/2) ≤ k+1 by omega)
  constructor <;> linarith only [h,g]

lemma preserve {S S' T V : Finset ℕ} (he : ∀ x, x ∉ T → (x ∈ S' ↔ x ∈ S))
    (hv : Disjoint V T) : ∑ x ∈ V, valS S' x = ∑ x ∈ V, valS S x := by
  exact sum_congr rfl fun x hx => by simp [valS, he x (disjoint_left.mp hv hx)]

lemma bound_move {x y z w U : ℝ}
    (hx : |x-y| ≤ 1 + U) (hy : |y-z| ≤ 1 + U) (hz : |z-w| ≤ U) :
    |x - w| ≤ 3 * U + 2 := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hz' := abs_le.mp hz
  rw [abs_le]
  constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2,hz'.1,hz'.2]

lemma balance {n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ x ∈ Q n, |b x| ≤ 1) (ha : ∑ x ∈ A n, b x = 0)
    (ht : ∑ x ∈ strata n, b x = 0) :
    ∃ S ⊆ Q n, |∑ x ∈ R n, valS S x| ≤ 1 ∧
      |∑ x ∈ A n, valS S x| ≤ 1 ∧
      ∀ T ∈ family n, |(∑ x ∈ T, valS S x) - ∑ x ∈ T, b x| ≤ 3 * margin n + 2 := by
  obtain ⟨S,hS,he⟩ := round_once hb
  have a0 : |∑ x ∈ A n, valS S x| ≤ margin n := by simpa [ha] using he _ (hA n)
  have b0 : |∑ x ∈ strata n, valS S x| ≤ margin n := by simpa [ht] using he _ (hB n)
  have dis : Disjoint (A n) (strata n) := Finset.disjoint_sdiff
  obtain ⟨Y,hY,cY,eY,hy⟩ := adjust_signs hS (family_sub (hA n))
    ((A n).card / 2) (by omega)
  obtain ⟨Z,hZ,cZ,eZ,hz⟩ := adjust_signs hY (family_sub (hB n))
    (((strata n).card + 1) / 2) (by omega)
  have a1 : -1 ≤ ∑ x ∈ A n, valS Y x ∧ ∑ x ∈ A n, valS Y x ≤ 0 := by
    rw [sign_sum, cY]
    exact lower_half _
  have b1 : 0 ≤ ∑ x ∈ strata n, valS Z x ∧ ∑ x ∈ strata n, valS Z x ≤ 1 := by
    rw [sign_sum,cZ]
    exact upper_half _
  have a2 : |∑ x ∈ A n, valS Y x| ≤ 1 := abs_le.mpr ⟨a1.1,a1.2.trans zero_le_one⟩
  have b2 : |∑ x ∈ strata n, valS Z x| ≤ 1 :=
    abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans b1.1,b1.2⟩
  have ar : ∑ x ∈ A n, valS Z x = ∑ x ∈ A n, valS Y x := preserve eZ dis
  have bys : ∑ x ∈ strata n, valS Y x = ∑ x ∈ strata n, valS S x := preserve eY dis.symm
  refine ⟨Z,hZ,?_,by rw [ar]; exact a2,?_⟩
  · have h : A n ⊆ R n := filter_subset _ _
    have hsum : (∑ x ∈ strata n, valS Z x) + (∑ x ∈ A n, valS Z x) =
        ∑ x ∈ R n, valS Z x := sum_sdiff h
    rw [← hsum, ar, abs_le]
    constructor <;> linarith only [a1.1,a1.2,b1.1,b1.2]
  · intro T hT
    refine bound_move ((hz T).trans ?_) ((hy T).trans ?_) (he T hT)
    · rw [bys]
      exact (abs_sub _ _).trans (add_le_add b2 b0)
    · exact (abs_sub _ _).trans (add_le_add a2 a0)


lemma J_d {n d : ℕ} (hd : d ∈ J n) : 1 ≤ d ∧ d ≤ n :=
  mem_Icc.mp (mem_filter.mp hd).1

lemma oneJ {n : ℕ} (hn : 1 ≤ n) : 1 ∈ J n :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,by simpa⟩

lemma Q_small {n x : ℕ} (hx : x ∈ Q n) : x < n :=
  mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1

lemma ap_total {n : ℕ} {b : ℕ → ℝ} {H : ℝ} (hn : 1 ≤ n) (h : APBound n b H) :
    |∑ x ∈ Q n, b x| ≤ H := by
  obtain ⟨M,hM,hC'⟩ := h
  have hM0 : ∀ d ∈ J n, 0 ≤ M d := fun d hd =>
    (abs_nonneg _).trans (hC' d hd 0 (J_d hd).1)
  have h1 := hC' 1 (oneJ hn) 0 (by decide)
  have hm := single_le_sum hM0 (oneJ hn)
  rw [filter_true_of_mem (fun q _ => Nat.mod_one q)] at h1
  exact h1.trans (hm.trans hM)

lemma piece_card {n d : ℕ} (hd : d ∈ J n) (a : ℕ) :
    ((piece n d a).card:ℝ) ≤ 2*(n:ℝ)*(d:ℝ)⁻¹ := by
  obtain ⟨h₁,h₂⟩ := J_d hd
  have h : (piece n d a).card ≤ (range (n / d + 1)).card := by
    refine card_le_card_of_injOn (fun x => x/d) ?_ ?_
    · intro x hx
      have hx' : x < n := Q_small (mem_filter.mp hx).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx'.le))
    · intro x hx y hy hxy
      have hx' : x % d = a := (mem_filter.mp hx).2
      have hy' : y % d = a := (mem_filter.mp hy).2
      change x/d = y/d at hxy
      exact (Nat.mod_add_div x d).symm.trans
        ((by rw [hx',hy',hxy] : x % d + d*(x/d) = y % d + d*(y/d)).trans (Nat.mod_add_div y d))
  rw [card_range] at h
  have hcard : (piece n d a).card * d ≤ 2*n := by
    have hv := Nat.mul_le_mul_right d h
    rw [Nat.add_mul,one_mul] at hv
    have hdv := Nat.div_mul_le_self n d
    omega
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (by exact_mod_cast (show 0 < d from h₁) : (0:ℝ)<d)).mpr
    (by exact_mod_cast hcard)

lemma harm_J (n : ℕ) :
    ∑ d ∈ J n, (d:ℝ)⁻¹ ≤ 1 + Real.log n := by
  calc
    _ ≤ ∑ d ∈ Icc 1 n, (d:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)
    _ ≤ _ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log n

def shiftB (n : ℕ) (b : ℕ → ℝ) (t : ℝ) (x : ℕ) :=
  b x - if x ∈ strata n then t else 0

lemma shift_sum (n : ℕ) (b : ℕ → ℝ) (t : ℝ) (V : Finset ℕ) :
    (∑ x ∈ V, shiftB n b t x) =
      (∑ x ∈ V, b x) - ((V ∩ strata n).card:ℝ)*t := by
  have hv : V.filter (· ∈ strata n) = V ∩ strata n := by ext; simp
  unfold shiftB
  rw [sum_sub_distrib, ← sum_filter, hv, sum_const, nsmul_eq_mul]

lemma ap_shift {n : ℕ} {b : ℕ → ℝ} {H t r : ℝ}
    (h : APBound n b H) (hr : |t| ≤ r) :
    APBound n (shiftB n b t) (H + (2*n*r)*(1+Real.log n)) := by
  obtain ⟨M,hM,hV⟩ := h
  have r0 := (abs_nonneg t).trans hr
  refine ⟨fun d => M d + (2*n*r)*(d:ℝ)⁻¹,?_,?_⟩
  · rw [sum_add_distrib, ← mul_sum]
    exact add_le_add hM (mul_le_mul_of_nonneg_left (harm_J _) (by positivity))
  · intro d hd a ha
    change |∑ x ∈ piece n d a, shiftB n b t x| ≤ _
    rw [shift_sum]
    refine (abs_sub _ _).trans (add_le_add (hV d hd a ha) ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hv : ((piece n d a ∩ strata n).card:ℝ) ≤ (piece n d a).card := by
      exact_mod_cast (card_le_card (inter_subset_left (s₁ := piece n d a) (s₂ := strata n)))
    exact (mul_le_mul (hv.trans (piece_card hd a)) hr (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by ring))

lemma support_bound {n : ℕ} {b : ℕ → ℝ}
    (hb : ∀ x ∈ Q n, |b x| ≤ 1/2) (hs : ∀ x ∈ Q n, x ∉ strata n → b x = 0) :
    (∑ x ∈ G n, b x) ≤ (strata n).card := by
  have ht : G n ⊆ Q n := family_sub (hG n)
  have h' : ∑ x ∈ strata n, |b x| = ∑ x ∈ Q n, |b x| := by
    exact sum_subset (family_sub (hB n)) fun x hx hn => by rw [hs x hx hn, abs_zero]
  calc
    _ ≤ ∑ x ∈ G n, |b x| := sum_le_sum fun x _ => le_abs_self (b x)
    _ ≤ ∑ x ∈ Q n, |b x| := sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => abs_nonneg _
    _ = ∑ x ∈ strata n, |b x| := h'.symm
    _ ≤ ∑ _x ∈ strata n, (1:ℝ) := sum_le_sum fun x hx =>
      (hb x (family_sub (hB n) hx)).trans (by norm_num)
    _ = _ := by simp

lemma correct {n : ℕ} {b : ℕ → ℝ} {K H r : ℝ}
    (hn : 1 ≤ n) (hb : ∀ x ∈ Q n, |b x| ≤ 1/2)
    (hs : ∀ x ∈ Q n, x ∉ strata n → b x = 0)
    (hK : 0 < K) (hm : K ≤ ∑ x ∈ G n, b x)
    (h : APBound n b H) (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hc : H ≤ K*r) :
    ∃ u : ℕ → ℝ, (∀ x ∈ Q n, |u x| ≤ 1) ∧
      (∑ x ∈ A n, u x) = 0 ∧ (∑ x ∈ strata n, u x) = 0 ∧
      K - H ≤ (∑ x ∈ G n, u x) ∧ APBound n u (H + (2*n*r)*(1+Real.log n)) := by
  let t : ℝ := (∑ x ∈ Q n, b x) / (strata n).card
  have hB' := hm.trans (support_bound hb hs)
  have hpos := hK.trans_le hB'
  have he : ((strata n).card:ℝ) * t = ∑ x ∈ Q n, b x := by
    unfold t
    exact mul_div_cancel₀ _ hpos.ne'
  have hd : ((strata n).card:ℝ)*|t| ≤ H := by
    have ha := ap_total hn h
    rwa [← he, abs_mul, abs_of_nonneg hpos.le] at ha
  have ht : |t| ≤ r := by
    exact (mul_le_mul_iff_right₀ hpos).mp
      (hd.trans (hc.trans (mul_le_mul_of_nonneg_right hB' hr)))
  refine ⟨shiftB n b t,?_,?_,?_,?_,ap_shift h ht⟩
  · intro x hx
    unfold shiftB
    by_cases hin : x ∈ strata n
    · rw [ite_eq_left hin]
      exact (abs_sub _ _).trans ((add_le_add (hb x hx) (ht.trans hr')).trans (by norm_num))
    · rw [ite_eq_right hin, sub_zero]
      exact (hb x hx).trans (by norm_num)
  · refine sum_eq_zero fun x hx => ?_
    have hn' : x ∉ strata n := fun h' => (Finset.mem_sdiff.mp h').2 hx
    simp [shiftB,hs x (family_sub (hA n) hx) hn', hn']
  · rw [shift_sum,inter_self,he]
    exact sub_eq_zero.mpr (sum_subset (family_sub (hB n)) hs)
  · rw [shift_sum]
    apply sub_le_sub hm
    have hv : ((G n ∩ strata n).card:ℝ) ≤ (strata n).card := by
      exact_mod_cast (card_le_card (inter_subset_right (s₁ := G n) (s₂ := strata n)))
    exact (mul_le_mul_of_nonneg_left (le_abs_self t) (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans hd)


def totErr (n : ℕ) := 3 * margin n + 2

lemma rounded_ap {n : ℕ} {S : Finset ℕ} {u : ℕ → ℝ} {H : ℝ}
    (h : APBound n u H)
    (hf : ∀ T ∈ family n,
     |(∑ x ∈ T, valS S x) - ∑ x ∈ T, u x| ≤ totErr n) :
    (∑ d ∈ J n, ((((range d).sup fun a =>
      Nat.dist (2*(S ∩ piece n d a).card) (piece n d a).card):ℕ):ℝ)) ≤
      H + (J n).card*totErr n := by
  obtain ⟨M,hM,hV⟩ := h
  have hu : ∑ d ∈ J n, (M d + totErr n) ≤ H + (J n).card*totErr n := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add_left hM _
  refine le_trans (sum_le_sum ?_) hu
  intro d hd
  have hn : (range d).Nonempty := ⟨0,mem_range.mpr (J_d hd).1⟩
  obtain ⟨a,ha,hmax⟩ := exists_mem_eq_sup (range d) hn
    (fun a => Nat.dist (2*(S ∩ piece n d a).card) (piece n d a).card)
  have hm := mem_range.mp ha
  rw [hmax, dist_val]
  have hc := hf _ (hC hd hm)
  have hv : |∑ x ∈ piece n d a, u x| ≤ M d := hV d hd a hm
  rw [abs_le] at hv hc ⊢
  constructor <;> linarith only [hv.1,hv.2,hc.1,hc.2]

lemma finish_finite {n : ℕ} {b : ℕ → ℝ} {K H r c : ℝ}
    (hn : 1 ≤ n) (hb : ∀ x ∈ Q n, |b x| ≤ 1/2)
    (hs : ∀ x ∈ Q n, x ∉ strata n → b x = 0)
    (hK : 0 < K) (hm : K ≤ ∑ x ∈ G n, b x)
    (h : APBound n b H) (hr : 0 ≤ r) (hr' : r ≤ 1/2) (hc : H ≤ K*r)
    (hg : c * scale n ≤ K - H - totErr n)
    (hme : H + (2*n*r)*(1+Real.log n) + (J n).card*totErr n ≤
      (n:ℝ)/(Real.log n)^5) : ok c n := by
  obtain ⟨u,hu,ha,ht,huG,hap⟩ := correct hn hb hs hK hm h hr hr' hc
  obtain ⟨S,hS,hR,haS,hf⟩ := balance hu ha ht
  refine ⟨S,mem_powerset.mpr hS,?_,?_,?_,(rounded_ap hap hf).trans hme⟩
  · have hrn := (dist_val S (R n)).le.trans hR
    exact_mod_cast hrn
  · have han := (dist_val S (A n)).le.trans haS
    exact_mod_cast han
  · have hi : -(totErr n) ≤ (∑ x ∈ G n, valS S x) - (∑ x ∈ G n, u x) :=
      (abs_le.mp (hf _ (hG n))).1
    change c * scale n ≤ (Nat.dist (2*(S ∩ G n).card) (G n).card:ℝ)
    rw [dist_val]
    exact (show c * scale n ≤ ∑ x ∈ G n, valS S x by linarith only [hi,hg,huG]).trans
      (le_abs_self _)

lemma row_count {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ((J n).card:ℝ) ∧ ((J n).card:ℝ)^4 ≤ n := by
  have hp : (J n).Nonempty := ⟨1,oneJ hn⟩
  have h₁ : 1 ≤ (J n).card := card_pos.mpr hp
  have h₂ : (J n).card ≤ (J n).max' hp := by
    have hsub : J n ⊆ Icc 1 ((J n).max' hp) := by
      intro d hd
      exact mem_Icc.mpr ⟨(J_d hd).1, le_max' _ _ hd⟩
    simpa using card_le_card hsub
  have h₃ : (J n).card ^ 4 ≤ n :=
    (Nat.pow_le_pow_left h₂ 4).trans (mem_filter.mp (max'_mem (J n) hp)).2
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₃⟩

lemma margin_count {n : ℕ} (hn : 1 ≤ n) :
    (totErr n)^2 ≤ 64*(n:ℝ)*(J n).card := by
  have hq : (Q n).card ≤ n := by
    have h : Q n ⊆ range n := fun _ hx => mem_range.mpr (Q_small hx)
    exact (card_le_card h).trans (card_range n).le
  have hqr : ((Q n).card : ℝ) ≤ n := by exact_mod_cast hq
  have h₁ := (row_count hn).1
  have h₂ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : 1 ≤ (n:ℝ)*(J n).card := one_le_mul_of_one_le_of_one_le h₂ h₁
  have hs : (margin n)^2 ≤ 4*(n:ℝ)*(J n).card := by
    unfold margin
    rw [Real.sq_sqrt (by positivity)]
    have hsd : ((J n).card:ℝ)+3 ≤ 4*(J n).card := by linarith only [h₁]
    exact (mul_le_mul hqr hsd (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have h0 := sq_nonneg (margin n - 2)
  unfold totErr
  nlinarith only [hs,hi,h0]

lemma round_budget_aux {N D t u : ℝ}
    (hN : 0 < N) (hD : 1 ≤ D) (hu : 0 < u) (h4 : D^4 ≤ N)
    (ht : t^2 ≤ 64*N*D) (hwide : 64^4 * u^48 ≤ N) :
    D*t ≤ N/u^6 := by
  have hD0 := zero_le_one.trans hD
  have hcube : D^3 * (64*u^12) ≤ N := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hN.le
    calc
      _ = (D^4)^3 * (64^4*u^48) := by ring
      _ ≤ N^3*N := mul_le_mul (pow_le_pow_left₀ (by positivity) h4 3) hwide
        (by positivity) (by positivity)
      _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hN.le
  calc
    _ = t^2 * (D^2 * u^12) := by ring
    _ ≤ 64*N*D*(D^2 * u^12) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = (D^3 * (64*u^12))*N := by ring
    _ ≤ N*N := mul_le_mul_of_nonneg_right hcube hN.le
    _ = _ := by ring


lemma round_rate {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : 0 < u)
    (hw : 64^4*u^48 ≤ n) :
    (J n).card * totErr n ≤ (n:ℝ)/u^6 ∧ totErr n ≤ (n:ℝ)/u^6 := by
  obtain ⟨h₁,h₄⟩ := row_count hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have h := round_budget_aux hn' h₁ hu h₄ (margin_count hn) hw
  exact ⟨h,(le_mul_of_one_le_left (by unfold totErr margin; positivity) h₁).trans h⟩

lemma rate_ap {N l u z H : ℝ} (hN : 0 < N) (hl : 128 ≤ l)
    (hlu : l ≤ u) (hul : u ≤ 2*l) (hH : H ≤ N/l^6) (hz : z ≤ N/l^6) :
    H + (2*N*(1/(512*l^6)))*(1+u) + z ≤ N/u^5 := by
  have l0 : 0 < l := by linarith only [hl]
  have u0 : 0 < u := l0.trans_le hlu
  calc
    _ ≤ N/l^6 + (2*N*(1/(512*l^6)))*(1+2*l) + N/l^6 :=
      (add_le_add (add_le_add hH (mul_le_mul_of_nonneg_left
        (add_le_add_right hul _) (by positivity))) hz)
    _ = N/l^6 * (2 + (1+2*l)/256) := by field_simp; ring
    _ ≤ N/l^6 * (l/32) :=
      mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
    _ = N/(2*l)^5 := by field_simp; ring
    _ ≤ _ := by gcongr

lemma rate_G {c N X l u z H : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hNX : N ≤ 2*X) (hl : 128 ≤ l) (hcl : 512 ≤ c*l)
    (hlu : l ≤ u) (hH : H ≤ N/l^6) (hz : z ≤ N/l^6) :
    c/4 * (N/u^2) ≤ c * (X/l^2) - H - z := by
  have l0 : 0 < l := by linarith only [hl]
  have h₁ : 1 ≤ l := by linarith only [hl]
  have h₄ : 8 ≤ c*l^4 := by
    calc
      _ ≤ c*l := by linarith only [hcl]
      _ ≤ c*l^4 := mul_le_mul_of_nonneg_left
        (le_self_pow₀ h₁ (by decide : (4:ℕ) ≠ 0)) hc.le
  have h₂ : 2 * (N/l^6) ≤ c/4 * (N/l^2) := by
    field_simp
    nlinarith only [h₄,mul_le_mul_of_nonneg_right h₄ hN.le]
  have h₃ : c/4 * (N/u^2) ≤ c/4 * (N/l^2) := by gcongr
  have h₅ : c * (N/l^2) ≤ c * (2*X/l^2) := by gcongr
  rw [mul_div_assoc] at h₅
  linarith only [h₂,h₃,h₅,hH,hz]

lemma rate_shift {c X l : ℝ} (hX : 0 < X) (hl : 128 ≤ l) (hcl : 512 ≤ c*l) :
    1 / (512*l^6) ≤ 1/2 ∧ X/l^9 ≤ c * (X/l^2) * (1 / (512*l^6)) := by
  have l0 : 0 < l := by linarith only [hl]
  have h₁ : 1 ≤ l := by linarith only [hl]
  constructor
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [one_le_pow₀ h₁ (n:=6)])
  · field_simp
    nlinarith only [hcl,mul_le_mul_of_nonneg_right hcl hX.le]

lemma wide : ∀ᶠ X : ℕ in atTop, 64^4 * Real.log X ^ 48 ≤ (X:ℝ) := by
  have ht : Tendsto (fun X : ℕ => (Real.log X)^48 / (X:ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 48 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/64^4 by norm_num))] with X hX h
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X from hX)
  have he : Real.log X ^ 48 / (X:ℝ) ≤ 1/64^4 := h.le
  rw [div_le_div_iff₀ hx (by norm_num)] at he
  simpa only [mul_comm,one_mul,mul_one] using he

lemma eventual_signs (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ E X, Bias X n c → ok (c/4) n := by
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hl.eventually (eventually_ge_atTop 128),
    hl.eventually (eventually_ge_atTop (512/c)), wide] with X hX hlX hcX hw
  intro n hn hb
  obtain ⟨b,hb,hs,hm,hap⟩ := hb
  obtain ⟨hx,hnx⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have X0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hN : 1 ≤ n := by omega
  have hN' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hN)
  have hXn : (X:ℝ) ≤ n := by exact_mod_cast hx
  have hnX : (n:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hnx.le
  have hlog : Real.log X ≤ Real.log n := Real.log_le_log X0 hXn
  have hlog' : Real.log n ≤ 2 * Real.log X := by
    have h₁ := Real.log_le_log hN' hnX
    rw [Real.log_mul (by norm_num) X0.ne'] at h₁
    have h₂ := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ X by exact_mod_cast hX)
    linarith only [h₁,h₂]
  have hcl : 512 ≤ c * Real.log X := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hcX
  have hL : 0 < Real.log X := by linarith only [hlX]
  have hL' : 1 ≤ Real.log X := by linarith only [hlX]
  have hH : (X:ℝ)/(Real.log X)^9 ≤ (n:ℝ)/(Real.log X)^6 := by gcongr; norm_num
  obtain ⟨hr₁,hr₂⟩ := round_rate hN hL (hw.trans hXn)
  obtain ⟨hs₁,hs₂⟩ := rate_shift X0 hlX hcl
  have hK : 0 < c * scale X := by unfold scale; positivity
  exact finish_finite hN hb hs hK hm hap (by positivity) hs₁ hs₂
    (rate_G hc hN' hnX hlX hcl hlog hH hr₂)
    (rate_ap hN' hlX hlog hlog' hH hr₁)

end FB08.Signing

namespace FB08
open Filter

theorem bias_ok (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ n ∈ E X, Bias X n c → ok (c/4) n :=
  Signing.eventual_signs c hc

end FB08
end
