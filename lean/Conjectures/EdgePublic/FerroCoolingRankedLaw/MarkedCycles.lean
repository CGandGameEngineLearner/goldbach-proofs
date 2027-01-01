import Conjectures.EdgePublic.FerroCoolingRankedLaw.MultiColor

/-
To count several distinct rooted cycles, dedicate a colour to each
marked cycle and introduce one cancelling colour for each such mark.
Removing a mark preserves the other factors. The error grows polynomially
in the volume for any fixed number of marks. Ordinary colours then give
a lower bound by summing over interior weak compositions.
-/

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X C : Type} [Fintype X] [DecidableEq X] [DecidableEq C] [Fintype C]
variable (σ : Perm X) (g b r : C)

theorem sweep (φ : (X → C) → ℝ) (inv : ∀ x w, φ (flip σ g b x w) = φ w) (hgb : g ≠ b) (A : X → Prop) (P : (X → C) → Prop) [DecidablePred P]
    (hP : ∀ w, w ∘ σ = w → P w → ∀ x, A x → P (flip σ g b x w)) :
    (∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ P w), sgn σ g w * φ w) =
      ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ P w ∧ ¬ ∃ x, moving g b A w x), sgn σ g w * φ w := by
  let S := univ.filter fun w : X → C => w ∘ σ = w ∧ P w
  let B := S.filter fun w => ∃ x, moving g b A w x
  let T := S.filter fun w => ¬ ∃ x, moving g b A w x
  have hh : T = univ.filter (fun w : X → C => w ∘ σ = w ∧ P w ∧ ¬ ∃ x, moving g b A w x) := by
    ext w
    simp [S,T,and_assoc]
  rw [← hh]
  change (∑ w ∈ S, _) = _
  rw [← sum_filter_add_sum_filter_not S (fun w => ∃ x, moving g b A w x)]
  suffices (∑ w ∈ B, sgn σ g w * φ w) = 0 by rw [this,zero_add]
  have ex : ∀ w ∈ B, ∃ x, moving g b A w x := fun _ hw => (mem_filter.mp hw).2
  let pick (w : X → C) (hw : w ∈ B) := Classical.choose (ex w hw)
  let f (w : X → C) (hw : w ∈ B) := flip σ g b (pick w hw) w
  have hf : ∀ w (hw : w ∈ B), f w hw ∈ B := by
    intro w hw
    obtain ⟨hs,hex⟩ := mem_filter.mp hw
    obtain ⟨hfix,hP'⟩ := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, flip_fixed _ _ _ hfix,
      hP _ hfix hP' _ (Classical.choose_spec (ex w hw)).1⟩, by
        unfold f; simpa only [moving_stable] using hex⟩
  have hneg : ∀ w (hw : w ∈ B), sgn σ g (f w hw) = -sgn σ g w :=
    fun w hw => flip_neg _ _ _ hgb (mem_filter.mp (mem_filter.mp hw).1).2.1
      (Classical.choose_spec (ex w hw)).2
  refine sum_involution f (fun w hw => by rw [hneg w hw,show φ (f w hw) = φ w from inv _ _];ring) ?_ hf ?_
  · intro w hw hn he
    have h := hneg w hw
    rw [he] at h
    exact hn (by rw [show sgn σ g w = 0 by linarith,zero_mul])
  · intro w hw
    have he : pick (f w hw) (hf w hw) = pick w hw := by
      unfold pick
      generalize_proofs p q
      have hc : moving g b A (f w hw) = moving g b A w := moving_stable _ _ _ _ _ _
      exact (show ∀ (a b : X → Prop), a = b → ∀ (p : ∃ x, a x) (q : ∃ x, b x), Classical.choose p = Classical.choose q from by intro a b h; subst b; intros; rfl) _ _ hc _ _
    change flip σ g b (pick (f w hw) (hf w hw)) (f w hw) = _
    rw [he]; exact flip_twice _ _ _ _ _


omit [Fintype C] in
theorem merge_red (x : X) (w : X → C) :
    merge g b r (flip σ g r x w) = merge g b r w := by
  funext y
  by_cases hy : σ.SameCycle x y
  · by_cases h : w y = g
    · simp [merge,flip,hy,h]
    by_cases h' : w y = r
    · simp [merge,flip,hy,h']
    simp [merge,flip,hy,swap_apply_of_ne_of_ne h h']
  simp [merge,flip,hy]

variable (φ : (X → C) → ℝ)
def mat (n : C → ℕ) (i j : ℕ) : ℝ :=
  ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ edge g b r n i j w), sgn σ g w * φ (merge g b r w)

theorem mat_row (n : C → ℕ) (i : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (Fintype.card X + 1), f j * mat σ g b r φ n i j) =
      ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ row g b r n i w), f (cnt w b) * (sgn σ g w * φ (merge g b r w)) := by
  simp only [mat,mul_sum,sum_filter]
  simp only [edge,row]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single_of_mem (cnt w b) (mem_range.mpr (Nat.lt_succ_of_le (cnt_le w b)))]
  · simp; congr 1
  · intro j _ hj
    simp [Ne.symm hj]

theorem mat_col (n : C → ℕ) (j : ℕ) :
    (∑ i ∈ range (Fintype.card X + 1), mat σ g b r φ n i j) =
      ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ cnt (merge g b r w) = n ∧ cnt w b = j), sgn σ g w * φ (merge g b r w) := by
  simp only [mat,sum_filter]
  simp only [edge]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single_of_mem (cnt w r) (mem_range.mpr (Nat.lt_succ_of_le (cnt_le w r)))]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]

theorem mat_zero (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (n : C → ℕ)
    {i j : ℕ} (h : n r < i + j) : mat σ g b r φ n i j = 0 := by
  apply sum_eq_zero
  intro w hw
  obtain ⟨hn,hi,hj⟩ := (mem_filter.mp hw).2.2
  have := merge_sum g b r hgb hgr hbr w
  rw [hn,hi,hj] at this
  omega

def plain (n : C → ℕ) : ℝ :=
  ∑ w ∈ univ.filter (fun w : X → C => w ∘ σ = w ∧ cnt w = n), φ w

theorem row_sum (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (n : C → ℕ)
    (hg : n g = 0) (hb : n b = 0) (i : ℕ) :
    (∑ j ∈ range (Fintype.card X + 1), mat σ g b r φ n i j) =
      if n r = i then plain σ φ n else 0 := by
  have h := mat_row σ g b r φ n i (fun _ => 1)
  simp only [one_mul] at h
  rw [h,sweep σ g b (fun w => φ (merge g b r w)) (by intros; rw [merge_flip]) hgb (fun _ => True) (row g b r n i) (by
    intro w hw hp x _
    unfold row at *
    rw [merge_flip,flip_cnt _ _ _ hgr.symm hbr.symm]
    exact hp)]
  have hf : ∀ w : X → C, (row g b r n i w ∧ ¬ ∃ x, moving g b (fun _ => True) w x) ↔
      cnt w = n ∧ n r = i := by
    intro w
    constructor
    · rintro ⟨⟨hp,hi⟩,hn⟩
      have h1 := (cnt_zero w g).mpr fun x hx => hn ⟨x,trivial, Or.inl hx⟩
      have h2 := (cnt_zero w b).mpr fun x hx => hn ⟨x,trivial, Or.inr hx⟩
      rw [merge_self _ _ _ _ h1 h2] at hp
      exact ⟨hp,hp ▸ hi⟩
    · rintro ⟨hp,hi⟩
      have h1 : cnt w g = 0 := by rw [hp,hg]
      have h2 : cnt w b = 0 := by rw [hp,hb]
      exact ⟨⟨by rw [merge_self _ _ _ _ h1 h2,hp],by rw [hp,hi]⟩,
        fun ⟨x,_,hx⟩ => hx.elim ((cnt_zero w g).mp h1 x) ((cnt_zero w b).mp h2 x)⟩
  by_cases hi : n r = i
  · rw [ite_eq_left hi]
    simp only [plain,sum_filter,hf,hi,and_true]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [sgn_empty _ _ _ ((cnt_zero w g).mp (by rw [hw.2,hg])),one_mul,
        merge_self _ _ _ _ (by rw [hw.2,hg]) (by rw [hw.2,hb])]
    rfl
  · simp only [sum_filter,hf]
    simp [hi]

theorem col_sum (hgr : g ≠ r) (hbg : b ≠ g) (hbr : b ≠ r) (n : C → ℕ)
    {j : ℕ} (hj : j < n r) :
    (∑ i ∈ range (Fintype.card X + 1), mat σ g b r φ n i j) = 0 := by
  let P := fun w : X → C => cnt (merge g b r w) = n ∧ cnt w b = j
  rw [mat_col, sweep σ g r (fun w => φ (merge g b r w)) (by intros;rw [merge_red]) hgr (fun _ => True) P (by
    intro w hw hp x _
    unfold P at *
    rw [merge_red,flip_cnt _ _ _ hbg hbr]
    exact hp)]
  refine sum_eq_zero fun w hw => ?_
  obtain ⟨_,⟨hn,hj'⟩,hm⟩ := (mem_filter.mp hw).2
  have h1 := (cnt_zero w g).mpr fun x hx => hm ⟨x,trivial, Or.inl hx⟩
  have h2 := (cnt_zero w r).mpr fun x hx => hm ⟨x,trivial, Or.inr hx⟩
  have := merge_sum g b r hbg.symm hgr hbr w
  rw [hn,h1,h2,hj'] at this
  omega
end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}

def site (σ : Perm X) (w : X → Fin (K+1)) (b : Fin (K+1)) : ℝ :=
  ∑ _x ∈ univ.filter (fun x => w x = b ∧ minimalPeriod σ x = cnt w b), (1:ℝ)

def fact (σ : Perm X) (B G : Finset (Fin (K+1))) (w : X → Fin (K+1)) : ℝ :=
  (∏ b ∈ B, site σ w b) * ∏ g ∈ G, sgn σ g w

def core (τ : I → Perm X) (β : ℝ) (B G : Finset (Fin (K+1))) (n : Fin (K+1) → ℕ) : ℝ :=
  ∑ σ, wt τ β σ * plain σ (fact σ B G) n

theorem empty (τ : I → Perm X) (β : ℝ) (G : Finset (Fin (K+1))) (n : Fin (K+1) → ℕ) :
    core τ β ∅ G n = signedT G τ β n := by
  simp [core,plain,signedT,fact]

omit [DecidableEq X] in
theorem site_pos (σ : Perm X) (w : X → Fin (K+1)) (b : Fin (K+1)) : 0 ≤ site σ w b :=
  sum_nonneg (fun _ _ => zero_le_one)

variable (σ : Perm X) (g b r : Fin (K+1)) (φ : (X → Fin (K+1)) → ℝ)
variable (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r) (n : Fin (K+1) → ℕ) (hg : n g = 0) (hb : n b = 0)

include hgb hgr hbr hg hb in
theorem mark {i j : ℕ} (hm : i+j = n r) (x : X) :
    (∑ w ∈ univ.filter (fun w : X → Fin (K+1) => w ∘ σ = w ∧ row g b r n i w ∧ w x = b),
      sgn σ g w * φ (merge g b r w)) =
    ∑ w ∈ univ.filter (fun w : X → Fin (K+1) => w ∘ σ = w ∧ cnt w = splitCnt g b r n i j ∧
      w x = b ∧ minimalPeriod σ x = cnt w b), φ (merge g b r w) := by
  let P := fun w : X → Fin (K+1) => row g b r n i w ∧ w x = b
  let A := fun y => ¬ σ.SameCycle x y
  have hc : ∀ w : X → Fin (K+1), w ∘ σ = w → P w → ∀ z, A z → P (flip σ g b z w) := by
    rintro w _ ⟨⟨h1,h2⟩,hx⟩ z hz
    exact ⟨⟨by rw [merge_flip,h1], by rw [flip_cnt _ _ _ hgr.symm hbr.symm,h2]⟩,
      by rw [flip,ite_eq_right (mt SameCycle.symm hz),hx]⟩
  rw [sweep σ g b (fun w => φ (merge g b r w)) (by intros; rw [merge_flip]) hgb A P hc]
  have same {w : X → Fin (K+1)} (hw : w ∘ σ = w) (hx : w x = b) :
      orbit σ x ⊆ univ.filter (fun y => w y = b) :=
    fun y hy => mem_filter.mpr ⟨mem_univ _,(fixed_col σ hw ((mem_orbit σ x y).mp hy)).trans hx⟩
  have eq (w : X → Fin (K+1)) (hw : w ∘ σ = w) :
      (P w ∧ ¬ ∃ y, moving g b A w y) ↔
      cnt w = splitCnt g b r n i j ∧ w x = b ∧ minimalPeriod σ x = cnt w b := by
    constructor
    · rintro ⟨⟨⟨he,hi⟩,hx⟩,hn⟩
      have ng : cnt w g = 0 := by
        apply (cnt_zero w g).mpr
        intro y hy
        by_cases e : σ.SameCycle x y
        · exact hgb (hy.symm.trans ((fixed_col σ hw e).trans hx))
        exact hn ⟨y,e,Or.inl hy⟩
      have nb : minimalPeriod σ x = cnt w b := by
        rw [← orbit_card]
        apply congrArg Finset.card
        refine Subset.antisymm (same hw hx) fun y hy => ?_
        exact (mem_orbit σ x y).mpr (by_contra fun e => hn ⟨y,e,Or.inr (mem_filter.mp hy).2⟩)
      have e := merge_sum g b r hgb hgr hbr w
      rw [he,hi,ng] at e
      exact ⟨(edge_split g b r n hgb hgr hbr hg hb hm.le w).mp ⟨he,hi,by omega⟩, hx, nb⟩
    · rintro ⟨he,hx,hn⟩
      have ht := (edge_split g b r n hgb hgr hbr hg hb hm.le w).mpr he
      have ng : cnt w g = 0 := by rw [he]; simp [splitCnt,hm]
      have e := eq_of_subset_of_card_le (same hw hx) (by rw [orbit_card,hn]; exact le_rfl)
      refine ⟨⟨⟨ht.1,ht.2.1⟩,hx⟩,?_⟩
      rintro ⟨y,hy,hy'⟩
      rcases hy' with h|h
      · exact (cnt_zero _ _).mp ng _ h
      · exact hy ((mem_orbit σ x y).mp (e.symm ▸ mem_filter.mpr ⟨mem_univ _,h⟩))
  apply sum_congr
  · exact filter_congr fun w _ => and_congr_right (eq w)
  intro w hw
  have hn := (mem_filter.mp hw).2.2.1
  rw [sgn_empty _ _ _ ((cnt_zero w g).mp (by rw [hn];simp [splitCnt,hm])),one_mul]

include hgb hgr hbr hg hb in
theorem weight {i j : ℕ} (hm : i+j = n r) :
    (∑ t ∈ range (Fintype.card X + 1), (t:ℝ) * mat σ g b r φ n i t) =
    plain σ (fun w => site σ w b * φ (merge g b r w)) (splitCnt g b r n i j) := by
  rw [mat_row]
  have e (w : X → Fin (K+1)) : (cnt w b:ℝ) = ∑ x, if w x = b then (1:ℝ) else 0 := by
    simp [cnt]
  simp only [plain,site,e,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  conv => rhs; simp only [sum_filter (s:=univ) (p:=fun x => _ ∧ minimalPeriod σ x = _)]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter,filter_filter]
  have h := mark σ g b r φ hgb hgr hbr n hg hb hm x
  simp only [sum_filter] at h
  simpa only [sum_filter,ite_mul,zero_mul,←ite_and,and_assoc] using h
end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}
variable (τ : I → Perm X) (β : ℝ) (B G : Finset (Fin (K+1)))
  (g b r : Fin (K+1)) (n : Fin (K+1) → ℕ)

def boxSum (i j : ℕ) : ℝ :=
  ∑ σ, wt τ β σ * mat σ g b r (fact σ B G) n i j

variable (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r)
  (hg : n g = 0) (hb : n b = 0)
  (hf : ∀ c ∈ B ∪ G, c ≠ g ∧ c ≠ b ∧ c ≠ r)

include hf in
theorem fact_merge (σ : Perm X) (w : X → Fin (K+1)) :
    fact σ B G (merge g b r w) = fact σ B G w := by
  have col (c) (hc : c ∈ B ∪ G) (x) : merge g b r w x = c ↔ w x = c := by
    obtain ⟨hg,hb,hr⟩ := hf c hc
    unfold merge
    split_ifs with h
    · exact iff_of_false hr.symm (fun e => h.elim (fun h' => hg (e.symm.trans h'))
        (fun h' => hb (e.symm.trans h')))
    rfl
  unfold fact
  congr 1
  · refine prod_congr rfl fun c hc => ?_
    have h := mem_union_left G hc
    unfold site
    rw [merge_other g b r (hf c h).1 (hf c h).2.1 (hf c h).2.2]
    simp only [col c h]
  · refine prod_congr rfl fun c hc => ?_
    have h := mem_union_right B hc
    unfold sgn
    rw [merge_other g b r (hf c h).1 (hf c h).2.1 (hf c h).2.2]
    congr 2
    exact funext fun x => propext (col c h x)

include hgb hgr hbr hg hb hf in
theorem box_tr {i j : ℕ} (h : i+j ≤ n r) :
    boxSum τ β B G g b r n i j = core τ β B (insert g G) (splitCnt g b r n i j) := by
  have hng : g ∉ G := fun hm => (hf g (mem_union_right B hm)).1 rfl
  unfold boxSum core
  refine sum_congr rfl fun σ _ => congrArg (wt τ β σ * ·) ?_
  unfold mat plain
  have ht : ∀ w : X → Fin (K+1), edge g b r n i j w ↔ cnt w = splitCnt g b r n i j :=
    edge_split g b r n hgb hgr hbr hg hb h
  simp only [ht, fact_merge B G g b r hf]
  refine sum_congr rfl fun w _ => ?_
  unfold fact
  rw [prod_insert hng,mul_left_comm]

include hgb hgr hbr hg hb hf in
theorem box_wt {i j : ℕ} (hm : i+j=n r) :
    (∑ t ∈ range (Fintype.card X + 1), (t:ℝ) * boxSum τ β B G g b r n i t) =
      core τ β (insert b B) G (splitCnt g b r n i j) := by
  have hnb : b ∉ B := fun hm => (hf b (mem_union_left G hm)).2.1 rfl
  unfold boxSum core
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have eq : fact σ (insert b B) G =
      fun w => site σ w b * fact σ B G (merge g b r w) := by
    funext w
    rw [fact_merge B G g b r hf]
    simp only [fact,prod_insert hnb,mul_assoc]
  rw [eq,← weight σ _ _ _ _ hgb hgr hbr _ hg hb hm,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hgb hgr hbr hg hb hf in
theorem box_rect {i j : ℕ} (hj : 1 ≤ j) (hm : i+j=n r) (hv : n r ≤ Fintype.card X) :
    (∑ a ∈ range (i+1), ∑ t ∈ range j, boxSum τ β B G g b r n a t) = -core τ β B G n ∧
    (∑ t ∈ range j, ((j:ℝ)-t)*boxSum τ β B G g b r n i t) =
      -core τ β (insert b B) G (splitCnt g b r n i j) := by
  refine rect_id hj (hm.le.trans hv) ?_ ?_ ?_ (box_wt τ β B G g b r n hgb hgr hbr hg hb hf hm)
  · intro a t ht
    exact sum_eq_zero fun σ _ => by rw [mat_zero σ _ _ _ _ hgb hgr hbr n (by omega),mul_zero]
  · intro a
    unfold boxSum core
    rw [sum_comm]
    simp only [←mul_sum, row_sum _ _ _ _ _ hgb hgr hbr n hg hb,hm]
    split_ifs <;> simp
  · intro t ht
    unfold boxSum
    rw [sum_comm]
    refine sum_eq_zero fun σ _ => ?_
    rw [← mul_sum,col_sum σ _ _ _ _ hgr hgb.symm hbr n (by omega),mul_zero]
end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K : ℕ}
variable (τ : I → Perm X) (β : ℝ) (B G : Finset (Fin (K+1)))
  (g b r : Fin (K+1)) (n : Fin (K+1) → ℕ)

def join (b r : Fin (K+1)) (n : Fin (K+1) → ℕ) (c : Fin (K+1)) :=
  if c = b then 0 else if c = r then n r + n b else n c

def feed (g b : Fin (K+1)) (n : Fin (K+1) → ℕ) (t : ℕ) (c : Fin (K+1)) :=
  if c = g then n b - t else if c = b then t else n c

variable (hgb : g ≠ b) (hgr : g ≠ r) (hbr : b ≠ r)
  (hg : n g = 0)
  (hf : ∀ c ∈ B ∪ G, c ≠ g ∧ c ≠ b ∧ c ≠ r)

include hgr hbr in
theorem split_back (t : ℕ) :
    splitCnt g b r (join b r n) (n r) t = feed g b n t := by
  funext c
  by_cases h : c = r
  · simp [splitCnt,feed,h,hbr.symm,hgr.symm]
  simp [splitCnt,feed,join,h,hbr.symm]
  split_ifs <;> omega

include hg in
theorem feed_back : feed g b n (n b) = n := by
  funext c
  by_cases h : c = g
  · simp [feed,h,hg]
  by_cases h' : c = b
  · subst c; simp [feed,h]
  simp [feed,h,h']

include hbr in
theorem join_total :
    ∑ c, join b r n c = ∑ c, n c := by
  have he (c) : join b r n c + (if c = b then n b else 0) =
      n c + (if c = r then n b else 0) := by
    by_cases h : c = b
    · simp [h,join,hbr]
    by_cases u : c = r <;> simp [h,u,join,hbr.symm]
  have hs := sum_congr (rfl : (univ : Finset (Fin (K+1))) = univ) (fun c _ => he c)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hs
  omega

include hgb hg in
theorem feed_total {t : ℕ} (ht : t ≤ n b) :
    ∑ c, feed g b n t c = ∑ c, n c := by
  have he (c) : feed g b n t c + (if c = b then n b - t else 0) =
      n c + (if c = g then n b - t else 0) := by
    by_cases h : c = b
    · simp [h,feed,hgb.symm,ht]
    by_cases u : c = g <;> simp [h,u,feed,hgb,hg]
  have hs := sum_congr (rfl : (univ : Finset (Fin (K+1))) = univ) (fun c _ => he c)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hs
  omega

include hgb hgr hbr hg hf in
theorem expand (hv : ∑ c, n c = Fintype.card X) :
    core τ β (insert b B) G n =
      ∑ t ∈ range (n b + 1), (t:ℝ) * core τ β B (insert g G) (feed g b n t) := by
  have hj : join b r n g = 0 := by simp [join,hgb,hgr,hg]
  have hj' : join b r n b = 0 := by simp [join]
  have hm : n r + n b = join b r n r := by simp [join,hbr.symm]
  have hn : n b ≤ Fintype.card X :=
    (single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans hv.le
  have hw := box_wt τ β B G g b r _ hgb hgr hbr hj hj' hf hm
  rw [split_back g b r n hgr hbr,feed_back g b n hg] at hw
  rw [← hw, ← sum_subset (range_mono (Nat.succ_le_succ hn)) (f:=fun t : ℕ =>
    (t:ℝ) * boxSum τ β B G g b r (join b r n) (n r) t) (by
      intro t _ ht
      simp only [mem_range,not_lt] at ht
      have hh : boxSum τ β B G g b r (join b r n) (n r) t = 0 :=
        sum_eq_zero fun σ _ => by rw [mat_zero σ _ _ _ _ hgb hgr hbr _ (by omega),mul_zero]
      rw [hh,mul_zero])]
  refine sum_congr rfl fun t ht => ?_
  have h := mem_range.mp ht
  rw [box_tr τ β B G g b r _ hgb hgr hbr hj hj' hf (by omega),
    split_back g b r n hgr hbr]
end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K d : ℕ}
  {τ : I → Perm X} {β E : ℝ}
  {B G H : Finset (Fin (K+1))} {g b r : Fin (K+1)} {n m : Fin (K+1) → ℕ}

def Stable (τ : I → Perm X) (β : ℝ) (B G H : Finset (Fin (K+1))) (d : ℕ) (ε : ℝ) :=
  ∀ n, (∑ c, n c) = Fintype.card X → (∀ h ∈ H, n h = 0) →
  (∀ g ∈ G, d ≤ n g → |core τ β B G n| ≤ ε) ∧
  ∀ m, (∑ c, m c) = Fintype.card X → (∀ c ∈ B ∪ G ∪ H, n c = m c) →
    (∀ c, n c ≠ m c → d ≤ n c ∧ d ≤ m c) →
    |core τ β B G n - core τ β B G m| ≤ ε

def amp (V k : ℕ) (E : ℝ) := (((V:ℝ)+1)^2)^k * E

theorem sum_bound {f : ℕ → ℝ} {a V k : ℕ} (ha : a ≤ V) (he : 0 ≤ E)
    (hf : ∀ t ≤ a, |f t| ≤ amp V k E) :
    |∑ t ∈ range (a+1), (t:ℝ)*f t| ≤ amp V (k+1) E := by
  have hp : 0 ≤ amp V k E := by unfold amp; positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (a+1), ((V:ℝ)+1)*amp V k E := by
      apply sum_le_sum
      intro t ht
      have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul ((Nat.cast_le.mpr (ht'.trans ha)).trans (le_add_of_nonneg_right zero_le_one))
        (hf t ht') (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      have hx : amp V (k+1) E = ((V:ℝ)+1)*(((V:ℝ)+1)*amp V k E) := by
        unfold amp; ring
      rw [hx]
      gcongr

theorem stable (he : 0 ≤ E)
    (flat : MultiFlat K d E (fun G => signedT G τ β))
    (bd : B.card ≤ H.card)
    (dis : Disjoint B G)
    (dh : Disjoint H (B ∪ G))
    (hr : r ∉ B ∪ G ∪ H) :
    Stable τ β B G H d (amp (Fintype.card X) B.card E) := by
  induction B using Finset.induction_on generalizing G H with
  | empty =>
    intro n hv hn
    simp only [empty,card_empty,amp,pow_zero,one_mul]
    exact ⟨flat.tail G n,fun m hm heq hl => flat.eq G n m (hv.trans hm.symm)
      (fun c hc => heq c (by simp [hc])) hl⟩
  | @insert b B hb ih =>
    rw [card_insert_of_notMem hb] at bd ⊢
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < H.card by omega)
    have ng := Finset.disjoint_left.mp dh hg
    simp only [mem_union,mem_insert,not_or] at ng hr
    have nb := Finset.disjoint_left.mp dis (mem_insert_self b B)
    have hgb : g ≠ b := ng.1.1
    have hgr : g ≠ r := by rintro rfl; exact hr.2 hg
    have hbr := Ne.symm hr.1.1.1
    have hf : ∀ c ∈ B ∪ G, c ≠ g ∧ c ≠ b ∧ c ≠ r := by
      intro c hc
      refine ⟨?_,?_,?_⟩
      · rintro rfl; exact (mem_union.mp hc).elim ng.1.2 ng.2
      · rintro rfl; exact (mem_union.mp hc).elim hb nb
      · rintro rfl; exact (mem_union.mp hc).elim hr.1.1.2 hr.1.2
    have step := ih (G:=insert g G) (H:=H.erase g)
      (by rw [card_erase_of_mem hg];omega)
      (disjoint_left.mpr (by
        intro c hc h
        rcases mem_insert.mp h with rfl|h
        · exact ng.1.2 hc
        · exact disjoint_left.mp dis (mem_insert_of_mem hc) h))
      (disjoint_left.mpr (by
        intro c hc h
        have h1 := disjoint_left.mp dh (mem_erase.mp hc).2
        simp only [mem_union,mem_insert] at h h1
        exact h.elim (fun e => h1 (.inl (.inr e))) fun e =>
          e.elim (mem_erase.mp hc).1 (fun m => h1 (.inr m))))
      (by simp [hr.1.1.2,hr.1.2,hgr.symm,hr.2])
    intro n hv hn
    have hng := hn g hg
    have hnle : n b ≤ Fintype.card X :=
      (single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans hv.le
    have zeros (t) : ∀ h ∈ H.erase g, feed g b n t h = 0 := by
      intro h hh
      have h' := (mem_erase.mp hh).2
      have hnb : h ≠ b := by
        rintro rfl
        exact disjoint_left.mp dh h' (mem_union_left _ (mem_insert_self _ _))
      simp [feed,(mem_erase.mp hh).1,hnb,hn h h']
    constructor
    · intro c hc hdc
      rw [expand τ β B G g b r n hgb hgr hbr hng hf hv]
      apply sum_bound hnle he
      intro t ht
      apply (step _ ((feed_total g b n hgb hng ht).trans hv) (zeros t)).1 c (mem_insert_of_mem hc)
      simpa [feed,(hf c (mem_union_right B hc)).1,(hf c (mem_union_right B hc)).2.1] using hdc
    · intro m hm hfix hlarge
      have hmg : m g = 0 := (hfix g (by simp [hg])).symm.trans hng
      have hbeq := hfix b (by simp)
      rw [expand τ β B G g b r n hgb hgr hbr hng hf hv,
        expand τ β B G g b r m hgb hgr hbr hmg hf hm,←hbeq,←sum_sub_distrib]
      simp only [←mul_sub]
      apply sum_bound hnle he
      intro t ht
      refine (step _ ((feed_total g b n hgb hng ht).trans hv) (zeros t)).2 _
        ((feed_total g b m hgb hmg (ht.trans_eq hbeq)).trans hm) ?_ ?_
      · intro c hc
        simp only [mem_union,mem_insert,mem_erase] at hc
        by_cases e : c=g
        · simp [feed,e,hbeq]
        have hcm := hfix c (by simp only [mem_union,mem_insert]; tauto)
        simp [feed,hbeq,hcm]
      · intro c h
        by_cases hcg : c=g
        · simp [feed,hcg,hbeq] at h
        by_cases hcb : c=b
        · simp [feed,hcb,hgb.symm] at h
        simp only [feed,ite_eq_right hcg,ite_eq_right hcb] at h ⊢
        exact hlarge c h
end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K d : ℕ}
  {τ : I → Perm X} {β E : ℝ}
  {B H : Finset (Fin (K+1))} {g b r : Fin (K+1)} {n : Fin (K+1) → ℕ}

theorem eliminate (he : 0 ≤ E) (hd : 2 ≤ d)
    (flat : MultiFlat K d E (fun G => signedT G τ β))
    (bd : (insert b B).card ≤ H.card)
    (dh : Disjoint H (insert b B)) (hb : b ∉ B) (hr : r ∉ insert b B ∪ H)
    (hv : ∑ c, n c = Fintype.card X)
    (hz : ∀ h ∈ H, n h = 0) (hrd : 2*d ≤ n r) (hbd : 2*d ≤ n b) :
    |core τ β (insert b B) ∅ n - core τ β B ∅ (join b r n)| ≤
      2 * ((Fintype.card X:ℝ)+1)^2 * amp (Fintype.card X) B.card E := by
  rw [card_insert_of_notMem hb] at bd
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < H.card by omega)
  have ng := disjoint_left.mp dh hg
  simp only [mem_union,mem_insert,not_or] at ng hr
  have hgb : g ≠ b := ng.1
  have hgr : g ≠ r := by rintro rfl;exact hr.2 hg
  have hbr := Ne.symm hr.1.1
  have hf : ∀ c ∈ B ∪ (∅ : Finset (Fin (K+1))), c ≠ g ∧ c ≠ b ∧ c ≠ r := by
    intro c hc
    simp only [union_empty] at hc
    exact ⟨fun h => ng.2 (h ▸ hc),fun h => hb (h ▸ hc),fun h => hr.1.2 (h ▸ hc)⟩
  have st := stable (B:=B) (H:=H.erase g) (G:=insert g ∅) (r:=r) he flat
    (by rw [card_erase_of_mem hg]; omega)
    (by simp [ng.2])
    (disjoint_left.mpr (by
      intro c hc h
      have h1 := disjoint_left.mp dh (mem_erase.mp hc).2
      simp only [mem_union,mem_insert,not_or,notMem_empty,or_false] at h h1
      exact h.elim h1.2 (mem_erase.mp hc).1))
    (by simp [hr.1.2,hgr.symm,hr.2])
  let u := join b r n
  have h0 : u g = 0 := by simp [u,join,hgb,hgr,hz g hg]
  have h1 : u b = 0 := by simp [u,join]
  have hm : n r+n b = u r := by simp [u,join,hbr.symm]
  have ut : ∑ c, u c = Fintype.card X := (join_total b r n hbr).trans hv
  have hu : u r ≤ Fintype.card X :=
    (single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (mem_univ r)).trans ut.le
  have hs (i j) : ∀ h ∈ H.erase g, splitCnt g b r u i j h = 0 := by
    intro h hh
    obtain ⟨hng,hH⟩ := mem_erase.mp hh
    have hnb : h ≠ b := by rintro rfl;exact disjoint_left.mp dh hH (mem_insert_self _ _)
    have hnr : h ≠ r := by rintro rfl;exact hr.2 hH
    simp [splitCnt,u,join,hng,hnb,hnr,hz h hH]
  obtain ⟨ha,hb'⟩ := box_rect τ β B ∅ g b r u hgb hgr hbr h0 h1 hf (by omega : 1 ≤ n b) hm hu
  rw [show splitCnt g b r u (n r) (n b) = n from
    (split_back g b r n hgr hbr _).trans (feed_back g b n (hz g hg))] at hb'
  refine rect_estimate (by unfold amp; positivity) hrd hbd (hm.le.trans hu) ha hb' ?_ ?_
  · intro i t ht
    rw [box_tr _ _ _ _ _ _ _ _ hgb hgr hbr h0 h1 hf (by omega)]
    apply (st _ ((split_sum g b r u hgb hgr hbr h0 h1 (by omega)).trans ut)
      (hs i t)).1 g (mem_insert_self _ _)
    simp [splitCnt]; omega
  intro a t v hA ht hfull
  rw [box_tr _ _ _ _ _ _ _ _ hgb hgr hbr h0 h1 hf (by omega),
      box_tr _ _ _ _ _ _ _ _ hgb hgr hbr h0 h1 hf (by omega)]
  refine (st _ ((split_sum g b r u hgb hgr hbr h0 h1 (by omega)).trans ut) (hs a (t+v))).2 _
    ((split_sum g b r u hgb hgr hbr h0 h1 (by omega)).trans ut) ?_ ?_
  · intro c hc
    simp only [mem_union,mem_insert,notMem_empty,or_false] at hc
    rcases hc with (hc|e)|hc
    · simp [splitCnt,(hf c (mem_union_left _ hc)).1,(hf c (mem_union_left _ hc)).2.1,
        (hf c (mem_union_left _ hc)).2.2]
    · simp [e,splitCnt];omega
    exact (hs _ _ _ hc).trans (hs _ _ _ hc).symm
  intro c h
  have hex : a+(t+v)=a+v+t := by omega
  simp only [splitCnt,hex] at h ⊢
  split_ifs at * <;> omega
end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {K d : ℕ}
  {τ : I → Perm X} {β E : ℝ}
  {B H : Finset (Fin (K+1))} {r : Fin (K+1)} {n : Fin (K+1) → ℕ}

theorem amp_mono (V k : ℕ) (he : 0 ≤ E) :
    amp V k E ≤ amp V (k+1) E := by
  unfold amp
  apply mul_le_mul_of_nonneg_right _ he
  exact pow_le_pow_right₀ (one_le_pow₀ (by simp)) k.le_succ

theorem collapse (he : 0 ≤ E) (hd : 2 ≤ d)
    (flat : MultiFlat K d E (fun G => signedT G τ β))
    (bd : B.card ≤ H.card)
    (dh : Disjoint H B) (hr : r ∉ B ∪ H)
    (hv : ∑ c, n c = Fintype.card X)
    (hz : ∀ h ∈ H, n h = 0) (hrd : 2*d ≤ n r) (hbd : ∀ b ∈ B, 2*d ≤ n b) :
    ∃ u, (∑ c, u c) = Fintype.card X ∧ n r ≤ u r ∧
      (∀ c, c ≠ r → u c = if c ∈ B then 0 else n c) ∧
      |core τ β B ∅ n - signedT ∅ τ β u| ≤
        2 * B.card * amp (Fintype.card X) B.card E := by
  induction B using Finset.induction_on generalizing n with
  | empty => exact ⟨n,hv,le_rfl,by simp, by simp [empty]⟩
  | @insert b B hb ih =>
    have elim := eliminate he hd flat bd dh hb hr hv hz hrd (hbd _ (mem_insert_self _ _))
    have hbr : b ≠ r := by rintro rfl;exact hr (mem_union_left _ (mem_insert_self _ _))
    have hnr : n r ≤ join b r n r := by simp [join,hbr.symm]
    have ht := (join_total b r n hbr).trans hv
    have hsub := subset_insert b B
    have zn (h) (hh : h ∈ H) : join b r n h = 0 := by
      have hne : h ≠ r := by rintro rfl; exact hr (mem_union_right _ hh)
      simp [join,hne,hz h hh]
    have pos (c) (hc : c ∈ B) : 2*d ≤ join b r n c := by
      have hne : c ≠ r := by rintro rfl; exact hr (mem_union_left _ (hsub hc))
      have hcb : c ≠ b := by rintro rfl; exact hb hc
      simpa [join,hne,hcb] using hbd c (hsub hc)
    obtain ⟨u,hu,hur,hout,heq⟩ := ih ((card_le_card hsub).trans bd)
      (dh.mono_right hsub) (fun h => hr (union_subset_union hsub Subset.rfl h))
      ht zn (hrd.trans hnr) pos
    refine ⟨u,hu,hnr.trans hur,?_,?_⟩
    · intro c hcr
      rw [hout c hcr]
      simp only [join,hcr,ite_false,mem_insert]
      split_ifs <;> tauto
    refine (abs_sub_le _ (core τ β B ∅ (join b r n)) _).trans ((add_le_add elim heq).trans ?_)
    rw [card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one]
    have hlim := amp_mono (Fintype.card X) B.card he
    have heq' : 2 * ((Fintype.card X:ℝ) + 1) ^ 2 * amp (Fintype.card X) B.card E =
        2 * amp (Fintype.card X) (B.card+1) E := by unfold amp;ring
    rw [heq']
    nlinarith only [mul_le_mul_of_nonneg_left hlim (Nat.cast_nonneg (α:=ℝ) B.card)]
end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical

/-- Marked, cancelling and ordinary colours in a common finite alphabet. -/
structure Colors (m r K : ℕ) where
  e : (Fin m ⊕ Fin m ⊕ Fin (r+1)) ≃ Fin (K+1)

namespace Colors
def canonical (m r : ℕ) : Colors m r (m+m+r) :=
  ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)⟩
variable {m r K : ℕ} (C : Colors m r K)

def b (i : Fin m) := C.e (.inl i)
def h (i : Fin m) := C.e (.inr (.inl i))
def o (a : Fin (r+1)) := C.e (.inr (.inr a))
def B := univ.image C.b
def H := univ.image C.h

theorem b_inj : Injective C.b := fun _ _ h => Sum.inl.inj (C.e.injective h)
theorem h_inj : Injective C.h := fun _ _ h => Sum.inl.inj (Sum.inr.inj (C.e.injective h))
theorem o_inj : Injective C.o := fun _ _ h => Sum.inr.inj (Sum.inr.inj (C.e.injective h))

@[simp] theorem b_ne_h (i j : Fin m) : C.b i ≠ C.h j := by simp [b,h]
@[simp] theorem b_ne_o (i : Fin m) (a : Fin (r+1)) : C.b i ≠ C.o a := by simp [b,o]
@[simp] theorem h_ne_o (i : Fin m) (a : Fin (r+1)) : C.h i ≠ C.o a := by simp [h,o]
@[simp] theorem card_B : C.B.card = m := by rw [B,card_image_of_injective _ C.b_inj];simp
@[simp] theorem card_H : C.H.card = m := by rw [H,card_image_of_injective _ C.h_inj];simp
theorem dh : Disjoint C.H C.B := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,e⟩ := mem_image.mp hy
  exact C.b_ne_h j i e

theorem cases' {P : Fin (K+1) → Prop} (x : Fin (K+1))
    (hb : ∀ i, P (C.b i)) (hh : ∀ i, P (C.h i)) (ho : ∀ a, P (C.o a)) : P x := by
  obtain ⟨i,rfl⟩ := C.e.surjective x
  rcases i with i|i|a
  · exact hb i
  · exact hh i
  · exact ho a

def fill (j : Fin m → ℕ) (n : Fin (r+1) → ℕ) (c : Fin (K+1)) :=
  Sum.elim j (Sum.elim (fun _ => 0) n) (C.e.symm c)

variable (j : Fin m → ℕ) (n : Fin (r+1) → ℕ)
@[simp] theorem fill_b (i : Fin m) : C.fill j n (C.b i) = j i := by simp [b,fill]
@[simp] theorem fill_h (i : Fin m) : C.fill j n (C.h i) = 0 := by simp [h,fill]
@[simp] theorem fill_o (a : Fin (r+1)) : C.fill j n (C.o a) = n a := by simp [o,fill]

theorem total : ∑ c, C.fill j n c = (∑ i, j i) + ∑ a, n a := by
  rw [← C.e.sum_comp (C.fill j n),Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [fill]

end Colors
end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {m r K d : ℕ}
  (C : Colors m r K) (τ : I → Perm X) (β : ℝ) {E : ℝ}

theorem Colors.cnt_o (v : X → Fin (r+1)) : cnt (C.o ∘ v) = C.fill 0 (cnt v) := by
  funext c
  refine C.cases' (P:=fun c => cnt (C.o ∘ v) c = C.fill 0 (cnt v) c) c ?_ ?_ ?_
  · intro i; rw [C.fill_b]; exact (cnt_zero _ _).mpr (fun x => (C.b_ne_o i (v x)).symm)
  · intro i; rw [C.fill_h]; exact (cnt_zero _ _).mpr (fun x => (C.h_ne_o i (v x)).symm)
  · intro a; simp [cnt,C.o_inj.eq_iff]

theorem one_color (σ : Perm X) (n : Fin (r+1) → ℕ) :
    Cooling.plain σ (pad n) ≤
      ∑ w ∈ univ.filter (fun w : X → Fin (K+1) => w ∘ σ = w ∧ cnt w = C.fill 0 n),
        ∏ g ∈ (∅ : Finset (Fin (K+1))), sgn σ g w := by
  rw [plain_eq]
  simp only [prod_empty,sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  apply card_le_card_of_injOn (fun v => C.o ∘ v)
  · intro v hv
    obtain ⟨h,h'⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [Function.comp_assoc,h],by rw [C.cnt_o,h']⟩
  exact fun v _ w _ he => funext fun x => C.o_inj (congrFun he x)

theorem low_plain (hb : 0 ≤ β)
    (flat : MultiFlat K d E (fun G => signedT G τ β))
    (u : Fin (K+1) → ℕ) (hu : ∑ c, u c = Fintype.card X) (hd : ∀ a, d ≤ u (C.o a)) :
    part r τ β / countH r (Fintype.card X) ≤ signedT ∅ τ β u + E := by
  rw [div_le_iff₀ (hist_pos _ _),mul_comm,← hist_card,← nsmul_eq_mul,
    ← sum_const,← sum_trc]
  refine sum_le_sum fun n hn => le_trans ?_ (flat.mono (C.fill 0 n) u ?_ ?_)
  · rw [trc_plain _ _ _ _ (pad_g _)]
    exact sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (one_color C σ n) (wt_pos _ hb _)
  · rw [C.total,hu,(mem_hist _).mp hn];simp
  intro c
  refine C.cases' (P:=fun c => u c < C.fill 0 n c → d ≤ u c) c ?_ ?_ ?_
  · simp
  · simp
  exact fun a _ => hd a

end Cooling.Marked
end

noncomputable section
namespace Cooling.Marked
open Equiv Equiv.Perm Finset Function
open scoped Classical

def waste (r m N : ℕ) (E : ℝ) := countH r N * (E + 2*m*amp N m E)
def shift (r d : ℕ) (a : Fin (r+1) → ℕ) := fun k => a k + 2*d

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] {m r K d : ℕ}
  (C : Colors m r K) (τ : I → Perm X) (β : ℝ) {E : ℝ}
  (hb : 0 ≤ β) (he : 0 ≤ E) (hd : 2 ≤ d)
  (flat : MultiFlat K d E (fun G => signedT G τ β))
include hb he hd flat in
theorem low_core (j : Fin m → ℕ) (n : Fin (r+1) → ℕ)
    (ht : (∑ i, j i) + (∑ a, n a) = Fintype.card X)
    (hj : ∀ i, 2*d ≤ j i) (hn : ∀ a, 2*d ≤ n a) :
    (1 - waste r m (Fintype.card X) E) * (part r τ β / countH r (Fintype.card X)) ≤
      core τ β C.B ∅ (C.fill j n) := by
  have hout (a) : C.o a ∉ C.B ∪ C.H := by simp [Colors.B,Colors.H]
  obtain ⟨u,hu,hur,hout',heq⟩ := collapse he hd flat (by rw [C.card_B,C.card_H]) C.dh
    (hout 0) ((C.total j n).trans ht)
    (by intro c hc; obtain ⟨i,_,rfl⟩ := mem_image.mp hc; rw [C.fill_h])
    (by rw [C.fill_o];exact hn _)
    (by intro c hc; obtain ⟨i,_,rfl⟩ := mem_image.mp hc; rw [C.fill_b]; exact hj i)
  rw [C.card_B] at heq
  have hdu (a) : d ≤ u (C.o a) := by
    have hna : d ≤ C.fill j n (C.o a) := by rw [C.fill_o]; specialize hn a;omega
    by_cases h : C.o a = C.o 0
    · rw [h] at hna ⊢; exact hna.trans hur
    rw [hout' _ h, ite_eq_right (fun h => hout a (mem_union_left _ h))]
    exact hna
  have h0 := low_plain C τ β hb flat u hu hdu
  let z := E + 2*m*amp (Fintype.card X) m E
  have hz : 0 ≤ z := by unfold z amp; positivity
  have hp := hist_pos r (Fintype.card X)
  have hs := le_mul_of_one_le_right hz (part_ge r τ β hb)
  have hr : (1 - waste r m (Fintype.card X) E) * (part r τ β / countH r (Fintype.card X)) =
      part r τ β / countH r (Fintype.card X) - z * part r τ β := by
    unfold waste z
    field_simp
  rw [hr]
  unfold z at hs ⊢
  linarith [(abs_le.mp heq).1]

include hb he hd flat in
theorem low_sum (M : ℕ) (j : Fin m → ℕ)
    (ht : (∑ i, j i) + (M+(r+1)*(2*d)) = Fintype.card X)
    (hj : ∀ i, 2*d ≤ j i) :
    countH r M * ((1-waste r m (Fintype.card X) E)*(part r τ β / countH r (Fintype.card X))) ≤
      ∑ n ∈ (hist r M).image (shift r d), core τ β C.B ∅ (C.fill j n) := by
  have hi : Injective (shift r d) := by
    intro a b e; funext k; exact Nat.add_right_cancel (congrFun e k)
  rw [sum_image hi.injOn,←hist_card,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun a ha => low_core C τ β hb he hd flat j _ ?_ hj (fun k => Nat.le_add_left _ _)
  simp only [shift,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,(mem_hist _).mp ha]
  exact ht

end Cooling.Marked
end
