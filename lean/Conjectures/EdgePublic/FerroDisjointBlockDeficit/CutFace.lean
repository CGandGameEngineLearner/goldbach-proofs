import Conjectures.EdgePublic.FerroDisjointBlockDeficit.CutStep

noncomputable section
namespace FTOD.EndWindow

open Finset Equiv Filter
open scoped Classical

variable {r l : ℕ} {β : ℝ}

variable {a b M : ℝ}

def loss (β M : ℝ) (k r : ℕ) : ℝ := β * price M k * 6 * ((r:ℝ)+3)^2

lemma loss_le (hb : 0 < β) (hm : 0 ≤ M) (k r l : ℕ) :
    β / 2 * price M k * (cutEdges r l).card ≤ loss β M k r / 2 := by
  have hp : 0 < price M k := by linarith [price_ge hm k]
  have hc : ((cutEdges r l).card:ℝ) ≤ 6*((r:ℝ)+3)^2 := by exact_mod_cast cutEdges_card r l
  exact (mul_le_mul_of_nonneg_left hc (show 0 ≤ β / 2 * price M k by positivity)).trans_eq
    (by unfold loss; ring)

def exterior (r l : ℕ) (β : ℝ) (k : ℕ) (u : BoxOutside r l → ℝ) :=
  FSM.totf (fun i : BoxOutside r l × Fin 3 => Equiv.swap i.1 (outsideTip i))
    (β/2) (charged u k)

lemma charged_box (hr : r ≤ l) (β : ℝ) (k : ℕ) (v : X l → ℝ)
    (hi : ∀ z ∈ boxSites r l, v z = a) :
    FSM.totf (patched hr) (β/2) (charged v k) =
      base r β a k * exterior r l β k (fun z => v z.val) := by
  obtain ⟨s,hs⟩ := seam_letters (boxSplit hr) FSM.tip outsideTip
  rw [totf_equiv (boxSplit hr) s _ (patched hr) hs]
  unfold exterior base total
  refine totf_disjoint _ _ _ _ _ _ (fun σ ρ => ?_)
  have he : (fun x : X r => v (boxSplit hr (.inl x))) = (fun _ => a) :=
    funext fun x => hi _ (coord_mem l x)
  rw [charged_split,he,charged_const]; rfl

lemma charged_cut (r : ℕ) (hb : 0 < β) (hm : 0 ≤ M) (k : ℕ) (v : X l → ℝ)
    (hv : ∀ z, |v z| ≤ M) (τ ρ : X l × Fin 3 → Perm (X l))
    (he : ∀ i ∉ cutEdges r l, τ i = ρ i)
    (hs : ∀ i, ∃ x y, τ i = swap x y) :
    FSM.totf τ (β/2) (charged v k) ≤
      Real.exp (loss β M k r / 2) * FSM.totf ρ (β/2) (charged v k) := by
  have hp : 1 ≤ price M k := by linarith [price_ge hm k]
  have hn : 0 ≤ FSM.totf ρ (β/2) (charged v k) := by
    rw [FSM.tot_eq]
    exact sum_nonneg fun _ _ => mul_nonneg (charged_nonneg _ _ _) (FSM.ww_nonneg _ (by positivity) _)
  refine (word_total τ ρ _ he _ (charged_nonneg v k) _ hp ?_ _ (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (loss_le hb hm k r l)) hn)
  intro i _ σ ψ
  obtain ⟨x,y,hi⟩ := hs i
  rw [hi]
  exact charged_swap v hm hv k σ ψ x y

lemma patch_local (hr : r ≤ l) (hb : 0 < β) (hm : 0 ≤ M) (k : ℕ) (v u : X l → ℝ)
    (hv : ∀ z, |v z| ≤ M) (hu : ∀ z, |u z| ≤ M)
    (hi : ∀ z ∈ boxSites r l, v z = b) (hj : ∀ z ∈ boxSites r l, u z = a)
    (ho : ∀ z ∉ boxSites r l, v z = u z) :
    Zval β k v * lap r β a k ≤
      Real.exp (loss β M k r) * (Zval β k u * lap r β b k) := by
  have h1 := charged_cut r hb hm k v hv (tau l) (patched hr) (patched_agrees hr)
    (fun i => ⟨i.1,FSM.tip i,rfl⟩)
  have h2 := charged_cut r hb hm k u hu (patched hr) (tau l)
    (fun i hi => (patched_agrees hr i hi).symm) (seam_swap (boxSplit hr) FSM.tip outsideTip)
  have he : (fun z : BoxOutside r l => v z.val) = (fun z => u z.val) :=
    funext fun z => ho _ z.property
  rw [charged_box hr β k v hi,he] at h1
  rw [charged_box hr β k u hj] at h2
  rw [lap_eq, lap_eq, Zval,Zval, div_mul_div_comm,div_mul_div_comm,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (part_zero _ hb).le (part_zero _ hb).le)
  unfold total
  let c := Real.exp (loss β M k r / 2)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (base_pos r hb a k).le
    _ = c * base r β b k * (base r β a k * exterior r l β k (fun z => u z.val)) := by
      unfold c; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos _).le (base_pos _ hb _ _).le)
    _ = _ := by
      rw [show Real.exp (loss β M k r) = c*c by
        unfold c; rw [← Real.exp_add]; congr 1; ring]
      unfold c
      ring

lemma patch_shift (hr : r ≤ l) (hb : 0 < β) (hm : 0 ≤ M) (k : ℕ)
    (x : X l) (v u : X l → ℝ) (hv : ∀ z, |v z| ≤ M) (hu : ∀ z, |u z| ≤ M)
    (hi : ∀ z ∈ Axis.slide (boxSites r l) x, v z = b)
    (hj : ∀ z ∈ Axis.slide (boxSites r l) x, u z = a)
    (ho : ∀ z ∉ Axis.slide (boxSites r l) x, v z = u z) :
    Zval β k v * lap r β a k ≤
      Real.exp (loss β M k r) * (Zval β k u * lap r β b k) := by
  rw [Zval_shift β k v x, Zval_shift β k u x]
  refine patch_local hr hb hm k _ _ (fun _ => hv _) (fun _ => hu _) ?_ ?_ ?_
  · exact fun z hz => hi _ (Patch.slide_add x hz)
  · exact fun z hz => hj _ (Patch.slide_add x hz)
  · exact fun z hz => ho _ (fun hh => hz (by
      simpa only [add_sub_cancel_right] using (Patch.slide_iff x _).mp hh))

def blend (A : Finset (X l)) (a b : ℝ) (z : X l) := if z ∈ A then b else a

lemma blend_bound (A : Finset (X l)) (ha : |a| ≤ M) (hb : |b| ≤ M) (z : X l) :
    |blend A a b z| ≤ M := by
  unfold blend
  split <;> assumption

lemma Zval_empty (l : ℕ) (β a b : ℝ) (k : ℕ) :
    Zval β k (blend (∅ : Finset (X l)) a b) = lap l β a k := by
  rw [lap]
  exact congrArg (Zval β k) (funext fun _ => by simp [blend])

lemma Zval_all (l : ℕ) (β a b : ℝ) (k : ℕ) :
    Zval β k (blend (univ : Finset (X l)) a b) = lap l β b k := by
  rw [lap]
  exact congrArg (Zval β k) (funext fun _ => by simp [blend])

lemma patch_cover {ι : Type} (hr : r ≤ l) (hb : 0 < β) (k : ℕ)
    (ha : |a| ≤ M) (hc : |b| ≤ M) (s : Finset ι) (u : ι → X l)
    (hd : (s : Set ι).PairwiseDisjoint (fun i => Axis.slide (boxSites r l) (u i))) :
    Zval β k (blend (s.biUnion fun i => Axis.slide (boxSites r l) (u i)) a b) *
      lap r β a k ^ s.card ≤
      lap l β a k * (Real.exp (loss β M k r) * lap r β b k) ^ s.card := by
  let B := fun i => Axis.slide (boxSites r l) (u i)
  induction s using Finset.induction_on with
  | empty => simp only [biUnion_empty, Zval_empty, card_empty, pow_zero, mul_one, le_refl]
  | @insert i s hi ih =>
    have hn (z : X l) (hz : z ∈ B i) : z ∉ s.biUnion B := by
      intro he
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp he
      exact disjoint_left.mp (hd (show i ∈ (↑(insert i s) : Set ι) from mem_insert_self _ _)
        (show j ∈ (↑(insert i s) : Set ι) from mem_insert_of_mem hj)
        (fun h => hi (h.symm ▸ hj))) hz hh
    have hs := ih (fun x hx y hy hxy => hd
      (show x ∈ (↑(insert i s) : Set ι) from mem_insert_of_mem hx)
      (show y ∈ (↑(insert i s) : Set ι) from mem_insert_of_mem hy) hxy)
    rw [biUnion_insert,card_insert_of_notMem hi,pow_succ,pow_succ]
    have hp := patch_shift (a:=a) (b:=b) hr hb ((abs_nonneg _).trans ha) k (u i)
      _ _ (blend_bound (B i ∪ s.biUnion B) ha hc) (blend_bound (s.biUnion B) ha hc)
      (fun z hz => ite_eq_left (mem_union_left _ hz)) (fun z hz => ite_eq_right (hn z hz))
      (fun z hz => by change z ∉ B i at hz; simp only [blend,mem_union,hz,false_or])
    have hv := lap_pos r hb a k
    have hw := lap_pos r hb b k
    rw [← mul_assoc, mul_right_comm (Zval _ _ _)]
    refine (mul_le_mul_of_nonneg_right hp (pow_nonneg hv.le _)).trans ?_
    rw [show Real.exp (loss β M k r) * (Zval β k (blend (s.biUnion B) a b) * lap r β b k) *
        lap r β a k ^ s.card = Zval β k (blend (s.biUnion B) a b) * lap r β a k ^ s.card *
        (Real.exp (loss β M k r) * lap r β b k) by ring, ← mul_assoc (lap l β a k)]
    exact mul_le_mul_of_nonneg_right hs (mul_nonneg (Real.exp_pos _).le hw.le)

end FTOD.EndWindow
end
