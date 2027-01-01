import Conjectures.EdgePublic.FerroCycleDensityMagnetization.CylTight

noncomputable section
namespace FTOD.CD
open Filter Finset Equiv Clock
open scoped Classical Topology

variable {l k : ℕ} {β : ℝ} {B : Finset Z}

def route {A : Type} (B : Finset Z) (k : ℕ) (embed : Z → A) (u : B → A) : Prop :=
  ∃ a : Fin (k+1) → B, embed (a 0) = embed 0 ∧
    ∀ i : Fin k, u (a i.castSucc) = embed (a i.succ) ∧ embed (a i.succ) ≠ embed 0

def localCount (B : Finset Z) (k l : ℕ) (u : B → X l) : ℝ :=
  if route B k (md l) u then 1 else 0

theorem reduced_route (k : ℕ) (u : B → Z) :
    ∀ᶠ l in atTop, route B k (md l) (md l ∘ u) ↔ route B k id u := by
  let S := insert 0 (B ∪ univ.image u)
  have h0 : (0:Z) ∈ S := mem_insert_self _ _
  have h1 (x : B) : (x:Z) ∈ S := mem_insert_of_mem (mem_union_left _ x.2)
  have h2 (x : B) : u x ∈ S := mem_insert_of_mem
    (mem_union_right _ (mem_image_of_mem u (mem_univ x)))
  filter_upwards [Two.md_distinct S] with l hl
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,hl (h1 _) h0 ha,fun i =>
      ⟨hl (h2 _) (h1 _) (h i).1, fun hi => (h i).2 (congrArg (md l) hi)⟩⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨a,congrArg (md l) ha,fun i =>
      ⟨congrArg (md l) (h i).1, fun hi => (h i).2 (hl (h1 _) h0 hi)⟩⟩

def listed (B : Finset Z) (l : ℕ) (σ : G l) : B → X l :=
  fun x => σ (md l x)

theorem route_iff (σ : G l) :
    route B k (md l) (listed B l σ) ↔ Alive σ 0 k ∧ stays B k σ := by
  have h0 : md l 0 = 0 := by funext i; simp [md,FSM.md]
  constructor
  · rintro ⟨a,ha,h⟩
    have hpos (j : ℕ) (hj : j ≤ k) : (σ^j) 0 = md l (a ⟨j,by omega⟩) := by
      induction j with
      | zero =>
        change (σ^0) 0 = md l (a 0)
        rw [pow_zero,Perm.one_apply,ha,h0]
      | succ j ih =>
        rw [pow_succ',Perm.mul_apply,ih (by omega)]
        exact (h ⟨j,by omega⟩).1
    refine ⟨?_,fun j hj =>
      mem_image.mpr ⟨_,(a ⟨j,by omega⟩).2,(hpos j hj).symm⟩⟩
    intro j hj hk
    rw [hpos j hk]
    cases j with
    | zero => omega
    | succ j =>
      have hh := (h ⟨j,by omega⟩).2
      rw [h0] at hh
      exact hh
  · rintro ⟨h,hB⟩
    have hm (i : Fin (k+1)) : ∃ x : B, md l x = (σ^i.val) 0 := by
      obtain ⟨x,hx,he⟩ := mem_image.mp (hB i.val (by omega))
      exact ⟨⟨x,hx⟩,he⟩
    choose a ha using hm
    refine ⟨a,by rw [ha,h0,Fin.val_zero,pow_zero,Perm.one_apply],?_⟩
    intro i
    rw [listed,ha,ha,h0,Fin.val_castSucc,Fin.val_succ,pow_succ',Perm.mul_apply]
    refine ⟨rfl,?_⟩
    simpa only [pow_succ',Perm.mul_apply] using h (i.val+1) (by omega) (by omega)

theorem local_limit (hb : 0 < β) (hs : Static β) (B : Finset Z) (k : ℕ) :
    ∃ a : ℝ, Tendsto (fun l => av l β (fun σ => localCount B k l (listed B l σ)))
      atTop (𝓝 a) := by
  refine test_limit (ι:=B) hb hs tendsto_id (localCount B k)
    (fun l u => by unfold localCount;split <;> norm_num) ?_ (fun z : B => (z:Z))
  intro y
  refine ⟨if route B k id y then 1 else 0,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [reduced_route k y] with l hl
  simp only [localCount,id_eq,hl]

theorem long_limit (hb : 0 < β) (hs : Static β) (k : ℕ) :
    ∃ a : ℝ, Tendsto (fun l => longProb l β k) atTop (𝓝 a) := by
  apply approximate_limit
  intro ε he
  obtain ⟨B,hB⟩ := stays_small hb hs k he
  refine ⟨_,local_limit hb hs B k,?_⟩
  filter_upwards [hB] with l hl
  rw [longProb,← av_sub]
  have hn (σ : G l) : 0 ≤
      (if Alive σ 0 k then (1:ℝ) else 0) - localCount B k l (listed B l σ) := by
    rw [localCount,route_iff]
    split_ifs <;> norm_num; tauto
  have hpos := av_mono hb hn
  rw [av_const _ hb] at hpos
  rw [abs_of_nonneg hpos]
  refine lt_of_le_of_lt (av_mono hb ?_) hl
  intro σ
  rw [localCount,route_iff]
  split_ifs <;> norm_num; tauto

theorem frac_eq (β : ℝ) (l k : ℕ) : av l β (frac l k) = longProb l β k := by
  have h (σ : G l) : frac l k σ =
      (V l:ℝ)⁻¹ * ∑ x, (if Alive σ x k then (1:ℝ) else 0) := by
    simp only [frac,sum_boole,div_eq_inv_mul]
  rw [funext h,av_mul]
  rw [av_sum l β univ (fun x σ => if Alive σ x k then 1 else 0)]
  simp only [av_alive,sum_const,card_univ,volume_card,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (volume_pos l).ne' _

theorem frac_limit (hb : 0 < β) (hs : Static β) (k : ℕ) :
    ∃ a : ℝ, Tendsto (fun l => av l β (frac l k)) atTop (𝓝 a) := by
  simpa only [frac_eq] using long_limit hb hs k

end FTOD.CD
