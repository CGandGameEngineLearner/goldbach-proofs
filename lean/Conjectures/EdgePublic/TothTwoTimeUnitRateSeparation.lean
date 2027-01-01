import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg

namespace TRsep
open Finset Filter MeasureTheory TothDust Equiv.Perm
open scoped Topology Classical
noncomputable section
variable {d l : ℕ}

lemma mem {σ : Equiv.Perm (X d l)} {x y : X d l} :
    y ∈ cycleSet d l σ x ↔ σ.SameCycle x y := by
  rw [mem_cycleSet_iff_iterate]
  constructor
  · rintro ⟨k,rfl⟩
    rw [← Equiv.Perm.coe_pow]
    exact sameCycle_pow_right.mpr SameCycle.rfl
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    exact ⟨k,by rwa [← Equiv.Perm.coe_pow]⟩

lemma scEq {σ : Equiv.Perm (X d l)} {x y : X d l} (h : σ.SameCycle x y) :
    cycleSet d l σ x = cycleSet d l σ y := by
  ext z
  rw [mem,mem]
  exact ⟨h.symm.trans, h.trans⟩

lemma run {α : Type} [Finite α] {σ : Equiv.Perm α} {P : α → Prop}
    {x y : α} (hx : P x) (hs : ∀ z, P z → P (σ z)) (h : σ.SameCycle x y) : P y := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h;induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply];exact hs _ ih

lemma push {σ : Equiv.Perm (X d l)} {x y : X d l} (hf : σ x = x) (u v : X d l)
    (hu : σ.SameCycle u v) : (Equiv.swap x y * σ).SameCycle u v := by
  let τ := Equiv.swap x y * σ
  have hp : τ x = y := by simp [τ,hf]
  have xy : τ.SameCycle x y := hp ▸ (show τ.SameCycle x (τ x) from
    sameCycle_apply_right.mpr SameCycle.rfl)
  refine run (P:=fun z => τ.SameCycle u z) SameCycle.rfl ?_ hu
  intro z hz
  have hz' := sameCycle_apply_right.mpr hz
  change τ.SameCycle u (Equiv.swap x y (σ z)) at hz'
  by_cases h : σ z = x
  · rw [h,Equiv.swap_apply_left] at hz'
    rw [h]
    exact hz'.trans xy.symm
  by_cases g : σ z = y
  · rw [g,Equiv.swap_apply_right] at hz'
    rw [g]
    exact hz'.trans xy
  rwa [Equiv.swap_apply_of_ne_of_ne h g] at hz'

lemma merged {σ : Equiv.Perm (X d l)} {x y : X d l} (hf : σ x = x) :
    cycleSet d l (Equiv.swap x y * σ) x = insert x (cycleSet d l σ y) := by
  let τ := Equiv.swap x y * σ
  have hp : τ x = y := by simp [τ,hf]
  have xy : τ.SameCycle x y := by
    have h : τ.SameCycle x (τ x) := sameCycle_apply_right.mpr SameCycle.rfl
    rwa [hp] at h
  ext v
  rw [mem,mem_insert,mem]
  constructor
  · refine run (P:=fun z => z = x ∨ σ.SameCycle y z) (Or.inl rfl) ?_
    intro z hz
    by_cases a : σ z = x
    · rw [Equiv.Perm.mul_apply,a,Equiv.swap_apply_left];exact Or.inr SameCycle.rfl
    by_cases b : σ z = y
    · simp [b]
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne a b]
    exact .inr (sameCycle_apply_right.mpr (hz.resolve_left (fun e => a (e ▸ hf))))
  · rintro (rfl|hv)
    · exact SameCycle.rfl
    · exact xy.trans (push hf _ _ hv)

lemma outside {σ : Equiv.Perm (X d l)} {x y : X d l} (hf : σ x = x)
    {u : X d l} (hu : u ∉ insert x (cycleSet d l σ y)) :
    len d l (Equiv.swap x y * σ) u = len d l σ u := by
  rw [len_eq_cycleSet_card,len_eq_cycleSet_card]
  congr 1
  ext z
  rw [mem,mem]
  refine ⟨run (P:=fun v => σ.SameCycle u v) SameCycle.rfl ?_,push hf _ _⟩
  intro v hv
  have h := sameCycle_apply_right.mpr hv
  have a : σ v ≠ x := by
    intro ax
    rw [ax] at h
    exact hu (mem_insert.mpr (.inl (h.eq_of_right hf)))
  have b : σ v ≠ y := by
    intro by'
    rw [by'] at h
    exact hu (mem_insert.mpr (.inr (mem.mpr h.symm)))
  rwa [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne a b]

def wt (σ : Equiv.Perm (X d l)) (j : ℕ) (z : X d l) : ℝ :=
  if j ≤ len d l σ z then (1:ℝ)/len d l σ z else 0

def above (σ : Equiv.Perm (X d l)) (j : ℕ) := ∑ z, wt σ j z

lemma in_cycle (σ : Equiv.Perm (X d l)) (y : X d l) (j : ℕ) :
    ∑ z ∈ cycleSet d l σ y, wt σ j z =
      if j ≤ len d l σ y then (1:ℝ) else 0 := by
  have a : 0 < len d l σ y := (len_spec _ _ _ _).1
  have h := (len_eq_cycleSet_card _ _ σ y).symm
  rw [sum_congr (rfl : cycleSet d l σ y = _) (g:=fun _ => wt σ j y)
      (fun z hz => show wt σ j z = wt σ j y by
        unfold wt
        rw [len_eq_cycleSet_card,←scEq (mem.mp hz),h]),sum_const,h,nsmul_eq_mul]
  unfold wt
  split <;> simp [a.ne']

lemma counts {σ : Equiv.Perm (X d l)} {x y : X d l} (hf : σ x = x)
    (hne : y ≠ x) (j : ℕ) (hj : 1 ≤ j) :
    above (Equiv.swap x y * σ) (j+1) ≤ above σ j ∧
    above σ (j+1) ≤ above (Equiv.swap x y * σ) j := by
  let τ := Equiv.swap x y * σ
  let A := insert x (cycleSet d l σ y)
  have hnot : x ∉ cycleSet d l σ y :=
    fun h => hne ((mem.mp h).eq_of_right hf)
  have one : len d l σ x = 1 := by
    rw [len_eq_cycleSet_card, show cycleSet d l σ x = {x} by
      ext z
      rw [mem,mem_singleton]
      exact ⟨fun h => (h.eq_of_left hf).symm, by rintro rfl; exact SameCycle.rfl⟩,card_singleton]
  have inc : len d l τ x = len d l σ y + 1 := by
    rw [len_eq_cycleSet_card,merged hf,card_insert_of_notMem hnot,len_eq_cycleSet_card]
  have old (k : ℕ) : ∑ z ∈ A, wt σ k z =
      (if k ≤ 1 then (1:ℝ) else 0) + (if k ≤ len d l σ y then (1:ℝ) else 0) := by
    unfold A
    rw [sum_insert hnot,in_cycle];simp [wt,one]
  have new (k : ℕ) : ∑ z ∈ A, wt τ k z =
      if k ≤ len d l σ y + 1 then (1:ℝ) else 0 := by
    unfold A
    rw [← merged hf,in_cycle,inc]
  have both (k : ℕ) : ∑ z ∈ Aᶜ, wt τ k z = ∑ z ∈ Aᶜ, wt σ k z :=
    sum_congr rfl fun z hz => by unfold wt;rw [outside hf (mem_compl.mp hz)]
  have mono : ∑ z ∈ Aᶜ, wt σ (j+1) z ≤ ∑ z ∈ Aᶜ, wt σ j z := by
    apply sum_le_sum;intro z _
    unfold wt;split_ifs <;> first | omega | exact le_rfl | positivity
  change above τ _ ≤ _ ∧ _ ≤ above τ _
  unfold above
  have dec (g : X d l → ℝ) := (sum_add_sum_compl A g).symm
  rw [dec (wt τ (j+1)),dec (wt σ j),dec (wt σ (j+1)),dec (wt τ j),new,new,old,old,both,both]
  constructor <;> refine add_le_add ?_ mono <;> split_ifs <;> first | omega | norm_num

def hdlen (σ : Equiv.Perm (X d l)) (i : ℕ) :=
  ((range (V d l+1)).filter fun j => (i:ℝ) < above σ j).sup id
def rank (σ : Equiv.Perm (X d l)) (m : ℝ) (i : ℕ) :=
  (hdlen σ i : ℝ) / V d l / m

lemma hdlen_le {σ τ : Equiv.Perm (X d l)}
    (h : ∀ j, 1 ≤ j → above τ (j+1) ≤ above σ j) (i : ℕ) :
    hdlen τ i ≤ hdlen σ i + 1 := by
  apply Finset.sup_le
  rintro (_|j) hj
  · exact Nat.zero_le _
  by_cases hjj : j = 0
  · subst j; exact Nat.succ_le_succ (Nat.zero_le _)
  have ⟨a,b⟩ := mem_filter.mp hj
  have k : j ∈ (range (V d l+1)).filter fun j => (i:ℝ) < above σ j :=
    mem_filter.mpr ⟨mem_range.mpr (lt_trans (Nat.lt_succ_self j) (mem_range.mp a)), b.trans_le (h j (by omega))⟩
  exact Nat.succ_le_succ (Finset.le_sup (f:=id) k)

lemma step_small {σ : Equiv.Perm (X d l)} {e : E d l} (hf : σ e.1 = e.1)
    {m : ℝ} (hm : 0 < m) (i : ℕ) :
    |rank (step d l e * σ) m i - rank σ m i| ≤ 1/(m*(V d l:ℝ)) := by
  have hV : 0 < (V d l:ℝ) := by exact_mod_cast V_pos d l
  have a : (hdlen (step d l e * σ) i : ℝ) ≤ hdlen σ i + (1:ℝ) := by
    exact_mod_cast hdlen_le (fun j hj => (counts hf (tip_ne e) j hj).1) i
  have b : (hdlen σ i : ℝ) ≤ hdlen (step d l e * σ) i + (1:ℝ) := by
    exact_mod_cast hdlen_le (fun j hj => (counts hf (tip_ne e) j hj).2) i
  unfold rank
  rw [← sub_div,← sub_div,abs_div,abs_div,abs_of_pos hV,abs_of_pos hm,
    div_div, mul_comm m]
  field_simp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

abbrev avoid (x : X d l) := {e : E d l // e.1 ≠ x ∧ tip e ≠ x}
lemma avoid_card (x : X d l) : d * V d l ≤ Fintype.card (avoid x) + 2*d := by
  let a (i : Fin d) : E d l := (x,i)
  let b (i : Fin d) : E d l :=
    (fun j => x j - (if j = i then 1 else 0),i)
  let S := (univ : Finset (E d l)).filter fun e => e.1 ≠ x ∧ tip e ≠ x
  have sub : univ ⊆ S ∪ (univ.image a ∪ univ.image b) := by
    intro e _
    by_cases h : e.1 = x
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr
        ⟨e.2,mem_univ _,Prod.ext h.symm rfl⟩))
    by_cases g : tip e = x
    · refine mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨e.2,mem_univ _,Prod.ext ?_ rfl⟩))
      funext j
      change x j - _ = e.1 j
      rw [← g];simp [tip]
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,g⟩)
  have cc : Fintype.card (avoid x) = S.card :=
    Fintype.card_subtype _
  rw [cc,← card_E,← card_univ]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (by simp [two_mul]))

def fx (x : X d l) (σ : Equiv.Perm (X d l)) : ℝ := if σ x = x then 1 else 0

lemma iso (x : X d l) {β : ℝ} (hb : 0 < β) :
    Real.exp (-2*(d:ℝ)*β) ≤ avg d l β (fx x) := by
  let A := avoid x
  have card : (d:ℝ) * V d l ≤ Fintype.card A + 2*(d:ℝ) := by exact_mod_cast avoid_card x
  refine le_trans (b:= Real.exp (-(d:ℝ)*V d l*β) * Real.exp ((Fintype.card A:ℝ)*β)) ?_ ?_
  · rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith
  unfold avg
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [Real.exp_eq_exp_ℝ,← (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) (NormedSpace.expSeries_div_summable _)
    (summable_avg_terms d l β (fx x))
  let f : (Fin n → A) → (Fin n → E d l) := fun g i => (g i).val
  have hf : Function.Injective f :=
    fun _ _ he => funext fun i => Subtype.ext (congrFun he i)
  have eq (g : Fin n → A) : fx x (net d l n (f g)) = 1 := by
    have h (L : List (Fin n)) :
        ((L.map (fun i => step d l (f g i))).prod) x = x := by
      induction L with
      | nil => simp
      | cons i L ih =>
        rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih]
        exact Equiv.swap_apply_of_ne_of_ne (g i).property.1.symm (g i).property.2.symm
    exact if_pos (h _)
  have lower : (Fintype.card A:ℝ)^n ≤ ∑ e : Fin n → E d l, fx x (net d l n e) := by
    have q := sum_le_sum_of_subset_of_nonneg (f:=fun e => fx x (net d l n e))
      (subset_univ (univ.image f)) (by intros; unfold fx; split <;> norm_num)
    rw [sum_image hf.injOn] at q
    simpa only [eq,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      mul_one,Nat.cast_pow] using q
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_left lower
    (show 0 ≤ β^n / (n.factorial:ℝ) by positivity) using 1
  ring

lemma const_avg (d l : ℕ) (t a : ℝ) : avg d l t (fun _ => a) = a := by
  simpa [avg_const_one] using avg_const_mul d l t a (fun _ => 1)

abbrev Y := ℕ → ℝ
def pair (d l : ℕ) (β m h : ℝ) (f : Y → Y → ℝ) :=
  avg d l β (fun σ => avg d l (h/((d:ℝ)*V d l)) (fun τ =>
    f (rank σ m) (rank (τ*σ) m)))
def close (m : ℝ) (v : ℕ) (x y : Y) := ∀ i, |y i-x i| ≤ 1/(m*(v:ℝ))

lemma lower {β m h c : ℝ} (hd : 3 ≤ d) (hb : 0 < β) (hm : 0 < m)
    (l : ℕ) (hh : 0 ≤ h) (f : Y → Y → ℝ) (hn : ∀ x y, 0 ≤ f x y)
    (hc : 0 ≤ c) (hu : ∀ x y, close m (V d l) x y → c ≤ f x y) :
    Real.exp (-h)*(1+Real.exp (-2*(d:ℝ)*β)*h)*c ≤ pair d l β m h f := by
  let t := h/((d:ℝ)*V d l)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hv : 0 < (V d l:ℝ) := by exact_mod_cast V_pos _ _
  have ht : 0 ≤ t := by unfold t;positivity
  let a := fun σ : Equiv.Perm (X d l) => Real.exp (-h) *
    (c+t*∑ e : E d l,c*fx e.1 σ)
  have av : Real.exp (-h)*(1+Real.exp (-2*(d:ℝ)*β)*h)*c ≤ avg d l β a := by
    unfold a
    rw [avg_const_mul,avg_add,const_avg,avg_const_mul,avg_sum univ d l β (fun e : E d l => fun σ => c*fx e.1 σ)]
    have hg : ∑ _e : E d l,c*Real.exp (-2*(d:ℝ)*β) ≤
        ∑ e : E d l,avg d l β (fun σ => c*fx e.1 σ) := by
      refine sum_le_sum fun e _ => ?_
      rw [avg_const_mul]
      exact mul_le_mul_of_nonneg_left (iso e.1 hb) hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl c) (mul_le_mul_of_nonneg_left hg ht)) (Real.exp_pos _).le)
    rw [sum_const,card_univ,card_E,nsmul_eq_mul,Nat.cast_mul]
    unfold t
    apply le_of_eq
    field_simp
    <;> ring
  apply le_trans av
  apply avg_mono hb.le
  intro σ
  let g := fun τ => f (rank σ m) (rank (τ*σ) m)
  change a σ ≤ avg d l t g
  unfold a avg
  rw [show -(d:ℝ)*V d l*t = -h by unfold t;field_simp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hsum := (summable_avg_terms d l t g).sum_le_tsum (range 2)
    (by
      intro n _
      refine mul_nonneg (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)) ?_
      exact sum_nonneg fun _ _ => hn _ _)
  refine le_trans ?_ hsum
  rw [sum_range_succ,sum_range_one]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,pow_one,Nat.factorial_one]
  apply add_le_add
  · have e (u : Fin 0 → E d l) : net d l 0 u = 1 := by simp [net]
    simpa only [e,g,one_mul,sum_const,card_univ,Fintype.card_fun,
      Fintype.card_fin,pow_zero,one_smul] using
      (show c ≤ f (rank σ m) (rank σ m) from
        hu _ _ (by intro i;rw [sub_self,abs_zero]; positivity))
  · apply mul_le_mul_of_nonneg_left _ ht
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (E d l))
      (fun e => c*fx e.1 σ)]
    apply sum_le_sum
    intro e _
    change c*fx (e 0).1 σ ≤ g (net d l 1 e)
    rw [show net d l 1 e = step d l (e 0) by simp [net,List.finRange_succ]]
    unfold fx
    split
    next he =>
      rw [mul_one]
      exact hu _ _ (step_small he hm)
    next =>
      rw [mul_zero]
      exact hn _ _

def scale (n : ℕ) (x y : Fin n → ℝ) :=
  max 0 (min 1 (2 - n * ∑ i, |y i-x i|))
def tst (n : ℕ) (x y : Y) := scale n (fun i => x i.val) (fun i => y i.val)
lemma contsc (n : ℕ) : Continuous (Function.uncurry (scale n)) := by
  unfold Function.uncurry scale
  fun_prop
lemma con (n : ℕ) : Continuous (Function.uncurry (tst n)) := by
  unfold Function.uncurry tst scale
  fun_prop
lemma pos (n : ℕ) (x y : Y) : 0 ≤ tst n x y := le_max_left _ _
lemma top (n : ℕ) (x y : Y) : tst n x y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
lemma cap (n : ℕ) (x y : Y) : |tst n x y| ≤ 1 := by
  rw [abs_of_nonneg (pos _ _ _)];exact top _ _ _
lemma hit (n : ℕ) (x : Y) : tst n x x = 1 := by simp [tst,scale]
lemma lim (x y : Y) : Tendsto (fun n => tst n x y) atTop
    (𝓝 (if x=y then (1:ℝ) else 0)) := by
  apply tendsto_nhds_of_eventually_eq
  by_cases h : x = y
  · subst y; simp [hit]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hp : 0 < |y i-x i| := abs_pos.mpr (sub_ne_zero.mpr hi.symm)
  obtain ⟨m,hm⟩ := exists_nat_gt (2/|y i-x i|)
  filter_upwards [eventually_ge_atTop (max m (i+1))] with n hn
  have hs : |y i-x i| ≤ ∑ j : Fin n, |y j.val-x j.val| :=
    single_le_sum (f:=fun j : Fin n => |y j.val-x j.val|)
      (fun j _ => abs_nonneg _) (mem_univ (⟨i,by omega⟩ : Fin n))
  have he := (div_lt_iff₀ hp).mp (hm.trans_le
    (show (m:ℝ) ≤ n by exact_mod_cast (show m ≤ n by omega)))
  rw [if_neg h]
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr
    (he.le.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)))))

lemma pair_ge {β m h : ℝ} (hd : 3 ≤ d) (hb : 0 < β) (hm : 0 < m)
    (hh : 0 ≤ h) (n : ℕ) :
    ∀ᶠ l in atTop, Real.exp (-h)*(1+Real.exp (-2*(d:ℝ)*β)*h) ≤ pair d l β m h (tst n) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((n:ℝ)*n/m)
  filter_upwards [eventually_ge_atTop M] with l hl
  have hv : M ≤ V d l := by
    exact le_trans (show M ≤ l+3 by omega) (Nat.le_self_pow (by omega) _)
  have hv' : 0 < (V d l:ℝ) := by exact_mod_cast V_pos d l
  have hn : (n:ℝ)*n ≤ m * V d l := by
    rw [mul_comm m]
    exact (div_le_iff₀ hm).mp (hM.le.trans (Nat.cast_le.mpr hv))
  rw [← mul_one (Real.exp _ * _)]
  refine lower hd hb hm l hh (tst n) (pos n) zero_le_one ?_
  intro x y hxy
  have q : ∑ i : Fin n, |y i.val-x i.val| ≤ (n:ℝ)*(1/(m*(V d l:ℝ))) := by
    simpa using sum_le_sum (s:=(univ : Finset (Fin n))) (fun i _ => hxy i.val)
  have u := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n (α:=ℝ))
  rw [← mul_assoc,← mul_div_assoc,mul_one] at u
  have hvv := u.trans ((div_le_one (by positivity : 0 < m*(V d l:ℝ))).mpr hn)
  exact le_max_of_le_right (le_min (le_refl _) (by linarith))

lemma diag_bound {β m h : ℝ} (hd : 3 ≤ d) (hb : 0 < β) (hm : 0 < m)
    (hh : 0 < h) (L : ℕ → ℕ) (hL : Tendsto L atTop atTop)
    (ρ : Measure (Y × Y)) [IsProbabilityMeasure ρ]
    (hbnd : ∀ f : Y → Y → ℝ, Continuous (Function.uncurry f) ∧ (∀ x y, |f x y| ≤ 1) →
      Tendsto (fun k => pair d (L k) β m h f) atTop (𝓝 (∫ x, f x.1 x.2 ∂ρ))) :
    Real.exp (-h)*(1+Real.exp (-2*(d:ℝ)*β)*h) ≤ (ρ {x | x.1=x.2}).toReal := by
  have hset : MeasurableSet {x : Y × Y | x.1=x.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [← Measure.real,← integral_indicator_one hset]
  apply ge_of_tendsto (f:=fun n => ∫ x, tst n x.1 x.2 ∂ρ) (x:=atTop)
  · apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => (con n).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact cap _ _ _
    · exact Eventually.of_forall fun x => by
        simpa [Set.indicator,ite_apply] using lim x.1 x.2
  · exact Eventually.of_forall fun n => ge_of_tendsto (hbnd _ ⟨con n,cap n⟩)
      (hL.eventually (pair_ge hd hb hm hh.le n))

def ok (x : Y) := (∀ i, 0 ≤ x i) ∧ ∀ n, ∑ i ∈ range n, x i ≤ 1
variable {x y : Y}

lemma ok.summ (hx : ok x) : Summable x := summable_of_sum_range_le hx.1 hx.2
lemma ok.tsum (hx : ok x) : ∑' i, x i ≤ 1 := Real.tsum_le_of_sum_range_le hx.1 hx.2
lemma ok.fin (hx : ok x) (s : Finset ℕ) : ∑ i ∈ s,x i ≤ 1 :=
  (hx.summ.sum_le_tsum s (fun i _ => hx.1 i)).trans hx.tsum
lemma ok.le (hx : ok x) (i : ℕ) : x i ≤ 1 := by simpa using hx.fin {i}

def vals (x : Y) (n : ℕ) := {t : ℝ | 0 < t ∧
  ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
def order (x : Y) (n : ℕ) := sSup (vals x n)

lemma onn (x : Y) (n : ℕ) : 0 ≤ order x n :=
  Real.sSup_nonneg (fun _ h => h.1.le)
lemma bound (hx : BddAbove (Set.range x)) (n : ℕ) : BddAbove (vals x n) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a, fun _ ⟨_,e,_,he⟩ => (he 0).trans (ha (Set.mem_range_self (e 0)))⟩
lemma exists_high {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (lt : b < order x n) :
    ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, b < x (e i) := by
  by_contra! f
  apply lt.not_ge
  refine Real.sSup_le ?_ hb
  rintro t ⟨_,e,hj,he⟩
  obtain ⟨i,hi⟩ := f e hj
  exact (he i).trans hi

lemma cover_sort (hx : ok x) (n : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ S : Finset ℕ, S.card ≤ n ∧ ∑ i ∈ range n, order x i ≤ (∑ i ∈ S, x i) + a := by
  induction n generalizing a with
  | zero => exact ⟨∅,by simp,by simpa using ha.le⟩
  | succ n ih =>
    obtain ⟨S,hs,h⟩ := ih (a/2) (by positivity)
    rw [sum_range_succ]
    by_cases b : order x n ≤ a/2
    · exact ⟨S,by omega,by linarith⟩
    obtain ⟨e,hj,he⟩ := exists_high (show 0 ≤ order x n-a/2 by linarith)
      (show order x n-a/2 < order x n by linarith)
    have out : ∃ i,e i ∉ S := by
      by_contra! h'
      have hcard := card_le_card_of_injOn (s:=univ) (t:=S) e
        (fun i _ => h' i) hj.injOn
      rw [card_univ,Fintype.card_fin] at hcard
      omega
    obtain ⟨i,hi⟩ := out
    refine ⟨insert (e i) S,by rw [card_insert_of_notMem hi];omega,?_⟩
    rw [sum_insert hi];linarith [he i]

lemma ok.order (hx : ok x) : ok (TRsep.order x) := by
  refine ⟨onn x,fun n => le_of_forall_pos_le_add (fun a ha => ?_)⟩
  obtain ⟨S,_,h⟩ := cover_sort hx n a ha
  exact h.trans (add_le_add_left (hx.fin S) _)

def spl (x : Y) (i : ℕ) (t : ℝ) : Y :=
  fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)
def mrg (x : Y) (i j : ℕ) : Y :=
  fun k => if k = i then x i+x j else if k = j then 0 else x k
lemma ok.spl (hx : ok x) (i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ok (TRsep.spl x i t) := by
  have hnn (k) : 0 ≤ TRsep.spl x i t k := by
    unfold TRsep.spl
    split_ifs
    · exact mul_nonneg ht.1 (hx.1 _)
    · exact mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 _)
    · exact hx.1 _
  refine ⟨hnn,fun n => ?_⟩
  let b := n+i+1
  refine le_trans (b:=∑ k ∈ range (b+1),TRsep.spl x i t k)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by unfold b;omega)) (fun k _ _ => hnn k)) ?_
  rw [sum_range_succ']
  have hi : i ∈ range b := mem_range.mpr (by unfold b;omega)
  rw [← add_sum_erase _ _ hi]
  have eq : ∑ k ∈ (range b).erase i,TRsep.spl x i t (k+1) =
      ∑ k ∈ (range b).erase i,x k :=
    sum_congr rfl (fun k hk => by simp [TRsep.spl,(mem_erase.mp hk).1])
  rw [eq]
  have hb := hx.2 b
  rw [← add_sum_erase _ _ hi] at hb
  simp [TRsep.spl]
  linarith

lemma ok.mrg (hx : ok x) {i j : ℕ} (ij : i ≠ j) :
    ok (TRsep.mrg x i j) := by
  have hnn (k) : 0 ≤ TRsep.mrg x i j k := by
    unfold TRsep.mrg
    split_ifs
    · exact add_nonneg (hx.1 _) (hx.1 _)
    · exact le_rfl
    · exact hx.1 _
  refine ⟨hnn,fun n => ?_⟩
  let b := n+i+j+1
  refine le_trans (b:=∑ k ∈ range b,TRsep.mrg x i j k)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by unfold b;omega)) (fun k _ _ => hnn k)) ?_
  have hi : i ∈ range b := mem_range.mpr (by unfold b;omega)
  have hj : j ∈ (range b).erase i := mem_erase.mpr ⟨ij.symm,mem_range.mpr (by unfold b;omega)⟩
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj]
  have eq : ∑ k ∈ ((range b).erase i).erase j,TRsep.mrg x i j k =
      ∑ k ∈ ((range b).erase i).erase j,x k := by
    apply sum_congr rfl; intro k hk
    simp [TRsep.mrg,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
  rw [eq]
  have hb := hx.2 b
  rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ hj] at hb
  simp [TRsep.mrg,ij.symm]
  linarith

lemma cutoff (hx : ok x) (hm : Antitone x) (i : ℕ) (hp : 0 < x i) :
    ∃ n, i < n ∧ x n < x i ∧ x i ≤ x (n-1) := by
  have hev := hx.summ.tendsto_atTop_zero.eventually (gt_mem_nhds hp)
  have h : ∃ n, x n < x i := hev.exists
  let n := Nat.find h
  have hlt : x n < x i := Nat.find_spec h
  have hi : i < n := lt_of_not_ge fun he => hlt.not_ge (hm he)
  exact ⟨n,hi,hlt,le_of_not_gt (Nat.find_min h (show n-1 < n by omega))⟩

lemma displaced {n i : ℕ} (hi : i < n) {b : ℝ} (hb : 0 ≤ b) (hl : b < x (n-1))
    (g : ℕ → ℕ) (hg : ∀ j, b < y j → g j ≠ i ∧ g j < n)
    (hj : ∀ j k, b < y j → b < y k → g j = g k → j = k) :
    x ≠ order y := by
  intro h
  rw [h] at hl
  obtain ⟨e,he,hs⟩ := exists_high hb hl
  have c := card_le_card_of_injOn (s:=univ) (t:=(range n).erase i) (g ∘ e)
    (fun j _ => mem_erase.mpr ⟨(hg _ (hs j)).1,mem_range.mpr (hg _ (hs j)).2⟩)
    (fun j _ k _ eq => he (hj _ _ (hs j) (hs k) eq))
  rw [card_erase_of_mem (mem_range.mpr hi),card_range,card_univ,Fintype.card_fin] at c
  omega

lemma spl_diff (hx : ok x) (hm : Antitone x) (hp : ∀ i, 0 < x i)
    (i : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : x ≠ order (spl x i t) := by
  obtain ⟨n,hi,hn,hl⟩ := cutoff hx hm i (hp i)
  let b := max (x n) (max (t*x i) ((1-t)*x i))
  have b0 : 0 ≤ b := le_max_of_le_left (hx.1 n)
  have lt : b < x (n-1) := lt_of_lt_of_le
    (max_lt hn (max_lt (mul_lt_of_lt_one_left (hp _) ht.2)
      (mul_lt_of_lt_one_left (hp _) (sub_lt_self _ ht.1)))) hl
  have pick (k : ℕ) (hk : b < spl x i t k) : 0 < k ∧ k-1 ≠ i ∧ k-1 < n := by
    unfold spl at hk
    split_ifs at hk with h a
    · exact False.elim (hk.not_ge (le_max_of_le_right (le_max_left _ _)))
    · exact False.elim (hk.not_ge (le_max_of_le_right (le_max_right _ _)))
    · exact ⟨by omega,a,lt_of_not_ge fun h => hk.not_ge
        (le_max_of_le_left (hm h))⟩
  refine displaced hi b0 lt (fun k => k-1) (fun k hk => (pick k hk).2) ?_
  intro j k hj hk eq
  have := (pick j hj).1
  have := (pick k hk).1
  omega

lemma mrg_diff (hx : ok x) (hm : Antitone x) (hp : ∀ i, 0 < x i)
    {i j : ℕ} (h : i ≠ j) : x ≠ order (mrg x i j) := by
  obtain ⟨n,hn,hn',hl⟩ := cutoff hx hm (max i j) (hp _)
  refine displaced (show j < n by omega) (hx.1 n) (hn'.trans_le hl) id ?_
    (fun _ _ _ _ eq => eq)
  intro k hk
  change k ≠ j ∧ k < n
  unfold mrg at hk
  split_ifs at hk with g q
  · omega
  · exact False.elim (hk.not_ge (hx.1 n))
  · exact ⟨q,lt_of_not_ge fun a => hk.not_ge (hm a)⟩

def jump (f : Y → ℝ) (x : Y) (i j : ℕ) :=
  if i = j then ∫ t in (0:ℝ)..1, f (order (spl x i t)) else f (order (mrg x i j))
def K (f : Y → ℝ) (x : Y) :=
  ∑' i, ∑' j, x i*x j*jump f x i j

variable {Ω : Type} [MeasurableSpace Ω] {P : Ω → Y}

lemma meas_sort (hm : Measurable P) (hb : ∀ a, BddAbove (Set.range (P a))) :
    Measurable fun a => order (P a) := by
  refine measurable_pi_iff.mpr (fun n => measurable_of_Ioi fun b => ?_)
  change MeasurableSet {a : Ω | b < order (P a) n}
  by_cases h : 0 ≤ b
  · have eq : {a : Ω | b < order (P a) n} =
        ⋃ e : Fin (n+1) ↪ ℕ, ⋂ j, {a : Ω | b < P a (e j)} := by
      ext a
      simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter]
      constructor
      · intro ha
        obtain ⟨e,he,hh⟩ := exists_high h ha
        exact ⟨⟨e,he⟩,hh⟩
      · rintro ⟨e,he⟩
        obtain ⟨j,_,hj⟩ := exists_min_image univ (fun k => P a (e k)) univ_nonempty
        exact (he j).trans_le (le_csSup (bound (hb a) n)
          ⟨h.trans_lt (he j),e,e.injective,fun k => hj k (mem_univ _)⟩)
    rw [eq]
    haveI : Countable (Fin (n+1) ↪ ℕ) := Function.Injective.countable
      (f:=fun e : Fin (n+1) ↪ ℕ => (e : Fin (n+1) → ℕ))
      (fun e g h => Function.Embedding.ext (congrFun h))
    exact MeasurableSet.iUnion fun e => MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const ((measurable_pi_iff.mp hm) (e j))
  · rw [show {a : Ω | b < order (P a) n} = Set.univ from
        Set.eq_univ_of_forall (fun a => (lt_of_not_ge h).trans_le (onn (P a) n))]
    exact MeasurableSet.univ

lemma meas_spl (hm : Measurable P) (ho : ∀ a, ok (P a))
    {t : Ω → ℝ} (ht : Measurable t) (i : ℕ) :
    Measurable fun a => order (spl (P a) i (t a)) := by
  apply meas_sort
  · refine measurable_pi_iff.mpr (fun j => ?_)
    simp only [spl];split_ifs
    · exact ht.mul (measurable_pi_iff.mp hm _)
    · exact (measurable_const.sub ht).mul (measurable_pi_iff.mp hm _)
    · exact measurable_pi_iff.mp hm _
  · intro a
    refine ⟨max (t a*P a i) (max ((1-t a)*P a i) 1),?_⟩
    rintro _ ⟨j,rfl⟩
    unfold spl;split_ifs
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_of_le_right ((ho a).le _))

lemma meas_tst {Q : Ω → Y} (n : ℕ) (hp : Measurable P) (hq : Measurable Q) :
    Measurable fun a => tst n (P a) (Q a) := by
  unfold tst scale
  fun_prop
set_option maxHeartbeats 340000 in
lemma measK (hm : Measurable P) (ho : ∀ a, ok (P a)) (n : ℕ) :
    Measurable fun a => K (tst n (P a)) (P a) := by
  unfold K
  refine Measurable.tsum fun i => Measurable.tsum fun j =>
    ((measurable_pi_iff.mp hm i).mul (measurable_pi_iff.mp hm j)).mul ?_
  by_cases e : i = j
  · simp only [jump,e,ite_true,intervalIntegral.integral_of_le zero_le_one]
    have q : Measurable fun a : Ω × ℝ =>
        tst n (P a.1) (order (spl (P a.1) j a.2)) :=
      meas_tst (P:=fun a : Ω × ℝ => P a.1) (Q:=fun a => order (spl (P a.1) j a.2))
        n (hm.comp measurable_fst)
        (meas_spl (P:=fun a : Ω × ℝ => P a.1) (t:=Prod.snd)
          (hm.comp measurable_fst) (fun a => ho a.1) measurable_snd j)
    exact (q.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict
      (Set.Ioc (0:ℝ) 1))).measurable
  · simp only [jump,if_neg e]
    refine meas_tst n hm (meas_sort (P:=fun a => mrg (P a) i j) ?_ ?_)
    · refine measurable_pi_iff.mpr (fun k => ?_)
      simp only [mrg];split_ifs
      · exact (measurable_pi_iff.mp hm _).add (measurable_pi_iff.mp hm _)
      · exact measurable_const
      · exact measurable_pi_iff.mp hm _
    · intro a
      exact ⟨1,by rintro _ ⟨k,rfl⟩;exact ((ho a).mrg e).le k⟩

def safe (f : Y → ℝ) := ∀ x, ok x → 0 ≤ f x ∧ f x ≤ 1
variable {f : Y → ℝ}
lemma js (hf : safe f) (hx : ok x) (i j : ℕ) :
    0 ≤ jump f x i j ∧ jump f x i j ≤ 1 := by
  unfold jump
  split
  next =>
    rw [intervalIntegral.integral_of_le zero_le_one]
    have h : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 1),
        0 ≤ f (order (spl x i t)) ∧ f (order (spl x i t)) ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hf _ (hx.spl i t ⟨ht.1.le,ht.2⟩).order
    refine ⟨integral_nonneg_of_ae (h.mono fun _ h => h.1),?_⟩
    have a := integral_mono_of_nonneg (h.mono fun _ h => h.1)
      (integrable_const (1:ℝ)) (h.mono fun _ h => h.2)
    simpa only [setIntegral_const, Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,
      smul_eq_mul,mul_one] using a
  next h => exact hf _ (hx.mrg h).order

lemma mass_avg {u : ℕ → ℝ} (hx : ok x) (h : ∀ j, 0 ≤ u j ∧ u j ≤ 1) :
    0 ≤ ∑' j,x j*u j ∧ ∑' j,x j*u j ≤ 1 := by
  have hn : ∀ j, 0 ≤ x j*u j := fun j => mul_nonneg (hx.1 _) (h j).1
  exact ⟨tsum_nonneg hn,Real.tsum_le_of_sum_range_le hn (fun n =>
    (sum_le_sum (fun j _ => mul_le_of_le_one_right (hx.1 _) (h j).2)).trans (hx.2 n))⟩

lemma kernel_eq (f : Y → ℝ) (x : Y) :
    K f x = ∑' i, x i * ∑' j,x j * jump f x i j := by
  apply tsum_congr;intro i
  rw [← tsum_mul_left]
  exact tsum_congr (fun j => mul_assoc _ _ _)
lemma safe.K (hf : safe f) : safe (TRsep.K f) := by
  intro x hx
  rw [kernel_eq]
  exact mass_avg hx (fun i => mass_avg hx (js hf hx i))

lemma safe.iter (hf : safe f) (n : ℕ) : safe (TRsep.K^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply'];exact ih.K

lemma tf (n : ℕ) (x : Y) : safe (tst n x) :=
  fun y _ => ⟨pos n x y,top n x y⟩
def same (x y : Y) : ℝ := if x=y then 1 else 0
lemma sf (x : Y) : safe (same x) := by intro y _;unfold same;split <;> norm_num

lemma sameK (hx : ok x) (hm : Antitone x) (hp : ∀ i, 0 < x i) :
    K (same x) x = 0 := by
  have j0 (i j : ℕ) : jump (same x) x i j = 0 := by
    unfold jump
    split
    next =>
      rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact if_neg (spl_diff hx hm hp i ht)
    next h => exact if_neg (mrg_diff hx hm hp h)
  simp [K,j0]

lemma convJ (hx : ok x) (hm : Antitone x) (hp : ∀ i, 0 < x i) (i j : ℕ) :
    Tendsto (fun n => jump (tst n x) x i j) atTop (𝓝 0) := by
  by_cases e : i=j
  · simp only [jump,if_pos e,intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set (Ioo_ae_eq_Ioc (μ:=volume) (a:=(0:ℝ)) (b:=1)).symm]
    have q (n : ℕ) : Measurable fun t : ℝ => tst n x (order (spl x i t)) :=
      meas_tst (P:=fun _ : ℝ => x) (Q:=fun t => order (spl x i t)) n measurable_const
        (meas_spl (P:=fun _ : ℝ => x) (t:=id) measurable_const (fun _ => hx) measurable_id i)
    have r := tendsto_integral_of_dominated_convergence
      (μ:=volume.restrict (Set.Ioo (0:ℝ) 1))
      (F:=fun n t => tst n x (order (spl x i t))) (f:=fun _ => (0:ℝ))
      (fun _ => (1:ℝ)) (fun n => (q n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun t => by rw [Real.norm_eq_abs];exact cap _ _ _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa [spl_diff hx hm hp i ht] using lim x (order (spl x i t)))
    simpa only [integral_zero] using r
  · simpa [jump,e,mrg_diff hx hm hp e] using lim x (order (mrg x i j))

lemma mass_lim (hx : ok x) (u : ℕ → ℕ → ℝ) (hu : ∀ n j, 0 ≤ u n j ∧ u n j ≤ 1)
    (hl : ∀ j,Tendsto (fun n => u n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j,x j*u n j) atTop (𝓝 0) := by
  have v := tendsto_tsum_of_dominated_convergence
    (f:=fun n j => x j*u n j) (g:=fun _ => (0:ℝ)) (𝓕:=atTop) hx.summ
    (fun j => by simpa using (hl j).const_mul (x j))
    (Eventually.of_forall fun n j => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hx.1 j) (hu n j).1)]
      exact mul_le_of_le_one_right (hx.1 j) (hu n j).2)
  simpa only [tsum_zero] using v

lemma convK (hx : ok x) (hm : Antitone x) (hp : ∀ i, 0 < x i) :
    Tendsto (fun n => K (tst n x) x) atTop (𝓝 0) := by
  simp_rw [kernel_eq]
  refine mass_lim hx (fun n i => ∑' j,x j * jump (tst n x) x i j)
    (fun n i => mass_avg hx (js (tf _ _) hx i)) ?_
  exact fun i => mass_lim hx (fun n j => jump (tst n x) x i j)
    (fun n j => js (tf _ _) hx i j) (convJ hx hm hp i)

def poi (h : ℝ) (f : Y → ℝ) (x : Y) :=
  Real.exp (-h) * ∑' n : ℕ,h^n/(n.factorial:ℝ) * (K^[n] f) x
lemma poisson {h : ℝ} (hh : 0 < h) (hf : safe f) (hx : ok x) :
    0 ≤ poi h f x ∧ poi h f x ≤ 1-h*Real.exp (-h) + h*Real.exp (-h)*K f x := by
  let F : ℕ → ℝ := fun n => h^n/(n.factorial:ℝ) * (K^[n] f) x
  let a := h * (1-K f x)
  let G : ℕ → ℝ := fun n => if n = 1 then a else 0
  have hF (n) : 0 ≤ F n := mul_nonneg (by positivity) ((hf.iter n) _ hx).1
  have hle (n) : F n ≤ h^n / (n.factorial:ℝ) :=
    mul_le_of_le_one_right (by positivity) ((hf.iter n) _ hx).2
  have hf' : Summable F :=
    Summable.of_nonneg_of_le hF hle (NormedSpace.expSeries_div_summable h)
  have hg' : Summable G := summable_of_ne_finset_zero (s:={1})
    (fun n hn => if_neg (by simpa using hn))
  have hall : (∑' n, F n)+a ≤ Real.exp h := by
    have hg : (∑' n, G n) = a := by
      rw [tsum_eq_single 1 (fun n hn => if_neg hn)]
      simp [G]
    rw [← hg,← hf'.tsum_add hg',Real.exp_eq_exp_ℝ,
      ← (NormedSpace.expSeries_div_hasSum_exp h).tsum_eq]
    apply (hf'.add hg').tsum_le_tsum _ (NormedSpace.expSeries_div_summable h)
    intro n
    by_cases ne : n=1
    · subst n
      simp [F,G,a]; linarith
    · simpa only [G,if_neg ne,add_zero] using hle n
  refine ⟨mul_nonneg (Real.exp_pos _).le (tsum_nonneg hF),?_⟩
  have hmul := mul_le_mul_of_nonneg_left hall (Real.exp_pos (-h)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hmul
  change Real.exp (-h) * (∑' n, F n) ≤ _
  unfold a at hmul
  linarith only [hmul]

def ideal (ν : Measure Ω) (P : Ω → Y) (h : ℝ) (f : Y → Y → ℝ) :=
  ∫ w,poi h (f (P w)) (P w) ∂ν

lemma ideal_le (ν : Measure Ω) [IsProbabilityMeasure ν] (ho : ∀ w,ok (P w))
    {h : ℝ} (hh : 0 < h) (f : Y → Y → ℝ) (hf : ∀ x,safe (f x))
    (hi : Integrable (fun w => K (f (P w)) (P w)) ν) :
    ideal ν P h f ≤ 1-h*Real.exp (-h) + h*Real.exp (-h)*(∫ w,K (f (P w)) (P w) ∂ν) := by
  have a := integrable_const (μ:=ν) (1-h*Real.exp (-h))
  have b := hi.const_mul (h*Real.exp (-h))
  have h0 : ∀ w, 0 ≤ poi h (f (P w)) (P w) := fun w => (poisson hh (hf _) (ho w)).1
  have hl := integral_mono_of_nonneg (μ:=ν)
    (f:=fun w => poi h (f (P w)) (P w))
    (Eventually.of_forall h0) (a.add b)
    (Eventually.of_forall fun w => (poisson hh (hf _) (ho w)).2)
  simp only [Pi.add_apply] at hl
  rw [integral_add a b,integral_const,integral_const_mul] at hl
  simpa [ideal] using hl

lemma separation {q h : ℝ} (hq : 0 < q) (hh : 0 < h)
    (hs : h < min q 1) : Real.exp (-h)*(1+q*h) > 1-h*Real.exp (-h) := by
  have e := Real.exp_bound' hh.le (le_of_lt (lt_min_iff.mp hs).2) (n:=2) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at e
  have a : Real.exp h < (1+q*h)+h := by
    nlinarith only [e,mul_lt_mul_of_pos_right (lt_min_iff.mp hs).1 hh,sq_pos_of_pos hh]
  have b := mul_lt_mul_of_pos_left a (Real.exp_pos (-h))
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at b
  linarith

lemma stick {u : Y} (h : ∀ i, 0 < u i ∧ u i < 1) (e : Equiv.Perm ℕ)
    (eq : ∀ i, x i = u (e i) * ∏ j ∈ range (e i),(1-u j)) :
    ok x ∧ (∀ i,0 < x i) := by
  let y := fun i => u i * ∏ j ∈ range i,(1-u j)
  have hprod (n : ℕ) : 0 < ∏ j ∈ range n,(1-u j) :=
    prod_pos (fun j _ => sub_pos.mpr (h j).2)
  have hp (i) : 0 < y i := mul_pos (h _).1 (hprod _)
  have hy : ok y := by
    refine ⟨fun i => (hp i).le,fun n => ?_⟩
    have he : (∑ i ∈ range n, y i) + ∏ j ∈ range n,(1-u j) = 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,prod_range_succ]
        unfold y at *
        linarith
    linarith [hprod n]
  have hxe : x = y ∘ e := funext eq
  rw [hxe]
  exact ⟨⟨fun i => (hp (e i)).le,fun n => by
    simpa only [sum_image e.injective.injOn,Function.comp_apply] using hy.fin ((range n).image e)⟩,
    fun i => hp (e i)⟩

lemma win (ν : Measure Ω) [IsProbabilityMeasure ν] (hP : Measurable P)
    (ho : ∀ a,ok (P a)) (ha : ∀ a, Antitone (P a)) (hp : ∀ a i,0 < P a i)
    {h C : ℝ} (hh : 0 < h) (hg : 1-h*Real.exp (-h) < C) :
    ideal ν P h same ≤ 1-h*Real.exp (-h) ∧ ∃ n,ideal ν P h (tst n) < C := by
  constructor
  · have e : (fun a => K (same (P a)) (P a)) = (fun _ => (0:ℝ)) :=
      funext fun a => sameK (ho a) (ha a) (hp a)
    have r := ideal_le ν ho hh same sf (by rw [e];exact integrable_const _)
    rw [e,integral_zero,mul_zero,add_zero] at r
    exact r
  · have m (n : ℕ) := (measK hP ho n).aestronglyMeasurable (μ:=ν)
    have b (n : ℕ) : ∀ᵐ a ∂ν, ‖K (tst n (P a)) (P a)‖ ≤ (1:ℝ) := by
      refine Eventually.of_forall fun a => ?_
      have ht := (tf n (P a)).K _ (ho a)
      rw [Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2
    have hc := tendsto_integral_of_dominated_convergence
      (F:=fun n a => K (tst n (P a)) (P a)) (f:=fun _ => (0:ℝ))
      (fun _ => (1:ℝ)) m (integrable_const _) b
      (Eventually.of_forall fun a => convK (ho a) (ha a) (hp a))
    have ht := (hc.const_mul (h*Real.exp (-h))).const_add (1-h*Real.exp (-h))
    rw [integral_zero,mul_zero,add_zero] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hg)).exists
    exact ⟨n,(ideal_le ν ho hh (tst n) (tf n)
      ((integrable_const (1:ℝ)).mono' (m n) (b n))).trans_lt hn⟩

end
end TRsep
open TRsep
set_option maxHeartbeats 8200000 in

theorem Conjectures.EdgePublic.TothTwoTimeUnitRateSeparation : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d →
let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (β m : ℝ), 0 < β → 0 < m →
let q := Real.exp (-2*(d:ℝ)*β)
(∀ (l : ℕ) (h : ℝ), 0 ≤ h →
 let δ := h/((d:ℝ)*V l)
 Real.exp (-h)*(1+q*h) ≤
 avg l β (fun σ => avg l δ (fun τ =>
  if (∀ i : ℕ, |ranks l (τ*σ) i/m-ranks l σ i/m| ≤ 1/(m*(V l:ℝ)))
  then (1:ℝ) else 0))) ∧

let Y := ℕ → ℝ
let pair := fun (l : ℕ) (h : ℝ) (f : Y → Y → ℝ) =>
 avg l β (fun σ => avg l (h/((d:ℝ)*V l)) (fun τ =>
 f (fun i => ranks l σ i/m) (fun i => ranks l (τ*σ) i/m)))
let test := fun (f : Y → Y → ℝ) => Continuous (Function.uncurry f) ∧ ∀ x y, |f x y| ≤ 1
(∀ (h : ℝ), 0 < h → ∀ (L : ℕ → ℕ), Filter.Tendsto L Filter.atTop Filter.atTop →
 ∀ (ρ : MeasureTheory.Measure (Y × Y)) [MeasureTheory.IsProbabilityMeasure ρ],
 (∀ f, test f → Filter.Tendsto (fun k => pair (L k) h f) Filter.atTop
   (nhds (∫ x, f x.1 x.2 ∂ρ))) →
 Real.exp (-h)*(1+q*h) ≤ (ρ {x | x.1 = x.2}).toReal) ∧
∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}


let kernel := fun (f : Y → ℝ) (x : Y) =>
 ∑' i : ℕ, ∑' j : ℕ, x i*x j*(if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k)))
let ideal := fun (h : ℝ) (f : Y → Y → ℝ) =>
 ∫ θ, Real.exp (-h) * ∑' n : ℕ, h^n/(n.factorial:ℝ) *
   (kernel^[n] (f (P θ))) (P θ) ∂ν
∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
 Real.exp (-h)*(1+q*h) > 1-h*Real.exp (-h) ∧
 ideal h (fun x y => if x = y then 1 else 0) ≤ 1-h*Real.exp (-h) ∧
 ∃ (r : ℕ) (F : (Fin r → ℝ) → (Fin r → ℝ) → ℝ) (ε : ℝ),
  Continuous (Function.uncurry F) ∧ (∀ x y, |F x y| ≤ 1) ∧ 0 < ε ∧
  let f := fun (x y : Y) => F (fun i => x i.val) (fun i => y i.val)
  ∀ᶠ l in Filter.atTop, ideal h f + ε ≤ pair l h f)) := by
  classical
  intro d hd X E V step net avg len above ranks β m hb hm q
  constructor
  · intro l h hh t
    have H := TRsep.lower hd hb hm l hh (fun x y =>
      if TRsep.close m (TothDust.V d l) x y then (1:ℝ) else 0)
      (by intros;split <;> norm_num) zero_le_one
      (by intro x y h;rw [if_pos h])
    rw [mul_one] at H
    exact H
  intro Y pair test
  constructor
  · intro h hh L hL ρ iρ htest
    exact TRsep.diag_bound hd hb hm hh L hL ρ htest
  intro Θ ms ν ip U P hU hP hu hdist hr Y' sort kernel ideal
  have ho (a : Θ) : TRsep.ok (P a) ∧ ∀ i, 0 < P a i := by
    obtain ⟨e,he⟩ := (hr a).2
    exact TRsep.stick (hu a) e he
  have hq : 0 < q := Real.exp_pos _
  refine ⟨min q 1,lt_min hq zero_lt_one,?_⟩
  intro h hh sh
  have gap := TRsep.separation hq hh sh
  obtain ⟨a,n,hn⟩ := TRsep.win ν hP (fun a => (ho a).1) (fun a => (hr a).1)
    (fun a => (ho a).2) hh gap
  refine ⟨gap,a,n,TRsep.scale n,_,TRsep.contsc n,?_,sub_pos.mpr hn,?_⟩
  · intro x y
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  · filter_upwards [TRsep.pair_ge hd hb hm hh.le n] with l hl
    change TRsep.ideal ν P h (tst n) + (_ - TRsep.ideal ν P h (tst n)) ≤ _
    rw [add_sub_cancel]
    exact hl
