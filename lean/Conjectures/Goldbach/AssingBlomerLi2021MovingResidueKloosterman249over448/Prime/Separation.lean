import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Diagonal
-- SPDX-License-Identifier: Apache-2.0

/-! ### SepTensor -/

/-! Finite sums of products with a shared real parameter.
The parameter will be the determinant of a frame. -/

noncomputable section
namespace MovingPlane.Sep
open MeasureTheory Set
open scoped Classical

abbrev Place := ℕ × ℝ × ℝ
abbrev Key := Place × ℝ
abbrev Site := Place × Place × ℝ
abbrev Test := Site → ℂ

def proj (i : Bool) (x : Site) : Key :=
  (if i then x.2.1 else x.1, x.2.2)

lemma proj_meas (i : Bool) : Measurable (proj i) := by
  unfold proj; cases i <;> simp <;> fun_prop

def pair (f g : Key → ℂ) (x : Site) := f (proj false x) * g (proj true x)

structure Factor (s : Set Site) (i : Bool) (f : Key → ℂ) (A : ℝ) : Prop where
  meas : Measurable f
  nn : 0 ≤ A
  bound : ∀ x ∈ s, ‖f (proj i x)‖ ≤ A

inductive Tensor (s : Set Site) : Test → ℝ → Prop
  | pure {f g : Key → ℂ} {A B : ℝ} :
      Factor s false f A → Factor s true g B → Tensor s (pair f g) (A*B)
  | add {f g : Test} {A B : ℝ} : Tensor s f A → Tensor s g B → Tensor s (f+g) (A+B)
  | mono {f : Test} {A B : ℝ} : Tensor s f A → A ≤ B → Tensor s f B

variable {s : Set Site} {i : Bool} {f g : Key → ℂ} {F G : Test} {A B : ℝ}

lemma Factor.mul (hf : Factor s i f A) (hg : Factor s i g B) :
    Factor s i (f*g) (A*B) := by
  refine ⟨hf.meas.mul hg.meas,mul_nonneg hf.nn hg.nn,fun x hx => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hf.bound x hx) (hg.bound x hx) (norm_nonneg _) hf.nn

lemma Factor.one (s : Set Site) (i : Bool) : Factor s i 1 1 :=
  ⟨measurable_const,zero_le_one,fun _ _ => (norm_one (α:=ℂ)).le⟩

namespace Tensor

lemma nn (h : Tensor s F A) : 0 ≤ A := by
  induction h with
  | pure h k => exact mul_nonneg h.nn k.nn
  | add _ _ h k => exact add_nonneg h k
  | mono _ e h => exact h.trans e

lemma meas (h : Tensor s F A) : Measurable F := by
  induction h with
  | pure h k => exact (h.meas.comp (proj_meas _)).mul (k.meas.comp (proj_meas _))
  | add _ _ h k => exact h.add k
  | mono _ _ h => exact h

lemma point (h : Tensor s F A) (x : Site) (hx : x ∈ s) : ‖F x‖ ≤ A := by
  induction h with
  | pure h k =>
    rw [pair,norm_mul]
    exact mul_le_mul (h.bound x hx) (k.bound x hx) (norm_nonneg _) h.nn
  | add _ _ h k => exact (norm_add_le ..).trans (add_le_add h k)
  | mono _ e h => exact h.trans e

lemma times (h : Tensor s F A) {C : ℝ} (hf : Factor s false f B) (hg : Factor s true g C) :
    Tensor s (F * pair f g) (A * (B*C)) := by
  induction h with
  | @pure l r D E hl hr =>
    have he : pair l r * pair f g = pair (l*f) (r*g) := by
      funext x; simp only [pair,Pi.mul_apply]; ring
    rw [he,show D*E*(B*C) = D*B*(E*C) by ring]
    exact pure (hl.mul hf) (hr.mul hg)
  | add _ _ h k => rw [add_mul,add_mul]; exact h.add k
  | mono _ e h => exact h.mono (mul_le_mul_of_nonneg_right e (mul_nonneg hf.nn hg.nn))

lemma mul (h : Tensor s F A) (k : Tensor s G B) : Tensor s (F*G) (A*B) := by
  induction k with
  | pure hf hg => exact h.times hf hg
  | add _ _ u v => rw [mul_add,mul_add]; exact u.add v
  | mono _ e u => exact u.mono (mul_le_mul_of_nonneg_left e h.nn)

lemma single (h : Factor s i f A) : Tensor s (fun x => f (proj i x)) A := by
  cases i
  · simpa [show pair f 1 = fun x => f (proj false x) by funext; simp [pair]] using (pure h (Factor.one s true))
  · simpa [show pair 1 f = fun x => f (proj true x) by funext; simp [pair]] using (pure (Factor.one s false) h)

end Tensor
end MovingPlane.Sep
end

/-! ### SepLimit -/

/-! Uniform limits of finite sums of products of bounded factors. -/

noncomputable section
namespace MovingPlane.Sep
open MeasureTheory Set
open scoped Classical

def Split (s : Set Site) (F : Test) (A : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ f, Tensor s f A ∧ ∀ x ∈ s, ‖F x - f x‖ ≤ δ

variable {s : Set Site} {i : Bool} {f g : Key → ℂ} {F G : Test} {A B : ℝ}

lemma Tensor.split (h : Tensor s F A) : Split s F A :=
  fun _ hδ => ⟨F,h,fun _ _ => by rw [sub_self,norm_zero]; exact hδ.le⟩

namespace Split

lemma nn (h : Split s F A) : 0 ≤ A := by
  obtain ⟨_,hf,_⟩ := h 1 zero_lt_one
  exact hf.nn

lemma point (h : Split s F A) (x : Site) (hx : x ∈ s) : ‖F x‖ ≤ A := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨f,hf,he⟩ := h ε hε
  linarith only [norm_sub_norm_le (F x) (f x),he x hx,hf.point x hx]

lemma close (h : ∀ δ : ℝ, 0 < δ →
    ∃ f, Split s f A ∧ ∀ x ∈ s, ‖F x - f x‖ ≤ δ) : Split s F A := by
  intro δ hδ
  obtain ⟨g,hg,he⟩ := h (δ/2) (half_pos hδ)
  obtain ⟨f,hf,hf'⟩ := hg (δ/2) (half_pos hδ)
  exact ⟨f,hf,fun x hx => (norm_sub_le_norm_sub_add_norm_sub (F x) (g x) (f x)).trans
    ((add_le_add (he x hx) (hf' x hx)).trans_eq (add_halves _))⟩

lemma congr (h : Split s F A) (he : Set.EqOn F G s) : Split s G A := by
  intro δ hδ
  obtain ⟨f,hf,hh⟩ := h δ hδ
  exact ⟨f,hf,fun x hx => by rw [←he hx]; exact hh x hx⟩

lemma mono (h : Split s F A) (he : A ≤ B) : Split s F B := by
  intro δ hδ
  obtain ⟨f,hf,hh⟩ := h δ hδ
  exact ⟨f,hf.mono he,hh⟩

lemma add (h : Split s F A) (k : Split s G B) : Split s (F+G) (A+B) := by
  intro δ hδ
  obtain ⟨f,hf,hf'⟩ := h (δ/2) (half_pos hδ)
  obtain ⟨g,hg,hg'⟩ := k (δ/2) (half_pos hδ)
  refine ⟨f+g,hf.add hg,fun x hx => ?_⟩
  simp only [Pi.add_apply,add_sub_add_comm]
  exact (norm_add_le ..).trans ((add_le_add (hf' x hx) (hg' x hx)).trans_eq (add_halves _))

lemma mul (h : Split s F A) (k : Split s G B) : Split s (F*G) (A*B) := by
  intro δ hδ
  have hA := h.nn
  have hB := k.nn
  let η := δ/(A+B+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨f,hf,hf'⟩ := h η hη
  obtain ⟨g,hg,hg'⟩ := k η hη
  refine ⟨f*g,hf.mul hg,fun x hx => ?_⟩
  change ‖F x*G x-f x*g x‖ ≤ _
  rw [show F x*G x-f x*g x = F x*(G x-g x)+(F x-f x)*g x by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  have he : η*(A+B+1)=δ := div_mul_cancel₀ _ (by positivity)
  exact (add_le_add (mul_le_mul (h.point x hx) (hg' x hx) (norm_nonneg _) hA)
    (mul_le_mul (hf' x hx) (hg.point x hx) (norm_nonneg _) hη.le)).trans
      (by linarith only [he,hη])

lemma single (i : Bool) {f : Key → ℂ} (hf : Measurable f)
    (ha : 0 ≤ A) (h : ∀ x ∈ s, ‖f (proj i x)‖ ≤ A) :
    Split s (fun x => f (proj i x)) A :=
  (Tensor.single (f:=f) (i:=i) ⟨hf,ha,h⟩).split

lemma const (s : Set Site) (z : ℂ) : Split s (fun _ => z) ‖z‖ :=
  single false (f:=fun _ => z) measurable_const (norm_nonneg _) fun _ _ => le_rfl

lemma zero (s : Set Site) : Split s 0 0 := by
  change Split s (fun _ => 0) 0
  simpa using const s 0

lemma sum {ι : Type*} {f : ι → Test} {a : ι → ℝ} {I : Finset ι}
    (h : ∀ m ∈ I, Split s (f m) (a m)) : Split s (∑ m ∈ I, f m) (∑ m ∈ I, a m) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero s
  | @insert m I hm ih =>
    rw [Finset.sum_insert hm,Finset.sum_insert hm]
    exact (h m (Finset.mem_insert_self ..)).add (ih fun n hn => h n (Finset.mem_insert_of_mem hn))

end Split
end MovingPlane.Sep
end

/-! ### SepGrid -/

/-! Insert a measurable variable of one factor into a Lipschitz family of separated
functions. The staircase approximants have uniformly bounded cost. -/

noncomputable section
namespace MovingPlane.Sep
open MeasureTheory Finset
open scoped Classical

def unit := Set.Icc (0:ℝ) 1
lemma in_zero : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩

structure Pick (s : Set Site) (i : Bool) (x : Key → ℝ) : Prop where
  meas : Measurable x
  mem : ∀ z ∈ s, x (proj i z) ∈ unit

def sample (n j : ℕ) : ℝ := (j:ℝ)/n

lemma sample_mem {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) : sample n j ∈ unit :=
  ⟨by unfold sample; positivity, (div_le_one (by positivity : 0 < (n:ℝ))).mpr
    (by exact_mod_cast hj)⟩

lemma sample_step {n : ℕ} (j : ℕ) : |sample n (j+1)-sample n j| = 1/n := by
  rw [sample,sample,←sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_nonneg (by positivity)]

lemma sample_close {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ unit) :
    ⌊u*n⌋₊ ≤ n ∧ |u-sample n ⌊u*n⌋₊| ≤ 1/n := by
  have h : 0 ≤ u*n := mul_nonneg hu.1 (Nat.cast_nonneg _)
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hf := Nat.floor_le h
  have hu' := mul_le_of_le_one_left hp.le hu.2
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp (hf.trans hu'),?_⟩
  rw [sample,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hf)),
    sub_le_iff_le_add,←add_div,le_div_iff₀ hp,add_comm]
  exact (Nat.lt_floor_add_one _).le

def step (n j : ℕ) (x : Key → ℝ) (p : Key) : ℂ := if j < ⌊x p*n⌋₊ then 1 else 0

variable {s : Set Site} {i : Bool} {x : Key → ℝ} {A B : ℝ} {f : ℝ → Test}

lemma Pick.step (h : Pick s i x) (n j : ℕ) :
    Split s (fun z => Sep.step n j x (proj i z)) 1 := by
  refine Split.single i ?_ zero_le_one (fun z _ => ?_)
  · unfold Sep.step
    exact Measurable.ite (measurableSet_lt measurable_const
      (h.meas.mul measurable_const).nat_floor) measurable_const measurable_const
  unfold Sep.step
  split <;> simp

def stairs (f : ℝ → Test) (i : Bool) (x : Key → ℝ) (n : ℕ) : Test :=
  f 0 + ∑ j ∈ range n, (f (sample n (j+1)) - f (sample n j)) *
    (fun z => step n j x (proj i z))

lemma stairs_eval (f : ℝ → Test) {n : ℕ} (hn : 0 < n) {z : Site}
    (hx : x (proj i z) ∈ unit) :
    stairs f i x n z = f (sample n ⌊x (proj i z)*n⌋₊) z := by
  let k := ⌊x (proj i z)*n⌋₊
  have hk : k ≤ n := (sample_close hn hx).1
  rw [stairs,Pi.add_apply]
  erw [Finset.sum_apply]
  simp only [Pi.mul_apply,Pi.sub_apply,step]
  rw [←sum_subset (range_mono hk) (by
    intro j _ hj; rw [ite_eq_right (show ¬j < k from fun h => hj (mem_range.mpr h)),mul_zero])]
  rw [sum_congr (s₂:=range k) (g:=fun j => f (sample n (j+1)) z - f (sample n j) z)
    rfl (fun j hj => by rw [ite_eq_left (mem_range.mp hj),mul_one])]
  rw [sum_range_sub (fun j => f (sample n j) z),show sample n 0=0 by simp [sample],add_sub_cancel]

lemma stairs_bound (hx : Pick s i x) (hf : Split s (f 0) A)
    (hd : ∀ u ∈ unit, ∀ v ∈ unit, Split s (f u-f v) (B * |u-v|))
    {n : ℕ} (hn : 0 < n) : Split s (stairs f i x n) (A+B) := by
  have he : (∑ _ ∈ range n, B*(1/n)*1) = B := by
    rw [sum_const,card_range,nsmul_eq_mul]; field_simp
  unfold stairs
  refine (hf.add (Split.sum (a:=fun _ => B*(1/n)*1) ?_)).mono (by rw [he])
  intro j hj
  have hv := hd _ (sample_mem hn (show j+1 ≤ n from mem_range.mp hj))
    _ (sample_mem hn (mem_range.mp hj).le)
  rw [sample_step] at hv
  exact hv.mul (hx.step n j)

theorem select (hx : Pick s i x) (hf : Split s (f 0) A) (hb : 0 ≤ B)
    (hd : ∀ u ∈ unit, ∀ v ∈ unit, Split s (f u-f v) (B * |u-v|)) :
    Split s (fun z => f (x (proj i z)) z) (A+B) := by
  apply Split.close
  intro δ hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (B/δ)
  have hp : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp ((div_nonneg hb hδ.le).trans_lt hn)
  refine ⟨stairs f i x n,stairs_bound hx hf hd hp,fun z hz => ?_⟩
  have hv := hx.mem z hz
  rw [stairs_eval f hp hv]
  obtain ⟨hk,hh⟩ := sample_close hp hv
  refine ((hd _ hv _ (sample_mem hp hk)).point z hz).trans ?_
  refine (mul_le_mul_of_nonneg_left hh hb).trans ?_
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
  exact ((div_lt_iff₀ hδ).mp hn).le

end MovingPlane.Sep
end

/-! ### SepPanel -/

/-! Bounded rectangular differences on one of the two rows give a
finite separated approximation with cost at most four times the bound. -/

noncomputable section
namespace MovingPlane.Sep
open MeasureTheory Set
open scoped Classical

structure Tile {E : Type*} [NormedAddCommGroup E] (f : ℝ → ℝ → E) (C : ℝ) : Prop where
  nn : 0 ≤ C
  bound : ∀ u ∈ unit, ∀ v ∈ unit, ‖f u v‖ ≤ C
  first : ∀ u ∈ unit, ∀ w ∈ unit, ∀ v ∈ unit, ‖f u v-f w v‖ ≤ C*|u-w|
  last : ∀ u ∈ unit, ∀ v ∈ unit, ∀ z ∈ unit, ‖f u v-f u z‖ ≤ C*|v-z|
  both : ∀ u ∈ unit, ∀ w ∈ unit, ∀ v ∈ unit, ∀ z ∈ unit,
    ‖(f u v-f w v)-(f u z-f w z)‖ ≤ (C*|u-w|)*|v-z|

variable {s : Set Site} {i j : Bool} {x y : Key → ℝ} {C : ℝ}

theorem panel (hx : Pick s i x) (hy : Pick s i y) (hc : 0 ≤ C)
    (f : ℝ → ℝ → Key → ℂ) (hm : ∀ u v, Measurable (f u v))
    (h : ∀ p ∈ s, Tile (fun u v => f u v (proj j p)) C) :
    Split s (fun p => f (x (proj i p)) (y (proj i p)) (proj j p)) (4*C) := by
  rw [show 4*C=(C+C)+(C+C) by ring]
  refine select (f:=fun u p => f u (y (proj i p)) (proj j p)) hx ?_ (by positivity) ?_
  · refine select (f:=fun v p => f 0 v (proj j p)) hy ?_ hc ?_
    · exact Split.single j (hm ..) hc (fun p hp => (h p hp).bound _ in_zero _ in_zero)
    intro v hv z hz
    exact Split.single j (f:=fun a => f 0 v a - f 0 z a)
      ((hm ..).sub (hm ..)) (by positivity) (fun p hp => (h p hp).last _ in_zero _ hv _ hz)
  intro u hu w hw
  rw [add_mul]
  refine select (f:=fun v p => f u v (proj j p) - f w v (proj j p)) hy ?_ (by positivity) ?_
  · exact Split.single j (f:=fun a => f u 0 a - f w 0 a)
      ((hm ..).sub (hm ..)) (by positivity) (fun p hp => (h p hp).first _ hu _ hw _ in_zero)
  intro v hv z hz
  exact Split.single j (f:=fun a => (f u v a-f w v a)-(f u z a-f w z a))
    (((hm ..).sub (hm ..)).sub ((hm ..).sub (hm ..))) (by positivity)
    (fun p hp => (h p hp).both _ hu _ hw _ hv _ hz)

namespace Tile
variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → ℝ → E} {D : ℝ}

lemma mono (h : Tile f C) (hd : C ≤ D) : Tile f D :=
  ⟨h.nn.trans hd,fun u hu v hv => (h.bound u hu v hv).trans hd,
    fun u hu w hw v hv => (h.first u hu w hw v hv).trans
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _)),
    fun u hu v hv z hz => (h.last u hu v hv z hz).trans
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _)),
    fun u hu w hw v hv z hz => (h.both u hu w hw v hv z hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) (abs_nonneg _))⟩

lemma const {a : E} (ha : ‖a‖ ≤ C) : Tile (fun _ _ => a) C := by
  have hn := (norm_nonneg _).trans ha
  refine ⟨hn, fun _ _ _ _ => ha,?_,?_,?_⟩ <;> intros <;> simp only [sub_self,norm_zero] <;> positivity

end Tile
end MovingPlane.Sep
end

/-! ### SepChain -/

/-! Composition with the normalized affine expression for the denominator. -/

noncomputable section
namespace MovingPlane.Sep
open Set

def band := Icc (1/8:ℝ) 16

structure Shape (r : ℝ → ℝ → ℝ) : Prop where
  mem : ∀ u ∈ unit, ∀ v ∈ unit, r u v ∈ band
  slope : ∃ a : ℝ, |a| ≤ 16 ∧ ∀ u v, HasDerivAt (fun x => r x v) a u
  last : ∀ u ∈ unit, ∀ v ∈ unit, ∀ z ∈ unit, |r u v-r u z| ≤ 16*|v-z|

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Twice (g : ℝ → E) (C : ℝ) :=
  0 ≤ C ∧ (∀ x ∈ band, ‖g x‖ ≤ C) ∧ ∃ h : ℝ → E,
    (∀ x ∈ band, HasDerivAt g (h x) x) ∧ (∀ x ∈ band, ‖h x‖ ≤ C) ∧
    (∀ x ∈ band, ∀ y ∈ band, ‖h x-h y‖ ≤ C*|x-y|)

lemma mean_le {a b C : ℝ} {g h : ℝ → E}
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (h x) x)
    (hb : ∀ x ∈ Icc a b, ‖h x‖ ≤ C)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖g x-g y‖ ≤ C*|x-y| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hz => (hd _ hz).hasDerivWithinAt) hb (convex_Icc ..) hy hx

lemma twice_of_deriv {g h k : ℝ → E} {C : ℝ} (hn : 0 ≤ C)
    (hb : ∀ x ∈ band, ‖g x‖ ≤ C) (hd : ∀ x ∈ band, HasDerivAt g (h x) x)
    (hh : ∀ x ∈ band, ‖h x‖ ≤ C) (he : ∀ x ∈ band, HasDerivAt h (k x) x)
    (hk : ∀ x ∈ band, ‖k x‖ ≤ C) : Twice g C :=
  ⟨hn,hb,h,hd,hh,fun _ hx _ hy => mean_le he hk hx hy⟩

variable {r : ℝ → ℝ → ℝ} {C : ℝ}

theorem Shape.compose (hr : Shape r) {g : ℝ → E} (hg : Twice g C) :
    Tile (fun u v => g (r u v)) (256*C) := by
  obtain ⟨hn,hb,h,hd,hh,hk⟩ := hg
  obtain ⟨a,ha,he⟩ := hr.slope
  have hm (u v : ℝ) (hu : u ∈ unit) (hv : v ∈ unit) :
      HasDerivAt (fun w => g (r w v)) (a • h (r u v)) u :=
    (hd _ (hr.mem u hu v hv)).scomp u (he u v)
  refine ⟨by positivity,fun u hu v hv =>
    (hb _ (hr.mem u hu v hv)).trans (by linarith),?_,?_,?_⟩
  · intro u hu w hw v hv
    apply mean_le (g:=fun t => g (r t v)) (h:=fun t => a • h (r t v)) _ _ hu hw
    · exact fun t ht => hm t v ht hv
    intro t ht
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul ha (hh _ (hr.mem t ht v hv)) (norm_nonneg _) (by norm_num)).trans
      (by linarith)
  · intro u hu v hv z hz
    refine (mean_le hd hh (hr.mem u hu v hv) (hr.mem u hu z hz)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hr.last u hu v hv z hz) hn).trans ?_
    linarith only [mul_nonneg hn (abs_nonneg (v-z))]
  intro u hu w hw v hv z hz
  rw [show (g (r u v)-g (r w v))-(g (r u z)-g (r w z)) =
    (g (r u v)-g (r u z))-(g (r w v)-g (r w z)) by abel,
    mul_right_comm (256*C)]
  apply mean_le (g:=fun t => g (r t v)-g (r t z))
    (h:=fun t => a • h (r t v) - a • h (r t z)) _ _ hu hw
  · exact fun t ht => (hm t v ht hv).sub (hm t z ht hz)
  intro t ht
  rw [←smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul ha ((hk _ (hr.mem t ht v hv) _ (hr.mem t ht z hz)).trans
    (mul_le_mul_of_nonneg_left (hr.last t ht v hv z hz) hn)) (norm_nonneg _)
    (by norm_num)).trans_eq (by ring)

end MovingPlane.Sep
end

/-! ### SepInverse -/

/-! Uniform reciprocal and linear weights on the normalized band. -/

noncomputable section
namespace MovingPlane.Sep

lemma band_pos {x : ℝ} (h : x ∈ band) : 0 < x := lt_of_lt_of_le (by norm_num) h.1

theorem linear : Twice (fun x : ℝ => (x:ℂ)) 16 := by
  refine ⟨by norm_num,fun x hx => ?_,fun _ => 1,fun x _ => ?_,?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (band_pos hx)]
    exact hx.2
  · simpa using! (Complex.ofRealCLM.hasDerivAt (x:=x))
  · intro x hx; norm_num
  intro x hx y hy
  simp only [sub_self,norm_zero]; positivity

theorem reciprocal : Twice (fun x : ℝ => x⁻¹) 1024 := by
  have hi (x : ℝ) (hx : x ∈ band) : |x⁻¹| ≤ 8 := by
    rw [abs_of_pos (inv_pos.mpr (band_pos hx)),inv_eq_one_div,div_le_iff₀ (band_pos hx)]
    linarith only [hx.1]
  have hd (x : ℝ) (hx : x ∈ band) : |-(x^2)⁻¹| ≤ 64 := by
    rw [abs_neg,←inv_pow,abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hi x hx) 2).trans (by norm_num : (8:ℝ)^2 ≤ 64)
  refine ⟨by norm_num,fun x hx => (hi x hx).trans (by norm_num : (8:ℝ) ≤ 1024),fun x => -(x^2)⁻¹,
    fun x hx => hasDerivAt_inv (band_pos hx).ne',fun x hx => (hd x hx).trans (by norm_num : (64:ℝ) ≤ 1024),?_⟩
  intro x hx y hy
  have hh : |x⁻¹-y⁻¹| ≤ 64 * |x-y| :=
    mean_le (g:=fun t => t⁻¹) (h:=fun t => -(t^2)⁻¹)
      (fun _ ht => hasDerivAt_inv (band_pos ht).ne') hd hx hy
  dsimp only
  rw [Real.norm_eq_abs,←inv_pow,←inv_pow,show -(x⁻¹^2) - -(y⁻¹^2) =
    -(x⁻¹-y⁻¹)*(x⁻¹+y⁻¹) by ring,abs_mul,abs_neg]
  have hb := (abs_add_le x⁻¹ y⁻¹).trans (add_le_add (hi x hx) (hi y hy))
  exact (mul_le_mul hh hb (abs_nonneg _) (by positivity)).trans_eq (by ring)

namespace Tile
variable {f : ℝ → ℝ → ℝ} {C A L : ℝ}

lemma scale (h : Tile f C) (ha : |A| ≤ L) : Tile (fun u v => A*f u v) (L*C) := by
  have hn := h.nn
  have hl : 0 ≤ L := (abs_nonneg _).trans ha
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · intro u hu v hv
    rw [norm_mul]
    exact mul_le_mul ha (h.bound u hu v hv) (norm_nonneg _) hl
  · intro u hu w hw v hv
    rw [←mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul ha (h.first u hu w hw v hv) (norm_nonneg _) hl
  · intro u hu v hv z hz
    rw [←mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul ha (h.last u hu v hv z hz) (norm_nonneg _) hl
  intro u hu w hw v hv z hz
  rw [←mul_sub,←mul_sub,←mul_sub,norm_mul,mul_assoc L,mul_assoc L]
  exact mul_le_mul ha (h.both u hu w hw v hv z hz) (norm_nonneg _) hl

lemma times_v (h : Tile f C) : Tile (fun u v => v*f u v) (2*C) := by
  have hn := h.nn
  have hv' (v : ℝ) (hv : v ∈ unit) : ‖v‖ ≤ 1 := (abs_of_nonneg hv.1).le.trans hv.2
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · intro u hu v hv
    rw [norm_mul]
    exact (mul_le_mul (hv' v hv) (h.bound u hu v hv) (norm_nonneg _) zero_le_one).trans
      (by linarith)
  · intro u hu w hw v hv
    rw [←mul_sub,norm_mul]
    exact (mul_le_mul (hv' v hv) (h.first u hu w hw v hv) (norm_nonneg _) zero_le_one).trans
      (by linarith only [mul_nonneg hn (abs_nonneg (u-w))])
  · intro u hu v hv z hz
    rw [show v*f u v - z*f u z = v*(f u v-f u z)+(v-z)*f u z by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,Real.norm_eq_abs (v-z)]
    exact (add_le_add (mul_le_mul (hv' v hv) (h.last u hu v hv z hz) (norm_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_left (h.bound u hu z hz) (abs_nonneg _))).trans_eq (by ring)
  intro u hu w hw v hv z hz
  rw [show v*f u v - v*f w v - (z*f u z-z*f w z) =
    v*(f u v - f w v - (f u z-f w z))+(v-z)*(f u z-f w z) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Real.norm_eq_abs (v-z)]
  exact (add_le_add (mul_le_mul (hv' v hv) (h.both u hu w hw v hv z hz) (norm_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left (h.first u hu w hw z hz) (abs_nonneg _))).trans_eq (by ring)

end Tile
end MovingPlane.Sep
end

/-! ### SepWave -/

/-! An oscillatory factor preserves the mixed difference bound. -/

noncomputable section
namespace MovingPlane.Sep

lemma osc_diff (x y : ℝ) : ‖osc x - osc y‖ ≤ 8 * |x-y| :=
  (BettinChandee.norm_eC_sub_le x y).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _))

lemma osc_rect (a b c d : ℝ) :
    ‖osc a - osc b - (osc c - osc d)‖ ≤
    8 * |(a-b)-(c-d)| + (8 * |b-d|) * (8 * |c-d|) := by
  have hs (a b : ℝ) : osc b * osc (a-b) = osc a := by rw [←osc_add,add_sub_cancel]
  have he : osc a - osc b - (osc c - osc d) =
      osc b * (osc (a-b) - osc (c-d)) + (osc b-osc d)*(osc (c-d)-osc 0) := by
    rw [osc_zero]; linear_combination -(hs a b) + (hs c d)
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,osc_norm,one_mul]
  exact add_le_add (osc_diff ..) (mul_le_mul (osc_diff ..)
    (by simpa only [sub_zero] using osc_diff (c-d) 0) (norm_nonneg _) (by positivity))

def growth (C : ℝ) := 1 + 8*C + 64*C^2
lemma growth_one {C : ℝ} (hc : 0 ≤ C) : 1 ≤ growth C := by
  unfold growth
  nlinarith only [hc,sq_nonneg C]

lemma growth_le {C D : ℝ} (hc : 0 ≤ C) (hd : 1 ≤ D) :
    growth (D*C) ≤ growth C * D^2 := by
  unfold growth
  nlinarith only [mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : 2 ≠ 0)) hc,
    one_le_pow₀ (n:=2) hd]

lemma Tile.wave {f : ℝ → ℝ → ℝ} {C : ℝ} (h : Tile f C) :
    Tile (fun u v => osc (f u v)) (growth C) := by
  have hp := h.nn
  have hn : 8*C ≤ growth C := by unfold growth; linarith [sq_nonneg C]
  refine ⟨zero_le_one.trans (growth_one hp),fun u _ v _ => ?_,?_,?_,?_⟩
  · rw [osc_norm]; exact growth_one hp
  · intro u hu w hw v hv
    refine (osc_diff ..).trans ?_
    rw [←Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (h.first u hu w hw v hv) (by norm_num : (0:ℝ) ≤ 8)).trans
      (by rw [←mul_assoc]; gcongr)
  · intro u hu v hv z hz
    refine (osc_diff ..).trans ?_
    rw [←Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (h.last u hu v hv z hz) (by norm_num : (0:ℝ) ≤ 8)).trans
      (by rw [←mul_assoc]; gcongr)
  intro u hu w hw v hv z hz
  refine (osc_rect ..).trans ?_
  have h₁ := h.both u hu w hw v hv z hz
  have h₂ := h.last w hw v hv z hz
  have h₃ := h.first u hu w hw z hz
  simp only [Real.norm_eq_abs] at h₁ h₂ h₃
  calc
    _ ≤ 8*(C*|u-w| * |v-z|) + (8*(C*|v-z|))*(8*(C*|u-w|)) := by gcongr
    _ ≤ _ := by
      unfold growth
      linarith only [mul_nonneg (abs_nonneg (u-w)) (abs_nonneg (v-z))]

end MovingPlane.Sep
end

/-! ### CrossEdge -/

/-! Two transverse rectangles and the frequency data on each side. -/

noncomputable section
namespace MovingPlane
open MeasureTheory MovingPlane.Sep Finset
open scoped Classical ComplexConjugate

namespace Strip

variable (U : Strip)

def face (i : Bool) : Set Row :=
  orient i ⁻¹' (Set.Icc U.P (2*U.P) ×ˢ Set.Icc 0 U.W)

lemma face_meas (i : Bool) : MeasurableSet (U.face i) :=
  (m_orient i).measurable (measurableSet_Icc.prod measurableSet_Icc)

lemma face_fin (i : Bool) : volume (U.face i) ≠ ⊤ := by
  rw [face,(m_orient i).measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

lemma face_volume (i : Bool) : volume.real (U.face i) = U.area := by
  rw [face,(m_orient i).measureReal_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (volume.prod volume).real _ = _
  rw [measureReal_prod_prod,Real.volume_real_Icc_of_le (by linarith [U.hp]),
    Real.volume_real_Icc_of_le U.hw.le,area]
  ring

def long (i : Bool) (k : Key) := lead i k.1.2 / U.P - 1
def short (i : Bool) (k : Key) := side i k.1.2 / U.W

variable {U} {i : Bool}

lemma face_stock {t : Row} (h : t ∈ U.face i) : U.stock i t := by
  obtain ⟨⟨hl,hu⟩,⟨hz,hw⟩⟩ := h
  exact ⟨hl,hu,(abs_of_nonneg hz).le.trans hw⟩

lemma long_unit {k : Key} (h : k.1.2 ∈ U.face i) : U.long i k ∈ unit := by
  have hh := face_stock h
  rw [long]
  constructor
  · exact sub_nonneg.mpr ((one_le_div U.hp).mpr hh.1)
  exact sub_le_iff_le_add.mpr ((div_le_iff₀ U.hp).mpr (by rw [one_add_one_eq_two]; exact hh.2.1))

lemma short_unit {k : Key} (h : k.1.2 ∈ U.face i) : U.short i k ∈ unit :=
  ⟨div_nonneg h.2.1 U.hw.le,(div_le_one U.hw).mpr h.2.2⟩

end Strip

structure Edge where
  U : Strip
  half : 2*U.W ≤ U.P
  I : Finset ℕ
  a : ℕ → ℂ
  σ : ℤ
  nz : σ ≠ 0
  M : ℝ
  pos : 0 ≤ M
  indices : ∀ m ∈ I, 1 ≤ m ∧ (m:ℝ) ≤ M

namespace Edge
variable (e : Edge)

def freq (m : ℕ) : ℤ := e.σ*m
def energy : ℝ := ∑ m ∈ e.I, ‖e.a m‖^2
def rate : ℝ := e.σ.natAbs*e.M
def cost (L : Level) := e.U.cost L e.σ.natAbs e.M

lemma energy_nn : 0 ≤ e.energy := sum_nonneg fun _ _ => sq_nonneg _
lemma cost_one (L : Level) : 1 ≤ e.cost L := e.U.cost_one L _ e.pos
lemma cost_pos (L : Level) : 0 < e.cost L := one_pos.trans_le (e.cost_one L)
lemma rate_nn : 0 ≤ e.rate := mul_nonneg (Nat.cast_nonneg _) e.pos

lemma freq_abs (m : ℕ) : (e.freq m).natAbs = e.σ.natAbs*m := by
  rw [freq,Int.natAbs_mul,Int.natAbs_natCast]

lemma freq_bound {m : ℕ} (hm : m ∈ e.I) : |(e.freq m:ℝ)| ≤ e.rate := by
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast,e.freq_abs,Nat.cast_mul,rate]
  exact mul_le_mul_of_nonneg_left (e.indices m hm).2 (Nat.cast_nonneg _)

lemma inj : Function.Injective e.freq :=
  fun _ _ h => Int.ofNat_injective (mul_left_cancel₀ e.nz h)

def accepts (i : Bool) (k : Key) : Prop :=
  k.1.1 ∈ e.I ∧ k.1.2 ∈ e.U.face i ∧ k.2 ∈ Set.Icc 1 16

end Edge

def rangeOf (a b : Edge) : Set Site :=
  {x | a.accepts false (proj false x) ∧ b.accepts true (proj true x)}

structure Match (a b : Edge) (Z : ℝ) : Prop where
  scale : a.U.P*b.U.P = 4*Z
  left : a.rate*b.U.W ≤ Z*a.U.P
  right : b.rate*a.U.W ≤ Z*b.U.P

namespace Match
variable {a b : Edge} {Z : ℝ}

lemma symm (h : Match a b Z) : Match b a Z :=
  ⟨(mul_comm ..).trans h.scale,h.right,h.left⟩

lemma pos (h : Match a b Z) : 0 < Z := by linarith only [h.scale,mul_pos a.U.hp b.U.hp]

lemma product (h : Match a b Z) : a.U.W*b.U.W ≤ Z := by
  have h₁ := mul_le_mul a.half b.half (mul_nonneg (by norm_num) b.U.hw.le) a.U.hp.le
  linarith only [h.scale,h₁]

end Match
end MovingPlane
end

/-! ### CrossShape -/

/-! The normalized denominator is affine in the coordinates on either row. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep MeasureTheory
open scoped Classical

def frac (Z : ℝ) (p : Site) := wedge p.2.1.2 p.1.2 / (Z*p.2.2)

def calcFrac (b : Edge) (i : Bool) (Z u v : ℝ) (k : Key) :=
  (b.U.P*(1+u)*lead i k.1.2 - b.U.W*v*side i k.1.2)/(Z*k.2)

theorem calcFrac_eq (a : Edge) (i : Bool) (Z : ℝ) (p : Site) :
    calcFrac a i Z (a.U.long (!i) (proj (!i) p)) (a.U.short (!i) (proj (!i) p))
      (proj i p) = frac Z p := by
  have he (x : ℝ) : a.U.P*(1+(x/a.U.P-1))=x := by
    rw [add_sub_cancel,mul_div_cancel₀ _ a.U.hp.ne']
  simp only [calcFrac,Strip.long,Strip.short,he,mul_div_cancel₀ _ a.U.hw.ne']
  cases i <;> simp [proj,lead,side,frac,wedge]; ring

lemma meas_calc (b : Edge) (i : Bool) (Z u v : ℝ) :
    Measurable (calcFrac b i Z u v) := by unfold calcFrac; have hl := (continuous_lead i).measurable; have hs := (continuous_side i).measurable; fun_prop

namespace Edge
variable (a : Edge) (i : Bool) {s : Set Site}

lemma pick_long (h : ∀ p ∈ s, a.accepts i (proj i p)) : Pick s i (a.U.long i) :=
  ⟨by unfold Strip.long; have := (continuous_lead i).measurable; fun_prop,fun p hp => Strip.long_unit (h p hp).2.1⟩

lemma pick_short (h : ∀ p ∈ s, a.accepts i (proj i p)) : Pick s i (a.U.short i) :=
  ⟨by unfold Strip.short; have := (continuous_side i).measurable; fun_prop,fun p hp => Strip.short_unit (h p hp).2.1⟩

end Edge

namespace Match

variable {a b : Edge} {Z : ℝ} {i : Bool} {k : Key}

lemma shape (h : Match a b Z) (hk : a.accepts i k) :
    Shape (fun u v => calcFrac b i Z u v k) := by
  have hl := Strip.face_stock hk.2.1
  have hs : 0 ≤ side i k.1.2 := hk.2.1.2.1
  have ht : side i k.1.2 ≤ a.U.W := hk.2.1.2.2
  have hd := hk.2.2
  have hdp := zero_lt_one.trans_le hd.1
  have hp := h.pos
  have hu : Z ≤ Z*k.2 := le_mul_of_one_le_right hp.le hd.1
  have hv : Z*k.2 ≤ Z*16 := mul_le_mul_of_nonneg_left hd.2 hp.le
  have hw : 0 < Z*k.2 := hp.trans_le hu
  have h₁ : b.U.P*lead i k.1.2 ≤ 8*Z := by
    linarith only [mul_le_mul_of_nonneg_left hl.2.1 b.U.hp.le,h.scale]
  have h₂ : 4*Z ≤ b.U.P*lead i k.1.2 := by
    linarith only [mul_le_mul_of_nonneg_left hl.1 b.U.hp.le,h.scale]
  have h₃ : b.U.W*side i k.1.2 ≤ Z :=
    (mul_le_mul_of_nonneg_left ht b.U.hw.le).trans h.symm.product
  have h₄ : 0 ≤ b.U.W*side i k.1.2 := mul_nonneg b.U.hw.le hs
  constructor
  · intro u hu' v hv'
    have he := mul_nonneg h₄ hv'.1
    have hf := mul_le_of_le_one_right h₄ hv'.2
    have hg := mul_nonneg (mul_pos b.U.hp hl.pos).le hu'.1
    have hh := mul_le_of_le_one_right (mul_pos b.U.hp hl.pos).le hu'.2
    rw [calcFrac]
    exact ⟨(le_div_iff₀ hw).mpr (by linarith only [hg,hf,h₂,h₃,hv,hp]),
      (div_le_iff₀ hw).mpr (by linarith only [he,hh,h₁,hu])⟩
  · refine ⟨b.U.P*lead i k.1.2/(Z*k.2),?_,fun u v => ?_⟩
    · rw [abs_of_pos (div_pos (mul_pos b.U.hp hl.pos) hw)]
      exact (div_le_iff₀ hw).mpr (by linarith only [h₁,hu,hp])
    have he : HasDerivAt (fun x => b.U.P*(1+x)*lead i k.1.2-b.U.W*v*side i k.1.2)
        (b.U.P*lead i k.1.2) u := by
      simpa using ((((hasDerivAt_id' u).const_add 1).const_mul b.U.P).mul_const
        (lead i k.1.2)).sub_const (b.U.W*v*side i k.1.2)
    exact he.div_const (Z*k.2)
  intro u _ v _ z _
  have he : calcFrac b i Z u v k - calcFrac b i Z u z k =
      (b.U.W*side i k.1.2)/(Z*k.2) * (z-v) := by unfold calcFrac; ring
  rw [he,abs_mul,abs_of_nonneg (div_nonneg h₄ hw.le),abs_sub_comm z]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mpr
    (by linarith only [h₃,hu,hp])) (abs_nonneg _)

end Match
end MovingPlane
end

/-! ### CrossFactors -/

/-! Separated approximation of each smooth factor in the bilinear sum. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep MeasureTheory
open scoped Classical

def correction (a : Edge) (i : Bool) (Z : ℝ) (p : Site) :=
  osc (((a.freq (proj i p).1.1:ℝ) * lead i (proj (!i) p).1.2 /
    (Z*lead i (proj i p).1.2)) * (frac Z p)⁻¹)

def number (a b : Edge) (i : Bool) (Z : ℝ) (k : Key) :=
  (a.freq k.1.1:ℝ)*b.U.W/(Z*lead i k.1.2)

def fee := 4 * growth (1*(2*(256*1024)))

lemma fee_pos : 0 < fee := mul_pos (by norm_num)
  (one_pos.trans_le (growth_one (by norm_num)))

namespace Match
variable {a b : Edge} {Z C : ℝ} {i : Bool} {k : Key} {s : Set Site}

lemma number_le (h : Match a b Z) (hk : a.accepts i k) : |number a b i Z k| ≤ 1 := by
  have hs := Strip.face_stock hk.2.1
  rw [number,abs_div,abs_mul,abs_of_pos b.U.hw,abs_of_pos (mul_pos h.pos hs.pos)]
  exact (div_le_one (mul_pos h.pos hs.pos)).mpr
    (((mul_le_mul_of_nonneg_right (a.freq_bound hk.1) b.U.hw.le).trans h.left).trans
      (mul_le_mul_of_nonneg_left hs.1 h.pos.le))

lemma split_correction (h : Match a b Z)
    (ha : ∀ p ∈ s, a.accepts i (proj i p))
    (hb : ∀ p ∈ s, b.accepts (!i) (proj (!i) p)) :
    Split s (correction a i Z) fee := by
  let f : ℝ → ℝ → Key → ℂ := fun u v k =>
    osc (number a b i Z k * (v * (calcFrac b i Z u v k)⁻¹))
  have hm (u v : ℝ) : Measurable (f u v) := by
    have hs := (continuous_lead i).measurable
    have he := meas_calc b i Z u v
    unfold f number osc
    fun_prop
  have hv := panel (j:=i) (b.pick_long _ hb) (b.pick_short _ hb)
    (zero_le_one.trans (growth_one (by norm_num : (0:ℝ) ≤ 1*(2*(256*1024))))) f hm
    (fun p hp => (((h.shape (ha p hp)).compose reciprocal).times_v.scale
      (h.number_le (ha p hp))).wave)
  refine hv.congr fun p _ => ?_
  simp only [f,correction,calcFrac_eq]
  simp only [number,Strip.short,side,Bool.not_not]
  congr 1
  have := b.U.hw
  field_simp

lemma split_func (h : Match a b Z)
    (ha : ∀ p ∈ s, a.accepts i (proj i p))
    (hb : ∀ p ∈ s, b.accepts (!i) (proj (!i) p)) (hc : 0 ≤ C)
    (f : Key → ℝ → ℂ)
    (hm : ∀ u v, Measurable (fun k => f k (calcFrac b i Z u v k)))
    (hv : ∀ p ∈ s, ∀ r : ℝ → ℝ → ℝ, Shape r →
      Tile (fun u v => f (proj i p) (r u v)) C) :
    Split s (fun p => f (proj i p) (frac Z p)) (4*C) := by
  have hh := panel (j:=i) (b.pick_long _ hb) (b.pick_short _ hb) hc
    (fun u v k => f k (calcFrac b i Z u v k)) hm
    (fun p hp => hv p hp _ (h.shape (ha p hp)))
  exact hh.congr fun p _ => by simp only [calcFrac_eq]

lemma split_twice (h : Match a b Z)
    (ha : ∀ p ∈ s, a.accepts i (proj i p))
    (hb : ∀ p ∈ s, b.accepts (!i) (proj (!i) p)) (hc : 0 ≤ C)
    (f : ℕ → ℝ → ℂ) (hm : ∀ m, Measurable (f m))
    (hv : ∀ m ∈ a.I, Twice (f m) C) :
    Split s (fun p => f (proj i p).1.1 (frac Z p)) (4*(256*C)) := by
  have he : Measurable (Function.uncurry f) := measurable_from_prod_countable_right hm
  refine h.split_func ha hb (by positivity) (fun k => f k.1.1) ?_
    (fun p hp _ hr => hr.compose (hv _ (ha p hp).1))
  exact fun u v => he.comp ((measurable_fst.comp measurable_fst).prodMk (meas_calc ..))

lemma split_phase (h : Match a b Z)
    (ha : ∀ p ∈ s, a.accepts i (proj i p))
    (hb : ∀ p ∈ s, b.accepts (!i) (proj (!i) p)) (hc : 1 ≤ C)
    (f : ℕ → ℝ) (hv : ∀ m ∈ a.I, |f m| ≤ C) :
    Split s (fun p => osc (f (proj i p).1.1 * (frac Z p)⁻¹))
      (4*growth (256*1024)*C^2) := by
  have h₀ := zero_le_one.trans hc
  have hn := zero_le_one.trans (growth_one (by positivity : 0 ≤ C*(256*1024)))
  refine Split.mono (h.split_func ha hb hn (fun k x => osc (f k.1.1 * x⁻¹)) ?_ ?_) ?_
  · have he : Measurable f := measurable_of_countable _
    intro u v
    exact osc_cont.measurable.comp ((he.comp (measurable_fst.comp measurable_fst)).mul
      (meas_calc b i Z u v).inv)
  · exact fun p hp _ hr => ((hr.compose reciprocal).scale (hv _ (ha p hp).1)).wave
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (growth_le (by norm_num) hc) (by norm_num)

end Match
end MovingPlane
end

/-! ### CrossTest -/

/-! The separated kernel for a test with two derivatives in the denominator,
including an additional oscillation prescribed on the other index. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep MeasureTheory
open scoped Classical

structure Weight (a b : Edge) where
  g : ℕ → ℝ → ℂ
  ξ : ℕ → ℝ
  C : ℝ
  Y : ℝ
  nn : 0 ≤ C
  one : 1 ≤ Y
  phase : ∀ m ∈ a.I, |ξ m| ≤ Y
  meas : ∀ n, Measurable (g n)
  smooth : ∀ n ∈ b.I, Twice (g n) C
  outside : ∀ n ∈ b.I, ∀ x ∉ Set.Icc (1:ℝ) 2, g n x = 0

namespace Weight
variable {a b : Edge} (w : Weight a b)

def eval (m n : ℕ) (x : ℝ) := w.g n x * osc (w.ξ m * x⁻¹)

def kernel (Z : ℝ) (x : Site) :=
  (frac Z x:ℂ) * w.eval x.1.1 x.2.1.1 (frac Z x) *
    (correction a false Z x * correction b true Z x)

def constant := (4*(256*16)) * (4*256*(4*growth (256*1024))) * (fee*fee)
def charge := constant * w.C * w.Y^2

lemma const_pos : 0 < constant := by
  have := fee_pos
  have := one_pos.trans_le (growth_one (by norm_num : (0:ℝ) ≤ 256*1024))
  unfold constant
  positivity

lemma charge_nn : 0 ≤ w.charge :=
  mul_nonneg (mul_nonneg const_pos.le w.nn) (sq_nonneg _)

theorem split {Z : ℝ} (h : Match a b Z) : Split (rangeOf a b) (w.kernel Z) w.charge := by
  have ha (p : Site) (hp : p ∈ rangeOf a b) := hp.1
  have hb (p : Site) (hp : p ∈ rangeOf a b) := hp.2
  have h₁ := h.split_correction ha hb
  have h₂ := h.symm.split_correction hb ha
  have h₃ := h.symm.split_twice hb ha w.nn w.g w.meas w.smooth
  have h₄ := h.split_phase ha hb w.one w.ξ w.phase
  have h₅ := h.split_twice ha hb (by norm_num : (0:ℝ) ≤ 16)
    (fun _ x => (x:ℂ)) (fun _ => Complex.measurable_ofReal) (fun _ _ => linear)
  exact ((h₅.mul (h₃.mul h₄)).mul (h₁.mul h₂)).mono (le_of_eq (by rw [charge,constant]; ring))

lemma meas_kernel (Z : ℝ) : Measurable (w.kernel Z) := by
  have hg : Measurable (Function.uncurry w.g) := measurable_from_prod_countable_right w.meas
  have hξ : Measurable w.ξ := measurable_of_countable _
  have hf : Measurable (frac Z) := by unfold frac wedge; fun_prop
  have h (e : Edge) (i : Bool) : Measurable (correction e i Z) := by
    have ht : Measurable e.freq := measurable_of_countable _
    have h₁ := proj_meas i
    have h₂ := proj_meas (!i)
    have hl := (continuous_lead i).measurable
    unfold correction osc
    fun_prop
  have hh : Measurable (fun p : Site => w.g p.2.1.1 (frac Z p)) :=
    hg.comp ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk hf)
  have ht := h a false
  have hu := h b true
  unfold kernel eval osc
  fun_prop

end Weight
end MovingPlane
end

/-! ### CrossSite -/

/-! Inserting the two rows and their common determinant into a test. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep MeasureTheory
open scoped Classical

namespace Edge

def rect (a b : Edge) := b.U.face true ×ˢ a.U.face false

lemma rect_meas (a b : Edge) : MeasurableSet (a.rect b) :=
  (b.U.face_meas _).prod (a.U.face_meas _)

lemma rect_fin (a b : Edge) : volume (a.rect b) ≠ ⊤ := by
  change (volume.prod volume) (b.U.face true ×ˢ a.U.face false) ≠ _
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top (b.U.face_fin true) (a.U.face_fin false)

lemma rect_vol (a b : Edge) : volume.real (a.rect b) = a.U.area*b.U.area := by
  change (volume.prod volume).real (b.U.face true ×ˢ a.U.face false) = _
  rw [measureReal_prod_prod,Strip.face_volume,Strip.face_volume,mul_comm]

end Edge

namespace Match

variable {a b : Edge} {Z : ℝ} {y : Chart}

lemma wedge_bounds (h : Match a b Z) (hy : y ∈ a.rect b) :
    3*Z ≤ wedge y.1 y.2 ∧ wedge y.1 y.2 ≤ 16*Z := by
  have hb := Strip.face_stock hy.1
  have ha := Strip.face_stock hy.2
  have h₁ := mul_le_mul hb.1 ha.1 a.U.hp.le hb.pos.le
  have h₂ := mul_le_mul hb.2.1 ha.2.1 ha.pos.le (by linarith only [b.U.hp])
  have h₃ : 0 ≤ y.1.2*y.2.1 := mul_nonneg hy.1.2.1 hy.2.2.1
  have h₄ : y.1.2*y.2.1 ≤ Z :=
    (mul_le_mul hy.1.2.2 hy.2.2.2 hy.2.2.1 b.U.hw.le).trans h.symm.product
  simp only [lead,ite_true,Bool.false_eq_true,ite_false] at h₁ h₂
  rw [wedge]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h.scale]

end Match

namespace Column
variable (J : Column) (a b : Edge)

def live := a.rect b ∩ J.index ⁻¹' Set.Icc 1 16

lemma index_meas : Measurable J.index := by unfold index wedge; fun_prop
lemma live_meas : MeasurableSet (J.live a b) :=
  (a.rect_meas b).inter (J.index_meas measurableSet_Icc)

lemma live_fin : volume (J.live a b) ≠ ⊤ :=
  ((measure_mono Set.inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr (a.rect_fin b))).ne

def site (m n : ℕ) (y : Chart) : Site := ((m,y.2),(n,y.1),J.index y)
def shift (m n : ℕ) (y : Chart) :=
  osc (-(a.freq m:ℝ)*delta false J.c y - b.freq n * offset true J.c y)
def factor (m n : ℕ) (y : Chart) := a.a m * b.a n * J.shift a b m n y

def sample (m n : ℕ) (F : Test) :=
  ∫ y in J.live a b, J.factor a b m n y * F (J.site m n y)

lemma site_meas (m n : ℕ) : Measurable (J.site m n) := by unfold site index wedge; fun_prop

lemma factor_meas (m n : ℕ) : Measurable (J.factor a b m n) := by
  unfold factor shift delta offset osc
  simp only [lead,Bool.false_eq_true,ite_true,ite_false]
  fun_prop

lemma factor_norm (m n : ℕ) (y : Chart) :
    ‖J.factor a b m n y‖ = ‖a.a m‖ * ‖b.a n‖ := by
  rw [factor,norm_mul,norm_mul,shift,osc_norm,mul_one]

variable {J a b} {m n : ℕ} {y : Chart} {Z : ℝ}

lemma site_in (hm : m ∈ a.I) (hn : n ∈ b.I) (hy : y ∈ J.live a b) :
    J.site m n y ∈ rangeOf a b :=
  ⟨⟨hm,hy.1.2,hy.2⟩,⟨hn,hy.1.1,hy.2⟩⟩

lemma live_eq (h : Match a b Z) (hx : J.c/Z ∈ Set.Icc (1:ℝ) 2) :
    J.live a b = a.rect b := by
  ext y
  refine ⟨fun hy => hy.1,fun hy => ⟨hy,?_⟩⟩
  have hl := (one_le_div h.pos).mp hx.1
  have hu := (div_le_iff₀ h.pos).mp hx.2
  obtain ⟨h₁,h₂⟩ := h.wedge_bounds hy
  exact ⟨(one_le_div J.cp).mpr (by linarith only [h.pos,h₁,hu]),
    (div_le_iff₀ J.cp).mpr (by linarith only [h₂,hl])⟩

lemma frac_site (hy : y ∈ J.live a b) (Z : ℝ) (m n : ℕ) :
    frac Z (J.site m n y) = J.c / Z := by
  have hn : 0 < J.index y := one_pos.trans_le hy.2.1
  have he : wedge y.1 y.2 = J.index y * J.c := (div_mul_cancel₀ _ J.cp.ne').symm
  change wedge y.1 y.2 / (Z*J.index y) = _
  rw [he,mul_comm (J.index y),mul_div_mul_right _ _ hn.ne']

end Column
end MovingPlane
end

/-! ### CrossValue -/

/-! The smooth corrections cancel exactly and the integral has rectangle mass. -/

noncomputable section
namespace MovingPlane.Column
open MovingPlane.Sep MeasureTheory
open scoped Classical

variable {J : Column} {a b : Edge} {m n : ℕ} {y : Chart} {Z : ℝ}

lemma cancel_phase (h : Match a b Z) (hy : y ∈ J.live a b) (m n : ℕ) :
    J.shift a b m n y *
      (correction a false Z (J.site m n y) * correction b true Z (J.site m n y)) = 1 := by
  have hp := h.pos
  have hc := J.cp
  have ha := (Strip.face_stock hy.1.2).pos
  have hb := (Strip.face_stock hy.1.1).pos
  rw [shift,correction,correction,frac_site hy,←osc_add,←osc_add,←osc_zero]
  congr 1
  change -(a.freq m:ℝ)*delta false J.c y - b.freq n * offset true J.c y +
    ((a.freq m:ℝ)*lead false y.1/(Z*lead false y.2)*(J.c/Z)⁻¹ +
     (b.freq n:ℝ)*lead true y.2/(Z*lead true y.1)*(J.c/Z)⁻¹) = 0
  unfold delta offset
  field_simp
  ring

theorem sample_eval (J : Column) (h : Match a b Z) (w : Weight a b)
    (m : ℕ) (hn : n ∈ b.I) :
    J.sample a b m n (w.kernel Z) =
    ((a.U.area*b.U.area:ℝ):ℂ) * (a.a m * b.a n * ((J.c/Z:ℝ):ℂ) * w.eval m n (J.c/Z)) := by
  have he : J.sample a b m n (w.kernel Z) =
      ∫ _y in J.live a b, a.a m * b.a n * ((J.c/Z:ℝ):ℂ) * w.eval m n (J.c/Z) := by
    apply setIntegral_congr_fun (J.live_meas a b)
    intro y hy
    dsimp only
    rw [Weight.kernel,frac_site hy,factor]
    change a.a m * b.a n * J.shift a b m n y *
      (((J.c/Z:ℝ):ℂ)*w.eval m n (J.c/Z) *
        (correction a false Z (J.site m n y) * correction b true Z (J.site m n y))) = _
    linear_combination (a.a m*b.a n*((J.c/Z:ℝ):ℂ)*w.eval m n (J.c/Z)) * cancel_phase h hy m n
  rw [he,setIntegral_const,Complex.real_smul]
  by_cases hx : J.c/Z ∈ Set.Icc (1:ℝ) 2
  · rw [live_eq h hx,Edge.rect_vol]
  rw [Weight.eval,w.outside n hn _ hx]
  simp

end MovingPlane.Column
end

/-! ### CrossLimit -/

/-! Passing the estimate for a single separated weight to uniform limits. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep MeasureTheory Filter Finset
open scoped Classical Topology

namespace Column
variable (J : Column) {a b : Edge} {m n : ℕ} {F G : Test} {A B : ℝ}

lemma sample_int (hm : m ∈ a.I) (hn : n ∈ b.I) (hf : Tensor (rangeOf a b) F A) :
    IntegrableOn (fun y => J.factor a b m n y * F (J.site m n y)) (J.live a b) := by
  refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (J.live_fin a b))
    ((J.factor_meas a b m n).mul (hf.meas.comp (J.site_meas m n))).aestronglyMeasurable
    (‖a.a m‖ * ‖b.a n‖ * A) ?_
  filter_upwards [ae_restrict_mem (J.live_meas a b)] with y hy
  rw [norm_mul,factor_norm]
  exact mul_le_mul_of_nonneg_left (hf.point _ (site_in hm hn hy)) (by positivity)

lemma sample_add (hm : m ∈ a.I) (hn : n ∈ b.I) (hf : Tensor (rangeOf a b) F A)
    (hg : Tensor (rangeOf a b) G B) :
    J.sample a b m n (F+G) = J.sample a b m n F + J.sample a b m n G := by
  simp only [sample,Pi.add_apply,mul_add]
  exact integral_add (J.sample_int hm hn hf) (J.sample_int hm hn hg)

lemma sample_lim (hm : m ∈ a.I) (hn : n ∈ b.I) {f : ℕ → Test}
    (hf : ∀ l, Tensor (rangeOf a b) (f l) A)
    (he : ∀ p ∈ rangeOf a b, Tendsto (fun l => f l p) atTop (𝓝 (F p))) :
    Tendsto (fun l => J.sample a b m n (f l)) atTop (𝓝 (J.sample a b m n F)) := by
  unfold sample
  refine tendsto_integral_of_dominated_convergence
    (F:=fun l y => J.factor a b m n y * f l (J.site m n y))
    (fun _ => ‖a.a m‖ * ‖b.a n‖ * A) ?_ (integrableOn_const (J.live_fin a b)) ?_ ?_
  · exact fun l => (J.sample_int hm hn (hf l)).aestronglyMeasurable
  · intro l
    filter_upwards [ae_restrict_mem (J.live_meas a b)] with y hy
    rw [norm_mul,factor_norm]
    exact mul_le_mul_of_nonneg_left ((hf l).point _ (site_in hm hn hy)) (by positivity)
  filter_upwards [ae_restrict_mem (J.live_meas a b)] with y hy
  exact tendsto_const_nhds.mul (he _ (site_in hm hn hy))

end Column

def evaluate (a b : Edge) (J : Column) (F : Test) :=
  ∑ m ∈ a.I, ∑ n ∈ b.I, (((J.c^2)⁻¹:ℝ):ℂ) *
    (J.kloosterman (a.freq m) (b.freq n) * J.sample a b m n F)

def form (a b : Edge) (I : Finset Column) (F : Test) := ∑ J ∈ I, evaluate a b J F

variable {a b : Edge} {I : Finset Column} {F G : Test} {A B C : ℝ}

lemma form_add (I : Finset Column) (hf : Tensor (rangeOf a b) F A)
    (hg : Tensor (rangeOf a b) G B) : form a b I (F+G) = form a b I F + form a b I G := by
  rw [form,form,form,←sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [evaluate,evaluate,evaluate,←sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [Column.sample_add J hm hn hf hg,mul_add,mul_add]

def PureEstimate (a b : Edge) (I : Finset Column) (C : ℝ) :=
  ∀ (f g : Key → ℂ) (A B : ℝ), Factor (rangeOf a b) false f A →
    Factor (rangeOf a b) true g B → ‖form a b I (pair f g)‖ ≤ C*(A*B)

lemma finite_bound (hc : 0 ≤ C) (h : PureEstimate a b I C)
    (hf : Tensor (rangeOf a b) F A) : ‖form a b I F‖ ≤ C*A := by
  induction hf with
  | pure ha hb => exact h _ _ _ _ ha hb
  | add ha hb u v =>
    rw [form_add I ha hb,mul_add]
    exact (norm_add_le ..).trans (add_le_add u v)
  | mono _ he u => exact u.trans (mul_le_mul_of_nonneg_left he hc)

theorem form_bound (hc : 0 ≤ C) (h : PureEstimate a b I C)
    (hf : Split (rangeOf a b) F A) : ‖form a b I F‖ ≤ C*A := by
  choose f ht he using fun l : ℕ => hf (1/(l+1)) (by positivity)
  have hp (p : Site) (h' : p ∈ rangeOf a b) : Tendsto (fun l => f l p) atTop (𝓝 (F p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun l => by rw [norm_sub_rev]; exact he l p h')
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun l => form a b I (f l)) atTop (𝓝 (form a b I F)) := by
    unfold form evaluate
    refine tendsto_finsetSum I fun J _ => tendsto_finsetSum a.I fun m hm =>
      tendsto_finsetSum b.I fun n hn => ?_
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (J.sample_lim hm hn ht hp))
  exact le_of_tendsto hu.norm (.of_forall fun l => finite_bound hc h (ht l))

end MovingPlane
end

/-! ### CrossBatch -/

/-! The two rows of a pure test, with separate support restrictions. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep MeasureTheory Finset
open scoped Classical ComplexConjugate

def crop (K : ℝ) (f : Key → ℂ) (x : Key) := if ‖f x‖ ≤ K then f x else 0

lemma crop_le {K : ℝ} (hk : 0 ≤ K) (f : Key → ℂ) (x : Key) : ‖crop K f x‖ ≤ K := by
  unfold crop; split
  · assumption
  rw [norm_zero]; exact hk

lemma crop_meas {f : Key → ℂ} (hf : Measurable f) (K : ℝ) : Measurable (crop K f) :=
  Measurable.ite (measurableSet_le hf.norm measurable_const) hf measurable_const

namespace Edge
variable (e : Edge) (i : Bool) {K : ℝ} {f : Key → ℂ}

def plain (K : ℝ) (f : Key → ℂ) (m : ℕ) (t : Row) (d : ℝ) :=
  if (t,d) ∈ e.U.face i ×ˢ Set.Icc 1 16 then e.a m * crop K f ((m,t),d) else 0

def amp (K : ℝ) (f : Key → ℂ) (m : ℕ) (t : Row) (d : ℝ) :=
  if i then conj (e.plain i K f m t d) else e.plain i K f m t d

lemma plain_meas (K : ℝ) (hf : Measurable f) (m : ℕ) :
    Measurable (Function.uncurry (e.plain i K f m)) := by
  have hh := crop_meas hf K
  exact Measurable.ite ((e.U.face_meas i).prod measurableSet_Icc)
    (measurable_const.mul (hh.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
    measurable_const

lemma amp_good (hf : Measurable f) (hk : 0 ≤ K) (m : ℕ) :
    e.U.Good i (e.amp i K f m) (‖e.a m‖ * K) := by
  have he (t : Row) (d : ℝ) : ‖e.amp i K f m t d‖ = ‖e.plain i K f m t d‖ := by
    rw [amp]; split
    · exact Complex.norm_conj _
    rfl
  constructor
  · cases i
    · exact e.plain_meas false K hf m
    exact Complex.continuous_conj.measurable.comp (e.plain_meas true K hf m)
  · intro t d
    rw [he,plain]
    split
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (crop_le hk f _) (norm_nonneg _)
    rw [norm_zero]; positivity
  intro t d h
  by_cases hx : (t,d) ∈ e.U.face i ×ˢ Set.Icc 1 16
  · exact ⟨Strip.face_stock hx.1,hx.2⟩
  exact False.elim (h (norm_eq_zero.mp (by rw [he,plain,ite_eq_right hx,norm_zero])))

def batch (hf : Measurable f) (hk : 0 ≤ K) : Batch e.U i where
  S := e.I
  ν := e.freq
  F := e.amp i K f
  K m := ‖e.a m‖ * K
  inj := e.inj.injOn
  good := fun m _ => e.amp_good i hf hk m

lemma batch_power (hf : Measurable f) (hk : 0 ≤ K) :
    (e.batch i hf hk).power = e.energy*K^2 := by
  simp only [Batch.power,batch,energy,sum_mul,mul_pow]

lemma sparse (hf : Measurable f) (hk : 0 ≤ K) :
    (e.batch i hf hk).Sparse e.σ.natAbs e.M :=
  fun m hm => ⟨(e.indices m hm).1,(e.indices m hm).2,e.freq_abs m⟩

end Edge

namespace Column
variable (J : Column) {a b : Edge} {m n : ℕ} {K H : ℝ} {f g : Key → ℂ}

lemma smooth_pair (hf : Factor (rangeOf a b) false f K) (hg : Factor (rangeOf a b) true g H)
    (hm : m ∈ a.I) (hn : n ∈ b.I) (y : Chart) :
    J.smooth false true (a.freq m) (b.freq n) (a.amp false K f m) (b.amp true H g n) y =
    (J.live a b).indicator (fun y => J.factor a b m n y * pair f g (J.site m n y)) y := by
  have he : conj (b.amp true H g n y.1 (J.index y)) = b.plain true H g n y.1 (J.index y) :=
    starRingEnd_self_apply ..
  rw [smooth,he,show a.amp false K f m = a.plain false K f m from rfl,Edge.plain,Edge.plain]
  by_cases hy : y ∈ J.live a b
  · have hv := site_in hm hn hy
    have hf' : ‖f ((m,y.2),J.index y)‖ ≤ K := hf.bound _ hv
    have hg' : ‖g ((n,y.1),J.index y)‖ ≤ H := hg.bound _ hv
    rw [Set.indicator_of_mem hy,ite_eq_left (show (y.2,J.index y) ∈ a.U.face false ×ˢ Set.Icc 1 16 from ⟨hy.1.2,hy.2⟩),
      ite_eq_left (show (y.1,J.index y) ∈ b.U.face true ×ˢ Set.Icc 1 16 from ⟨hy.1.1,hy.2⟩),crop,crop,ite_eq_left hf',ite_eq_left hg']
    simp only [pair,MovingPlane.Sep.proj,site,factor,shift,Bool.false_eq_true,ite_false,ite_true]
    ring
  rw [Set.indicator_of_notMem hy]
  split
  · rename_i ha
    rw [ite_eq_right (show (y.1,J.index y) ∉ b.U.face true ×ˢ Set.Icc 1 16 from
      fun hb => hy ⟨⟨hb.1,ha.1⟩,ha.2⟩),mul_zero,zero_mul]
  rw [zero_mul,zero_mul]

end Column
end MovingPlane
end

/-! ### CrossCover -/

/-! Summation of the separated weights over all relevant positive columns. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep MeasureTheory Finset
open scoped Classical ComplexConjugate

structure Covers (L : Level) (t : ZMod L.k) (Z : ℝ) (I : Finset Column) : Prop where
  id : ∀ J ∈ I, J.Identifies (L.relation t) false true
  inj : Set.InjOn Column.c I
  full : ∀ p ∈ L.turn t, 0 < p.c → p.c ≤ 16*Z → p.c ∈ I.image Column.c

variable {L : Level} {t : ZMod L.k} {Z B : ℝ} {a b : Edge} {I : Finset Column}
  {f g : Key → ℂ} {K H : ℝ}

lemma Edge.signal_face (a : Edge) {i : Bool} {y : Chart} {hf : Measurable f} {hk : 0 ≤ K}
    (hy : (a.batch i hf hk).signal y ≠ 0) : y.2 ∈ a.U.face i := by
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero hy
  have hh := (mode_active hm).2
  change a.amp i K f m y.2 (disc y) ≠ 0 at hh
  by_contra h
  apply hh
  have hn : (y.2,disc y) ∉ a.U.face i ×ˢ Set.Icc 1 16 := fun ht => h ht.1
  simp [amp,plain,hn]

lemma Match.c_range (h : Match a b Z) {p : Motion} {g : Chart}
    (h₀ : 1 ≤ disc g) (hx : g.2 ∈ a.U.face false) (hy : (p.move g).2 ∈ b.U.face true) :
    0 < p.c ∧ p.c ≤ 16*Z := by
  have ht : ((p.move g).2,g.2) ∈ a.rect b := ⟨hy,hx⟩
  have hl : 3*Z ≤ p.c*disc g := (p.c_times_disc g).symm ▸ (h.wedge_bounds ht).1
  have hu : p.c*disc g ≤ 16*Z := (p.c_times_disc g).symm ▸ (h.wedge_bounds ht).2
  have hp : 0 < p.c := pos_of_mul_pos_left
    ((mul_pos (by norm_num) h.pos).trans_le hl) (zero_le_one.trans h₀)
  exact ⟨hp,(le_mul_of_one_le_right hp.le h₀).trans hu⟩

theorem pure_eq (h : Match a b Z) (hc : Covers L t Z I)
    (hB : a.U.cover ≤ B) (hC : b.U.cover ≤ B)
    (hf : Factor (rangeOf a b) false f K) (hg : Factor (rangeOf a b) true g H) :
    form a b I (pair f g) = (L.window t B).corr false true
      (a.batch false hf.meas hf.nn).signal (b.batch true hg.meas hg.nn).signal := by
  let u := a.batch false hf.meas hf.nn
  let v := b.batch true hg.meas hg.nn
  have he (p : Motion) (hp : p ∈ (L.relation t).link false true) (y : Chart)
      (hx : u.signal y ≠ 0) (hy : v.signal (p.move y) ≠ 0) : p.c ∈ I.image Column.c := by
    obtain ⟨hl,hu⟩ := h.c_range (u.active hx).2.1.1 (a.signal_face hx) (b.signal_face hy)
    exact hc.full p hp hl hu
  rw [Room.cut (u.packet hB L t) v.regular _ he,sum_image hc.inj,form]
  refine sum_congr rfl fun J hJ => ?_
  rw [u.formula v L t hB hC (hc.id J hJ),evaluate]
  refine sum_congr (show a.I = u.S from rfl) fun m hm =>
    sum_congr (show b.I = v.S from rfl) fun n hn => ?_
  have he' : (∫ y, J.smooth false true (a.freq m) (b.freq n)
      (a.amp false K f m) (b.amp true H g n) y) = J.sample a b m n (pair f g) := by
    simp_rw [J.smooth_pair hf hg hm hn]
    exact integral_indicator (J.live_meas ..)
  exact congrArg (fun z => (((J.c^2)⁻¹:ℝ):ℂ)*(J.kloosterman (a.freq m) (b.freq n)*z)) he'.symm

end MovingPlane
end

/-! ### CrossBound -/

/-! A bilinear bound with an arbitrary smooth weight on the mixed moduli. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep MeasureTheory Finset WattEnergy
open scoped Classical

def Edge.Fits (e : Edge) (X : ℝ) := (e.σ.natAbs:ℝ) ≤ X ∧ 4*e.U.area ≤ X

def envelope (a b : Edge) (L : Level) (T : ℝ) :=
  (720*T^3)^2*(a.U.area*b.U.area)*(a.energy*b.energy)*(a.cost L*b.cost L)

lemma envelope_nn (a b : Edge) (L : Level) (T : ℝ) : 0 ≤ envelope a b L T := by
  have := a.U.area_pos; have := b.U.area_pos
  have := a.energy_nn; have := b.energy_nn
  have := a.cost_pos L; have := b.cost_pos L
  unfold envelope; positivity

variable {L : Level} {t : ZMod L.k} {Z X T : ℝ} {a b : Edge} {I : Finset Column}

theorem pure_bound (h : Match a b Z) (hc : Covers L t Z I)
    (ht : Allowance X T) (ha : a.Fits X) (hb : b.Fits X) :
    PureEstimate a b I (Real.sqrt (envelope a b L T)) := by
  intro f g K H hf hg
  let B := max a.U.cover b.U.cover
  have hB : a.U.cover ≤ B := le_max_left _ _
  have hC : b.U.cover ≤ B := le_max_right _ _
  rw [pure_eq h hc hB hC hf hg]
  have h₀ := Batch.sparse_pair L t (a.sparse false hf.meas hf.nn)
      (b.sparse true hg.meas hg.nn) a.pos b.pos hB hC ht
      (Int.natAbs_pos.mpr a.nz) ha.1 ha.2 (Int.natAbs_pos.mpr b.nz) hb.1 hb.2
  rw [Edge.batch_power,Edge.batch_power] at h₀
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hf.nn hg.nn))
  rw [mul_pow,Real.sq_sqrt (envelope_nn ..),envelope,Edge.cost,Edge.cost]
  exact h₀.trans_eq (by ring)

namespace Weight

variable (w : Weight a b)

def term (J : Column) (Z : ℝ) (m n : ℕ) :=
  a.a m * b.a n * w.eval m n (J.c/Z) * J.kloosterman (a.freq m) (b.freq n) / (J.c:ℂ)

def trace (I : Finset Column) (Z : ℝ) :=
  ∑ J ∈ I, ∑ m ∈ a.I, ∑ n ∈ b.I, w.term J Z m n

theorem form_eq (h : Match a b Z) (I : Finset Column) :
    form a b I (w.kernel Z) = ((a.U.area*b.U.area/Z:ℝ):ℂ) * w.trace I Z := by
  rw [form,trace,mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [evaluate,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [J.sample_eval h w m hn,term]
  have hj : (J.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr J.cp.ne'
  push_cast
  field_simp

theorem trace_le (h : Match a b Z) (hc : Covers L t Z I)
    (ht : Allowance X T) (ha : a.Fits X) (hb : b.Fits X) :
    ‖w.trace I Z‖^2 ≤ (720*T^3*w.charge)^2 * (Z^2/(a.U.area*b.U.area)) *
      (a.energy*b.energy) * (a.cost L*b.cost L) := by
  have h₀ := form_bound (Real.sqrt_nonneg _) (pure_bound h hc ht ha hb) (w.split h)
  have hp := h.pos
  have hu := a.U.area_pos
  have hv := b.U.area_pos
  rw [w.form_eq h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)] at h₀
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (envelope_nn ..),envelope] at h₁
  apply le_of_mul_le_mul_left _ (show 0 < (a.U.area*b.U.area/Z)^2 by positivity)
  refine h₁.trans_eq ?_
  field_simp

end Weight
end MovingPlane
end

/-! ### CrossColumns -/

/-! Explicit list of the contributing denominators. -/

noncomputable section
namespace MovingPlane.Level
open MovingPlane.Sep Finset
open scoped Classical

variable (L : Level)

def valid (t : ZMod L.k) (n : ℕ) :=
  0 < n ∧ L.r.Coprime n ∧ L.s ∣ n ∧ (n:ZMod L.k)=t

def indices (t : ZMod L.k) (Y : ℝ) :=
  (Icc 1 ⌊Y⌋₊).filter (L.valid t)

def atIndex (n : ℕ) :=
  if h : 0 < n ∧ L.r.Coprime n then L.mixed h.1 h.2
    else ⟨1,1,1,one_pos,one_pos,Nat.coprime_one_left _,one_dvd _⟩

def columns (t : ZMod L.k) (Y : ℝ) := (L.indices t Y).image L.atIndex

variable {L} {t : ZMod L.k} {Y Z : ℝ} {n : ℕ}

lemma mem_indices : n ∈ L.indices t Y ↔ L.valid t n ∧ (n:ℝ) ≤ Y := by
  rw [indices,mem_filter,mem_Icc]
  constructor
  · exact fun h => ⟨h.2,(Nat.le_floor_iff' h.2.1.ne').mp h.1.2⟩
  exact fun h => ⟨⟨h.1.1,Nat.le_floor h.2⟩,h.1⟩

lemma valid.at_eq (h : L.valid t n) : L.atIndex n = L.mixed h.1 h.2.1 :=
  dite_eq_left ⟨h.1,h.2.1⟩

lemma valid.c (h : L.valid t n) : (L.atIndex n).c = (n:ℝ)*L.root := by
  rw [h.at_eq]; rfl

lemma valid.id (h : L.valid t n) :
    (L.atIndex n).Identifies (L.relation t) false true := by
  rw [←h.2.2.2,h.at_eq]
  exact mixed_id h.1 h.2.1 h.2.2.1

lemma inj_indices : Set.InjOn (Column.c ∘ L.atIndex) (L.indices t Y) := by
  intro n hn m hm he
  simp only [Function.comp_apply,(mem_indices.mp hn).1.c,(mem_indices.mp hm).1.c] at he
  exact Nat.cast_injective (mul_right_cancel₀ L.root_pos.ne' he)

lemma turn_positive {p : Motion} (hp : p ∈ L.turn t) (hc : 0 < p.c) :
    ∃ n, L.valid t n ∧ (n:ℝ)*L.root = p.c := by
  obtain ⟨a,b,c,d,h,hs,ht⟩ := hp
  have he := L.turn_det h
  have hz : 0 < c := by
    rw [h.2.2.1] at hc
    exact_mod_cast (pos_of_mul_pos_left hc L.root_pos.le)
  have hn : (c.toNat:ℤ) = c := Int.toNat_of_nonneg hz.le
  have hr : IsCoprime (L.r:ℤ) (c.toNat:ℤ) := by
    rw [hn]
    exact ⟨a*d,-b,by linear_combination he⟩
  refine ⟨c.toNat,⟨by omega,Nat.isCoprime_iff_coprime.mp hr,?_,?_⟩,?_⟩
  · have : (L.s:ℤ) ∣ (c.toNat:ℤ) := hn.symm ▸ hs
    exact_mod_cast this
  · rw [←Int.cast_natCast,hn,ht]
  rw [←Int.cast_natCast,hn,h.2.2.1]

theorem covers (L : Level) (t : ZMod L.k) (Z : ℝ) :
    Covers L t Z (L.columns t (16*Z/L.root)) := by
  constructor
  · intro J hJ
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hJ
    exact (mem_indices.mp hn).1.id
  · intro J hJ K hK he
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hJ
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hK
    exact congrArg L.atIndex (inj_indices hn hm he)
  intro p hp hc hu
  obtain ⟨n,hn,he⟩ := turn_positive hp hc
  exact mem_image.mpr ⟨L.atIndex n,mem_image_of_mem _
    (mem_indices.mpr ⟨hn,(le_div_iff₀ L.root_pos).mpr (he.le.trans hu)⟩),hn.c.trans he⟩

end MovingPlane.Level
end

/-! ### CrossSum -/

/-! A direct mixed-modulus estimate in arithmetic normalization. -/

noncomputable section
namespace MovingPlane
open MovingPlane.Sep Finset WattEnergy Goldbach.Dyadic2k.HighModulus
open scoped Classical

def kl (r q : ℕ) (m n : ℤ) :=
  if h : q ≠ 0 then
    letI : NeZero q := ⟨h⟩
    kloostermanSum q (m:ZMod q) ((n:ZMod q)*(r:ZMod q)⁻¹)
  else 0

lemma kl_eq (r q : ℕ) [NeZero q] (m n : ℤ) :
    kl r q m n = kloostermanSum q (m:ZMod q) ((n:ZMod q)*(r:ZMod q)⁻¹) :=
  dite_eq_left (NeZero.ne q)

namespace Level

variable {L : Level} {t : ZMod L.k} {q : ℕ}

lemma valid.kl (h : L.valid t q) (m n : ℤ) :
    (L.atIndex q).kloosterman m n = MovingPlane.kl L.r q m n := by
  let : NeZero q := ⟨h.1.ne'⟩
  rw [h.at_eq,mixed_kl,kl_eq,kloostermanSum]

end Level

namespace Weight
variable {a b : Edge} (w : Weight a b) (L : Level) (t : ZMod L.k) (Y : ℝ)

def entry (q m n : ℕ) := a.a m * b.a n * w.eval m n (q/Y) *
  kl L.r q (a.freq m) (b.freq n) / (q:ℂ)

def arithmetic := ∑ q ∈ L.indices t (2*Y), ∑ m ∈ a.I, ∑ n ∈ b.I, w.entry L Y q m n

lemma entry_eq {q : ℕ} (hq : L.valid t q) (m n : ℕ) :
    w.entry L Y q m n = (L.root:ℂ) * w.term (L.atIndex q) (Y*L.root) m n := by
  rw [entry,term,hq.kl,hq.c,mul_div_mul_right _ _ L.root_pos.ne',Complex.ofReal_mul,
    Complex.ofReal_natCast]
  have hr : (L.root:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.root_pos.ne'
  field_simp

lemma short_sum (hY : 0 < Y) :
    w.arithmetic L t Y =
    ∑ q ∈ L.indices t (16*(Y*L.root)/L.root), ∑ m ∈ a.I, ∑ n ∈ b.I, w.entry L Y q m n := by
  rw [←mul_assoc,mul_div_cancel_right₀ _ L.root_pos.ne',arithmetic]
  apply sum_subset
  · exact fun q hq => Level.mem_indices.mpr ⟨(Level.mem_indices.mp hq).1,
      (Level.mem_indices.mp hq).2.trans (by linarith)⟩
  intro q hq h
  have hn : (q:ℝ)/Y ∉ Set.Icc (1:ℝ) 2 := fun hc =>
    h (Level.mem_indices.mpr ⟨(Level.mem_indices.mp hq).1,(div_le_iff₀ hY).mp hc.2⟩)
  refine sum_eq_zero fun m _ => sum_eq_zero fun n hnb => ?_
  simp only [entry,eval,w.outside _ hnb _ hn,zero_mul,mul_zero,zero_div]

lemma trace_arithmetic (hY : 0 < Y) :
    w.arithmetic L t Y =
    (L.root:ℂ) * w.trace (L.columns t (16*(Y*L.root)/L.root)) (Y*L.root) := by
  rw [w.short_sum L t Y hY,trace,Level.columns,sum_image
    (show Set.InjOn L.atIndex (L.indices t (16*(Y*L.root)/L.root)) from
      fun _ hu _ hv he => Level.inj_indices hu hv (congrArg Column.c he)),mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ => w.entry_eq L t Y (Level.mem_indices.mp hq).1 m n

theorem arithmetic_le {X T : ℝ} (hY : 0 < Y) (h : Match a b (Y*L.root))
    (ht : Allowance X T) (ha : a.Fits X) (hb : b.Fits X) :
    ‖w.arithmetic L t Y‖^2 ≤
      (L.r:ℝ) * ((720*T^3*w.charge)^2 * ((Y*L.root)^2/(a.U.area*b.U.area)) *
        (a.energy*b.energy) * (a.cost L*b.cost L)) := by
  rw [w.trace_arithmetic L t Y hY,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos L.root_pos,mul_pow,L.root_sq]
  exact mul_le_mul_of_nonneg_left (w.trace_le h (L.covers t _) ht ha hb) (Nat.cast_nonneg _)

end Weight
end MovingPlane
end
