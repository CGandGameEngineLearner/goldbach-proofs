import Mathlib

namespace GC

noncomputable def h (k R i : ℕ) (g : ℤ →₀ ℝ) (z : ℤ) : ℝ :=
 ∑ a : Fin k → Fin 3,
   let d := ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)
   let q := (R:ℤ)^(3*k+i)
   (∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1) * (g (z-d-q) + g (z-d+q))

end GC

namespace GC

abbrev V (k : ℕ) := (Fin k → ℤ) × ℤ

noncomputable def out {k : ℕ} (f : V k → ℝ) (z : V k) : ℝ :=
  ∑ a : Fin k → Fin 3,
    (∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1) *
    (f ((fun j => z.1 j - (((a j).val:ℤ)-1)*2), z.2-1) +
     f ((fun j => z.1 j - (((a j).val:ℤ)-1)*2), z.2+1))

end GC

namespace GC

def vec {k : ℕ} (a : Fin k → Fin 3) (e : ℤ) : V k :=
  (fun j => (((a j).val:ℤ)-1)*2,e)

def code {k : ℕ} (R i : ℕ) (x : V k) : ℤ :=
  (∑ j : Fin k, x.1 j * (R:ℤ)^(i*k+j.val)) + x.2 * (R:ℤ)^(3*k+i)

def LiftOK (k R i : ℕ) (S : Finset ℤ) (φ : ℤ → V k) : Prop :=
  ∀ j : ℕ, j < 3 → ∀ x ∈ S, ∀ (a : Fin k → Fin 3) (e : ℤ), |e| ≤ 1 →
    φ (x + code R j (vec a e)) = φ x + (if j = i then vec a e else 0)

end GC

namespace GC
open Finset

private theorem guardBand (A : Finset ℤ) {R : ℤ} (hR : 0 < R)
    (hc : (A.card : ℤ)*9 < R) (f : ℤ → ℤ) :
    ∃ c : ℤ, ∀ x ∈ A, 4 ≤ (f x+c) % R ∧ (f x+c) % R + 4 < R := by
  let bad := (A ×ˢ Icc (-4:ℤ) 4).image fun p => (p.2 - f p.1) % R
  have H : bad.card < (Ico (0:ℤ) R).card := by
    refine lt_of_le_of_lt card_image_le ?_
    rw [card_product,Int.card_Icc,Int.card_Ico]
    norm_num
    omega
  obtain ⟨c,hc',hc''⟩ := exists_mem_notMem_of_card_lt_card H
  rw [mem_Ico] at hc'
  refine ⟨c,fun x hx => ?_⟩
  have he (r : ℤ) (hr : -4 ≤ r ∧ r ≤ 4) (heq : (r - f x) % R = c) : False :=
    hc'' (mem_image.mpr ⟨(x,r), mem_product.mpr ⟨hx,mem_Icc.mpr hr⟩, heq⟩)
  let y := (f x+c) % R
  have hy0 : 0 ≤ y := Int.emod_nonneg _ hR.ne'
  have hyr : y < R := Int.emod_lt_of_pos _ hR
  have ey : (y - f x) % R = c := by
    rw [show y = _ from rfl, Int.emod_sub_emod, add_comm (f x) c,
      show c+f x-f x = c by omega, Int.emod_eq_of_lt hc'.1 hc'.2]
  change 4 ≤ y ∧ y + 4 < R
  constructor
  · by_contra h
    exact he y (by omega) ey
  · by_contra h
    apply he (y-R) (by omega)
    rw [sub_right_comm,show y-f x-R=y-f x-1*R by ring,Int.sub_mul_emod_self_right,ey]

private theorem step {R x t : ℤ} (hR : 0 < R) (hx : 4 ≤ x % R ∧ x % R + 4 < R)
    (ht : |t| ≤ 4) :
    (x+t)/R = x/R ∧ (x+t) % R = x % R+t := by
  rw [Int.ediv_emod_unique hR]
  have eq := (Int.ediv_emod_unique (a:=x) (r:=x % R) (q:=x/R) hR).mp ⟨rfl,rfl⟩
  rw [abs_le] at ht
  omega

private theorem projectOne (A : Finset ℤ) {R M : ℤ} (hR : 0 < R)
    (hc : (A.card:ℤ) * 9 < R) (hm : 0 < M) :
    ∃ L : ℤ → ℤ, ∀ x ∈ A, ∀ u v q : ℤ, |u| ≤ 4 → |v| * R ≤ 4*M →
      L (x+(v+(u+q*R)*M)) = L x + u := by
  let f (z : ℤ) := z*R/M
  obtain ⟨a, ha⟩ := guardBand A hR hc f
  let g (z : ℤ) := (f z+a)/R
  obtain ⟨b, hb⟩ := guardBand A hR hc g
  refine ⟨fun x => (g x+b) % R, ?_⟩
  intro x hx u v q hu hv
  have bound : |f (x+v) - f x| ≤ 4 := by
    rw [← abs_of_pos hR] at hv
    rw [← abs_mul, abs_le] at hv
    have lo := Int.ediv_le_ediv hm (show x*R-4*M ≤ (x+v)*R by linarith)
    have hi := Int.ediv_le_ediv hm (show (x+v)*R ≤ x*R+4*M by linarith)
    rw [Int.sub_mul_ediv_right _ _ hm.ne'] at lo
    rw [Int.add_mul_ediv_right _ _ hm.ne'] at hi
    unfold f
    rw [abs_le]
    omega
  have eg : g (x+(v+(u+q*R)*M)) = g x+(u+q*R) := by
    have ef : f (x+(v+(u+q*R)*M)) = f (x+v)+(u+q*R)*R := by
      unfold f
      rw [show (x+(v+(u+q*R)*M))*R = (x+v)*R+(u+q*R)*R*M by ring,
        Int.add_mul_ediv_right _ _ hm.ne']
    unfold g
    rw [ef, add_right_comm, Int.add_mul_ediv_right _ _ hR.ne']
    have := (step hR (ha x hx) bound).1
    rw [show f x+a+(f (x+v)-f x) = f (x+v)+a by omega] at this
    rw [this]
  dsimp only
  rw [eg,show g x+(u+q*R)+b = g x+b+u+q*R by omega,
    Int.add_mul_emod_self_right,(step hR (hb x hx) hu).2]

def slot {α : Type} [Fintype α] (idx : α → ℕ) (w : α → ℤ) (t : ℕ) :=
  ∑ i, if idx i = t then w i else 0

theorem slot_eq {α : Type} [Fintype α] {idx : α → ℕ} (hi : Function.Injective idx)
    (w : α → ℤ) (j : α) : slot idx w (idx j) = w j := by
  classical
  rw [slot, Finset.sum_eq_single_of_mem j (mem_univ j)
    (fun i _ h => ite_eq_right (fun e => h (hi e))), ite_eq_left rfl]

private theorem slotBound {α : Type} [Fintype α] {idx : α → ℕ} (hi : Function.Injective idx)
    {w : α → ℤ} (hw : ∀ i, |w i| ≤ 2) (t : ℕ) : |slot idx w t| ≤ 2 := by
  by_cases h : ∃ i, idx i = t
  · obtain ⟨i,rfl⟩ := h
    rw [slot_eq hi]
    apply hw
  rw [slot, Finset.sum_eq_zero (fun i _ => ite_eq_right (fun e => h ⟨i,e⟩))]
  norm_num

private theorem smallPart {α : Type} [Fintype α] {R : ℤ} (hr : 4 ≤ R)
    {idx : α → ℕ} (hi : Function.Injective idx)
    {w : α → ℤ} (hw : ∀ i, |w i| ≤ 2) (t : ℕ) :
    |∑ i, if idx i < t then w i * R^(idx i) else 0| * R ≤ 4*R^t := by
  have hr0 : 0 ≤ R := by omega
  induction t with
  | zero => simp
  | succ t ih =>
    have eq : (∑ i, if idx i < t+1 then w i * R^(idx i) else 0) =
        (∑ i, if idx i < t then w i * R^(idx i) else 0) + slot idx w t * R^t := by
      rw [slot,sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : idx i = t
      · simp [h]
      · simp [h,show idx i < t+1 ↔ idx i < t by omega]
    rw [eq, pow_succ]
    have sh := mul_le_mul_of_nonneg_right (slotBound hi hw t) (pow_nonneg hr0 t)
    have e := mul_le_mul_of_nonneg_right (show 4 ≤ 2*R by omega) (pow_nonneg hr0 t)
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) hr0).trans
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr0 t)]
    linarith only [ih, e, mul_le_mul_of_nonneg_right sh hr0]

theorem pickDigit (A : Finset ℤ) {R : ℤ} (hR : 4 ≤ R)
    (hc : (A.card : ℤ)*9 < R) (t : ℕ) :
    ∃ L : ℤ → ℤ, ∀ x ∈ A, ∀ {α : Type} [Fintype α]
      (idx : α → ℕ) (w : α → ℤ), Function.Injective idx → (∀ i, |w i| ≤ 2) →
      L (x + ∑ i, w i * R^(idx i)) = L x + slot idx w t := by
  have hpos : 0 < R := by omega
  obtain ⟨L,hL⟩ := projectOne A hpos hc (pow_pos hpos t)
  refine ⟨L,?_⟩
  intro x hx α _ idx w hi hw
  let U := ∑ i, if idx i < t then w i * R^(idx i) else 0
  let W := ∑ i, if t < idx i then w i * R^(idx i) else 0
  have hd : R^(t+1) ∣ W := by
    apply Finset.dvd_sum
    intro i _
    split
    · rename_i h
      exact dvd_mul_of_dvd_right (pow_dvd_pow R h) _
    exact dvd_zero _
  obtain ⟨q,hq⟩ := hd
  have he : (∑ i, w i * R^(idx i)) = U + slot idx w t * R^t + W := by
    unfold U W slot
    rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (idx i) t with h|h|h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [h]
    · simp [h,ne_of_gt h,not_lt_of_ge h.le]
  rw [he,hq,pow_succ, show U + slot idx w t * R^t + R^t*R*q =
    U + (slot idx w t + q*R) * R^t by ring]
  exact hL x hx _ _ q ((slotBound hi hw t).trans (by decide)) (smallPart hR hi hw t)

end GC

namespace GC

private def weight {k : ℕ} (v : V k) : Option (Fin k) → ℤ
  | none => v.2
  | some i => v.1 i

private def idx (k i : ℕ) : Option (Fin k) → ℕ
  | none => 3*k+i
  | some j => i*k+j.val

private theorem idxUnique {k i j : ℕ} (hi : i < 3) (hj : j < 3)
    {b c : Option (Fin k)} (he : idx k i b = idx k j c) : i = j ∧ b = c := by
  have u : i*k+k ≤ 3*k := by simpa [Nat.add_mul] using Nat.mul_le_mul_right k hi
  have v : j*k+k ≤ 3*k := by simpa [Nat.add_mul] using Nat.mul_le_mul_right k hj
  cases b <;> cases c <;> simp only [idx] at he
  · exact ⟨by omega,rfl⟩
  · omega
  · omega
  · have e : i = j := by
      rcases lt_trichotomy i j with h|h|h
      · have l := Nat.mul_le_mul_right k h
        rw [Nat.succ_mul] at l
        omega
      · exact h
      · have l := Nat.mul_le_mul_right k h
        rw [Nat.succ_mul] at l
        omega
    subst j
    exact ⟨rfl,congrArg some (Fin.ext (by omega))⟩

private theorem codeSum {k : ℕ} (R i : ℕ) (v : V k) :
    code R i v = ∑ t, weight v t * (R:ℤ)^(idx k i t) := by
  rw [Fintype.sum_option,add_comm]
  rfl

theorem obtainProjection {k R : ℕ} (hR : 200*3^k ≤ R)
    (i : ℕ) (hi : i < 3) (S : Finset ℤ) (hc : S.card < 3*2^k) :
    ∃ φ : ℤ → V k, LiftOK k R i S φ := by
  have : (2:ℕ)^k ≤ 3^k := Nat.pow_le_pow_left (by decide) _
  have : 0 < (3:ℕ)^k := by positivity
  have h1 : 4 ≤ (R:ℤ) := by omega
  have h2 : (S.card:ℤ)*9 < R := by omega
  choose L hl using fun t : Option (Fin k) => pickDigit S h1 h2 (idx k i t)
  let φ (z : ℤ) : V k := (fun j => L (some j) z, L none z)
  refine ⟨φ,?_⟩
  intro j hj x hx a e he
  have inj : Function.Injective (idx k j) := fun _ _ eq => (idxUnique hj hj eq).2
  have bd (b : Option (Fin k)) : |weight (vec a e) b| ≤ 2 := by
    cases b with
    | none => exact he.trans (by decide)
    | some l =>
      have := (a l).isLt
      simp only [weight,vec,abs_le]
      omega
  have eq (t : Option (Fin k)) :
      L t (x + code R j (vec a e)) = L t x + weight (if j=i then vec a e else 0) t := by
    rw [codeSum,hl t x hx (idx k j) _ inj bd]
    by_cases q : j=i
    · subst i
      rw [slot_eq inj,ite_eq_left rfl]
    rw [ite_eq_right q,slot, Finset.sum_eq_zero (fun u _ => ite_eq_right
      (fun e' => q (idxUnique hj hi e').1))]
    cases t <;> rfl
  exact Prod.ext (funext fun l => eq (some l)) (eq none)

end GC

namespace GC

section
variable {β : Type} (p : β → ℤ) (S : Finset β)

def part (t : ℤ) := S.filter fun z => p z = t

theorem partSub (t : ℤ) : part p S t ⊆ S := Finset.filter_subset _ _

theorem partsDisjoint {s t : ℤ} (h : s < t) : Disjoint (part p S s) (part p S t) := by
  refine Finset.disjoint_left.mpr fun z hs ht => ?_
  exact h.ne ((Finset.mem_filter.mp hs).2.symm.trans (Finset.mem_filter.mp ht).2)

theorem partsTwo {s t : ℤ} (h : s < t) :
    (part p S s).card + (part p S t).card ≤ S.card := by
  classical
  rw [← Finset.card_union_of_disjoint (partsDisjoint p S h)]
  exact Finset.card_le_card (Finset.union_subset (partSub p S _) (partSub p S _))

theorem partsThree {s t u : ℤ} (h : s < t) (h' : t < u) :
    (part p S s).card + (part p S t).card + (part p S u).card ≤ S.card := by
  classical
  have d : Disjoint (part p S s ∪ part p S t) (part p S u) :=
    Finset.disjoint_union_left.mpr ⟨partsDisjoint p S (h.trans h'), partsDisjoint p S h'⟩
  rw [← Finset.card_union_of_disjoint (partsDisjoint p S h), ← Finset.card_union_of_disjoint d]
  exact Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (partSub p S _) (partSub p S _)) (partSub p S _))

theorem endpoints (f : β → ℝ) (hf : ∃ z, f z ≠ 0) (ha : ∀ z, f z ≠ 0 → z ∈ S) :
    ∃ a b : ℤ, a ≤ b ∧ (∃ z, p z = a ∧ f z ≠ 0) ∧ (∃ z, p z = b ∧ f z ≠ 0) ∧
      ∀ z, f z ≠ 0 → a ≤ p z ∧ p z ≤ b := by
  classical
  let T := (S.filter fun z => f z ≠ 0).image p
  have mem (z : β) (hz : f z ≠ 0) : p z ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha z hz,hz⟩)
  obtain ⟨z,hz⟩ := hf
  have ne : T.Nonempty := ⟨_,mem z hz⟩
  have get (t : ℤ) (ht : t ∈ T) : ∃ y, p y = t ∧ f y ≠ 0 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨y,rfl,(Finset.mem_filter.mp hy).2⟩
  exact ⟨T.min' ne,T.max' ne,T.min'_le _ (T.max'_mem ne),get _ (T.min'_mem ne),
    get _ (T.max'_mem ne),fun y hy => ⟨T.min'_le _ (mem y hy),T.le_max' _ (mem y hy)⟩⟩

end

def grows {α : Type} (op : (α → ℝ) → α → ℝ) (N : ℕ) : Prop :=
  ∀ (f : α → ℝ) (A B : Finset α), (∃ z, f z ≠ 0) →
    (∀ z, f z ≠ 0 → z ∈ A) → (∀ z, op f z ≠ 0 → z ∈ B) →
    N ≤ B.card ∧ 3*N ≤ A.card + 2*B.card

end GC

namespace GC

variable {α β : Type}

def branch (e : ℤ × α ≃ β) (f : β → ℝ) (t : ℤ) (x : α) := f (e (t,x))

theorem atBranch {N : ℕ} {op : (α → ℝ) → α → ℝ} (ih : grows op N)
    (e : ℤ × α ≃ β) (f g : β → ℝ) (A B : Finset β)
    (ha : ∀ z, f z ≠ 0 → z ∈ A) (hb : ∀ z, g z ≠ 0 → z ∈ B)
    (s t : ℤ) (hs : ∃ z, (e.symm z).1 = s ∧ f z ≠ 0)
    (ht : ∀ x, op (branch e f s) x ≠ 0 → g (e (t,x)) ≠ 0) :
    N ≤ (part (fun z => (e.symm z).1) B t).card ∧
    3*N ≤ (part (fun z => (e.symm z).1) A s).card +
      2*(part (fun z => (e.symm z).1) B t).card := by
  classical
  let p := fun z => (e.symm z).1
  let q := fun z => (e.symm z).2
  have hit (S : Finset β) (u : ℤ) (x : α) (h : e (u,x) ∈ S) :
      x ∈ (part p S u).image q := by
    exact Finset.mem_image.mpr ⟨e (u,x),Finset.mem_filter.mpr ⟨h,by simp [p]⟩,by simp [q]⟩
  have hne : ∃ x, branch e f s x ≠ 0 := by
    obtain ⟨z,hz,h⟩ := hs
    exact ⟨(e.symm z).2,by simpa only [branch,← hz,Prod.mk.eta,e.apply_symm_apply] using h⟩
  obtain ⟨h1,h2⟩ := ih (branch e f s) ((part p A s).image q) ((part p B t).image q) hne
    (fun x h => hit _ _ _ (ha _ h)) (fun x h => hit _ _ _ (hb _ (ht x h)))
  exact ⟨h1.trans Finset.card_image_le,h2.trans (Nat.add_le_add Finset.card_image_le
    (Nat.mul_le_mul_left _ Finset.card_image_le))⟩

theorem liftGrowth {N : ℕ} {op : (α → ℝ) → α → ℝ} (ih : grows op N) (hz : op 0 = 0)
    (e : ℤ × α ≃ β) (d : ℤ) (hd : 0 < d) (c : ℝ)
    (f g : β → ℝ) (A B : Finset β)
    (hf : ∃ z, f z ≠ 0) (ha : ∀ z, f z ≠ 0 → z ∈ A) (hb : ∀ z, g z ≠ 0 → z ∈ B)
    (hg : ∀ t x, g (e (t,x)) = op (branch e f (t+d)) x + op (branch e f (t-d)) x -
      c * op (branch e f t) x) :
    2*N ≤ B.card ∧ 3*N ≤ A.card + B.card ∧ (c = 1 → 6*N ≤ A.card + 2*B.card) := by
  let p := fun z => (e.symm z).1
  obtain ⟨a,b,hab,la,ub,hbound⟩ := endpoints p A f hf ha
  have vanish (s : ℤ) (h : s < a ∨ b < s) (x : α) : op (branch e f s) x = 0 := by
    have ze : branch e f s = 0 := by
      funext y
      change f (e (s,y)) = 0
      by_contra hne
      have he := hbound _ hne
      simp only [p,e.symm_apply_apply] at he
      omega
    rw [ze,hz,Pi.zero_apply]
  have ha' := atBranch ih e f g A B ha hb a (a-d) la (by
    intro x h
    rw [hg, sub_add_cancel, vanish (a-d-d) (by omega), vanish (a-d) (by omega),
      mul_zero, sub_zero, add_zero]
    exact h)
  have hb' := atBranch ih e f g A B ha hb b (b+d) ub (by
    intro x h
    rw [hg, add_sub_cancel_right, vanish (b+d+d) (by omega), vanish (b+d) (by omega),
      mul_zero, sub_zero, zero_add]
    exact h)
  have hB := partsTwo p B (show a-d < b+d by omega)
  change N ≤ (part p B (a-d)).card ∧ 3*N ≤ (part p A a).card + 2*(part p B (a-d)).card at ha'
  change N ≤ (part p B (b+d)).card ∧ 3*N ≤ (part p A b).card + 2*(part p B (b+d)).card at hb'
  have hA := Finset.card_le_card (partSub p A a)
  have hA' := Finset.card_le_card (partSub p A b)
  refine ⟨by omega,by omega,?_⟩
  intro hc
  rcases hab.eq_or_lt with h | h
  · subst b
    have hm := atBranch ih e f g A B ha hb a a la (by
      intro x hx
      rw [hg,vanish (a+d) (by omega),vanish (a-d) (by omega),hc,
        one_mul,add_zero,zero_sub,neg_ne_zero]
      exact hx)
    have hm' : N ≤ (part p B a).card := hm.1
    have hh := partsThree p B (show a-d < a by omega) (show a < a+d by omega)
    omega
  have hh := partsTwo p A h
  omega

end GC

namespace GC

noncomputable def inside {k : ℕ} (f : (Fin k → ℤ) → ℝ) (x : Fin k → ℤ) : ℝ :=
  ∑ a : Fin k → Fin 3,
    (∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1) *
      f (fun j => x j - (((a j).val:ℤ)-1)*2)

abbrev inEquiv (k : ℕ) : ℤ × (Fin k → ℤ) ≃ (Fin (k+1) → ℤ) :=
  Fin.consEquiv (fun _ => ℤ)

theorem insideZero (k : ℕ) : inside (k := k) 0 = 0 := by
  funext x
  simp [inside]

theorem insideSplit {k : ℕ} (f : (Fin (k+1) → ℤ) → ℝ) (t : ℤ) (x : Fin k → ℤ) :
    inside f (inEquiv k (t,x)) =
    inside (branch (inEquiv k) f (t+2)) x + inside (branch (inEquiv k) f (t-2)) x -
    1 * inside (branch (inEquiv k) f t) x := by
  let term (a : Fin (k+1) → Fin 3) :=
    (∏ j : Fin (k+1), if (a j).val = 1 then (-1:ℝ) else 1) *
    f (fun j => inEquiv k (t,x) j - (((a j).val:ℤ)-1)*2)
  let e : Fin 3 × (Fin k → Fin 3) ≃ (Fin (k+1) → Fin 3) := Fin.consEquiv (fun _ => Fin 3)
  have one (r : Fin 3) :
      (∑ a : Fin k → Fin 3, term (e (r,a))) =
      (if r.val = 1 then (-1:ℝ) else 1) *
        inside (branch (inEquiv k) f (t-((r.val:ℤ)-1)*2)) x := by
    unfold inside
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have eq : (fun j => inEquiv k (t,x) j - (((e (r,a) j).val:ℤ)-1)*2) =
        inEquiv k (t-((r.val:ℤ)-1)*2,fun j => x j - (((a j).val:ℤ)-1)*2) := by
      funext j
      cases j using Fin.cases <;> simp [inEquiv,e]
    unfold term branch
    rw [eq, Fin.prod_univ_succ, mul_assoc]
    simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
  change (∑ a, term a) = _
  rw [← Equiv.sum_comp e term, Fintype.sum_prod_type, Fin.sum_univ_three,
    one 0, one 1, one 2]
  have h₀ : t-(((0 : Fin 3).val:ℤ)-1)*2 = t+2 := by norm_num
  have h₁ : t-(((1 : Fin 3).val:ℤ)-1)*2 = t := by norm_num
  have h₂ : t-(((2 : Fin 3).val:ℤ)-1)*2 = t-2 := by norm_num
  rw [h₀,h₁,h₂,ite_eq_left (show (1 : Fin 3).val = 1 by decide),
    ite_eq_right (show (0 : Fin 3).val ≠ 1 by decide),
    ite_eq_right (show (2 : Fin 3).val ≠ 1 by decide)]
  ring

theorem insideGrows (k : ℕ) : grows (inside (k := k)) (2^k) := by
  induction k with
  | zero =>
    intro f A B hf ha hb
    obtain ⟨z,hz⟩ := hf
    have eq : inside f z = f z := by
      unfold inside
      rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
      congr 1
      exact Subsingleton.elim _ _
    have ha' := Finset.card_pos.mpr (show A.Nonempty from ⟨z,ha _ hz⟩)
    have hb' := Finset.card_pos.mpr (show B.Nonempty from ⟨z,hb _ (eq.symm ▸ hz)⟩)
    simp only [pow_zero]
    omega
  | succ k ih =>
    intro f A B hf ha hb
    have h := liftGrowth ih (insideZero k) (inEquiv k) 2 (by decide) 1
      f (inside f) A B hf ha hb (insideSplit f)
    have hi := h.2.2 rfl
    rw [pow_succ]
    omega

end GC

namespace GC

theorem growth {k : ℕ} (f : V k → ℝ) (A B : Finset (V k)) (hf : ∃ z, f z ≠ 0)
    (ha : ∀ z, f z ≠ 0 → z ∈ A) (hb : ∀ z, out f z ≠ 0 → z ∈ B) :
    3*2^k ≤ A.card + B.card := by
  let e := Equiv.prodComm ℤ (Fin k → ℤ)
  refine (liftGrowth (insideGrows k) (insideZero k) e 1 (by decide) 0
    f (out f) A B hf ha hb ?_).2.1
  intro t x
  rw [zero_mul,sub_zero,add_comm]
  simp only [out,e,Equiv.prodComm_apply,Prod.swap,inside,branch,mul_add,Finset.sum_add_distrib]

end GC

namespace GC

private def uNeg (a : Fin 3) (r : ℤ) := ((a.val : ℤ) - 1) * 2 * r
private def uPos (b : Fin 2) (r : ℤ) := (b.val : ℤ) * 2 * r
private def uOut (b : Fin 2) (r : ℤ) := ((b.val : ℤ) * 6 - 2) * r
private noncomputable def uSign (a : Fin 3) : ℝ := if a.val = 1 then -1 else 1

private theorem upperOne (r : ℤ) (F : ℤ → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 2, uSign a * F (uNeg a r + uPos b r)) =
      ∑ b : Fin 2, F (uOut b r) := by
  norm_num [Fin.sum_univ_succ, uNeg, uPos, uOut, uSign]
  ring_nf

private theorem upperCons {n m : ℕ} (F : (Fin (n+1) → Fin m) → ℝ) :
    (∑ v, F v) = ∑ c : Fin m, ∑ v : Fin n → Fin m, F (Fin.cons c v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin m)).sum_comp F,
    Fintype.sum_prod_type]
  rfl

private theorem upperSum {n : ℕ} (r : Fin n → ℤ) (F : ℤ → ℝ) :
    (∑ a : Fin n → Fin 3, ∑ b : Fin n → Fin 2,
      (∏ i, uSign (a i)) * F ((∑ i, uNeg (a i) (r i)) + ∑ i, uPos (b i) (r i))) =
        ∑ b : Fin n → Fin 2, F (∑ i, uOut (b i) (r i)) := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    simp only [upperCons]
    let R : Fin n → ℤ := fun i => r i.succ
    let G : ℤ → ℝ := fun t => ∑ b : Fin n → Fin 2, F (t + ∑ i, uOut (b i) (R i))
    trans ∑ a : Fin 3, ∑ b : Fin 2, uSign a * G (uNeg a (r 0) + uPos b (r 0))
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      let t := uNeg a (r 0) + uPos b (r 0)
      have hG : G t = ∑ v : Fin n → Fin 3, ∑ w : Fin n → Fin 2,
          (∏ i, uSign (v i)) * F (t + ((∑ i, uNeg (v i) (R i)) +
            ∑ i, uPos (w i) (R i))) := (ih R (fun x => F (t + x))).symm
      change _ = uSign a * G t
      rw [hG, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, R, t, mul_assoc]
      congr 2
      abel_nf
    · rw [upperOne]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro w _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, R]

private noncomputable def uMass {k : ℕ} (p : (Fin k → Fin 2) → ℤ) : ℤ →₀ ℝ :=
  ∑ b, Finsupp.single (p b) (1 : ℝ)

private theorem upperCard {k : ℕ} (p : (Fin k → Fin 2) → ℤ) :
    (uMass p).support.card ≤ 2^k := by
  have hs : (uMass p).support ⊆ Finset.univ.image p := by
    intro z hz
    by_contra hn
    apply Finsupp.mem_support_iff.mp hz
    rw [uMass, Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : p b ≠ z := fun he => hn (Finset.mem_image.mpr ⟨b,hb,he⟩)
    simp [hne]
  have hcard := (Finset.card_le_card hs).trans Finset.card_image_le
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hcard

private theorem upperNe {k : ℕ} (p : (Fin k → Fin 2) → ℤ) :
    uMass p ≠ 0 := by
  have hpos : 0 < (uMass p) (p 0) := by
    simp only [uMass, Finsupp.finsetSum_apply, Finsupp.single_apply]
    apply Finset.sum_pos'
    · intro i _
      split <;> norm_num
    · exact ⟨0, Finset.mem_univ _, by simp⟩
  intro he
  simp [he] at hpos

private def uLeft (k R : ℕ) (b : Fin k → Fin 2) : ℤ :=
  ∑ i, uPos (b i) ((R:ℤ)^i.val)

private def uRight (k R : ℕ) (q : ℤ) (b : Fin k → Fin 2) : ℤ :=
  (∑ i, uOut (b i) ((R:ℤ)^i.val)) + q

private theorem upperTranslate (k R : ℕ) (q z : ℤ) :
    (∑ a : Fin k → Fin 3, (∏ i, uSign (a i)) *
      uMass (uLeft k R) (z - (∑ i, uNeg (a i) ((R:ℤ)^i.val)) - q)) =
      uMass (uRight k R q) z := by
  have e := upperSum (fun i : Fin k => (R:ℤ)^i.val)
    (fun t => if t + q = z then (1:ℝ) else 0)
  simp only [uMass, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.mul_sum, uRight, uLeft]
  rw [← e]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  exact if_congr (by omega) rfl rfl

private theorem upperH (k R : ℕ) (z : ℤ) :
    h k R 0 (uMass (uLeft k R)) z =
      (uMass (uRight k R ((R:ℤ)^(3*k))) + uMass (uRight k R (-((R:ℤ)^(3*k))))) z := by
  rw [Finsupp.add_apply, ← upperTranslate, ← upperTranslate]
  simp only [h, zero_mul, zero_add, add_zero, sub_neg_eq_add, uSign, uNeg, mul_add,
    Finset.sum_add_distrib]

theorem upper (k R b : ℕ) (hb : 3 * 2 ^ k ≤ b) :
    ∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧
      (∑ i, (g i).support.card) ≤ b ∧
      ∀ z : ℤ, g 3 z + h k R 0 (g 0) z + h k R 1 (g 1) z + h k R 2 (g 2) z = 0 := by
  let q := (R:ℤ)^(3*k)
  let A := uMass (uLeft k R)
  let B := uMass (uRight k R q)
  let C := uMass (uRight k R (-q))
  refine ⟨![A, 0, 0, -(B + C)], ⟨0, upperNe _⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    change A.support.card + (0 : ℤ →₀ ℝ).support.card + (0 : ℤ →₀ ℝ).support.card +
      (-(B + C)).support.card ≤ b
    rw [Finsupp.support_zero, Finset.card_empty, add_zero, add_zero, Finsupp.support_neg]
    have hA : A.support.card ≤ 2^k := upperCard _
    have hB : B.support.card ≤ 2^k := upperCard _
    have hC : C.support.card ≤ 2^k := upperCard _
    have hBC : (B+C).support.card ≤ B.support.card + C.support.card :=
      (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)
    omega
  · intro z
    change (-(B + C)) z + h k R 0 A z + h k R 1 0 z + h k R 2 0 z = 0
    have he : h k R 0 A z = (B+C) z := upperH k R z
    rw [he, Finsupp.neg_apply, neg_add_cancel]
    simp [h]

end GC

namespace GC

noncomputable def sliceAt {k : ℕ} (R i : ℕ) (φ : ℤ → V k) (c : ℤ) (g : ℤ →₀ ℝ)
    (x : V k) : ℝ :=
  if φ (c + code R i x) = x then g (c + code R i x) else 0

theorem codeSub {k : ℕ} (R i : ℕ) (x y : V k) :
    code R i (x - y) = code R i x - code R i y := by
  simp only [code, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  abel_nf

theorem transfer {k R i : ℕ} {S : Finset ℤ} {φ : ℤ → V k}
    (hi : i < 3) (hl : LiftOK k R i S φ) (c : ℤ) (g : ℤ →₀ ℝ)
    (hs : g.support ⊆ S) (x : V k) :
    out (sliceAt R i φ c g) x =
      if φ (c + code R i x) = x then h k R i g (c+code R i x) else 0 := by
  have he (a : Fin k → Fin 3) (e : ℤ) (he : |e| ≤ 1) :
      sliceAt R i φ c g (x - vec a e) =
        if φ (c + code R i x) = x then g (c + code R i x - code R i (vec a e)) else 0 := by
    let y := c + code R i x - code R i (vec a e)
    rw [sliceAt, codeSub, ← add_sub_assoc]
    by_cases hy : g y = 0
    · change (if φ y = x - vec a e then g y else 0) = (if φ (c + code R i x) = x then g y else 0)
      simp [hy]
    · have hp := hl i hi y (hs (Finsupp.mem_support_iff.mpr hy)) a e he
      rw [show y + code R i (vec a e) = c + code R i x from sub_add_cancel _ _, ite_eq_left rfl] at hp
      have iffxy : φ y = x - vec a e ↔ φ (c + code R i x) = x := by
        rw [hp, eq_sub_iff_add_eq]
      exact if_congr iffxy rfl rfl
  have hp (a : Fin k → Fin 3) :
      sliceAt R i φ c g ((fun j => x.1 j - (((a j).val:ℤ)-1)*2), x.2-1) =
        if φ (c + code R i x) = x then
          g (c + code R i x - (∑ j, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)) -
            (R:ℤ)^(3*k+i)) else 0 := by
    change sliceAt R i φ c g (x - vec a 1) = _
    rw [he a 1 (by norm_num)]
    simp only [code, vec, one_mul, sub_add_eq_sub_sub]
    rfl
  have hm (a : Fin k → Fin 3) :
      sliceAt R i φ c g ((fun j => x.1 j - (((a j).val:ℤ)-1)*2), x.2+1) =
        if φ (c + code R i x) = x then
          g (c + code R i x - (∑ j, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)) +
            (R:ℤ)^(3*k+i)) else 0 := by
    rw [show x.2 + 1 = x.2 - (-1) by omega]
    change sliceAt R i φ c g (x - vec a (-1)) = _
    rw [he a (-1) (by norm_num)]
    simp only [code, vec, neg_one_mul, sub_add_eq_sub_sub, sub_neg_eq_add]
    rfl
  by_cases hx : φ (c + code R i x) = x
  · simp only [out, h, hp, hm, ite_eq_left hx]
  · simp only [out, hp, hm, ite_eq_right hx, zero_add, mul_zero, Finset.sum_const_zero]

theorem offImage {k R i j : ℕ} {S : Finset ℤ} {φ : ℤ → V k}
    (hj : j < 3) (hne : j ≠ i) (hl : LiftOK k R i S φ) (g : ℤ →₀ ℝ)
    (hs : g.support ⊆ S) (z : ℤ) (h0 : h k R j g z ≠ 0) :
    φ z ∈ g.support.image φ := by
  by_contra hφ
  have hz (a : Fin k → Fin 3) (e : ℤ) (he : |e| ≤ 1) :
      g (z - code R j (vec a e)) = 0 := by
    by_contra hg
    have hm := Finsupp.mem_support_iff.mpr hg
    have hh := hl j hj _ (hs hm) a e he
    rw [sub_add_cancel, ite_eq_right hne, add_zero] at hh
    exact hφ (Finset.mem_image.mpr ⟨_, hm, hh.symm⟩)
  apply h0
  unfold h
  apply Finset.sum_eq_zero
  intro a _
  have hp := hz a 1 (by norm_num)
  have hm := hz a (-1) (by norm_num)
  simp only [code, vec, one_mul, neg_one_mul, sub_add_eq_sub_sub, sub_neg_eq_add] at hp hm
  simp only [hp, hm, zero_add, mul_zero]

end GC

namespace GC

theorem pickLayer {k R : ℕ} (g : Fin 4 → (ℤ →₀ ℝ)) (hne : ∃ i, g i ≠ 0)
    (he : ∀ z : ℤ, g 3 z + h k R 0 (g 0) z + h k R 1 (g 1) z + h k R 2 (g 2) z = 0) :
    ∃ i : Fin 4, i.val < 3 ∧ ∃ t, g i t ≠ 0 := by
  by_contra! hbad
  have zero (i : Fin 4) (hi : i.val < 3) : g i = 0 := by
    ext t
    exact hbad i hi t
  have z3 : g 3 = 0 := by
    ext t
    simpa [zero 0 (by decide),zero 1 (by decide),zero 2 (by decide),h] using he t
  obtain ⟨i,hi⟩ := hne
  apply hi
  by_cases h3 : i = 3
  · exact h3.symm ▸ z3
  exact zero i (by omega)

theorem otherLayer {k R : ℕ} (g : Fin 4 → (ℤ →₀ ℝ)) (i : Fin 4) (hi : i.val < 3)
    (z : ℤ) (he : g 3 z + h k R 0 (g 0) z + h k R 1 (g 1) z + h k R 2 (g 2) z = 0)
    (hz : h k R i.val (g i) z ≠ 0) :
    ∃ j : Fin 4, j ≠ i ∧ ((j = 3 ∧ g j z ≠ 0) ∨ (j.val < 3 ∧ h k R j.val (g j) z ≠ 0)) := by
  let val (j : Fin 4) := if j.val < 3 then h k R j.val (g j) z else g j z
  have total : ∑ j, val j = 0 := by
    rw [Fin.sum_univ_four]
    norm_num [val]
    linarith
  have hne : (∑ j ∈ Finset.univ.erase i, val j) ≠ 0 := by
    intro h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h0, add_zero] at total
    exact hz (by simpa only [val,ite_eq_left hi] using total)
  obtain ⟨j,hj,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨j,(Finset.mem_erase.mp hj).1,?_⟩
  unfold val at hv
  split at hv
  · rename_i hlt
    exact .inr ⟨hlt,hv⟩
  exact .inl ⟨by omega,hv⟩

end GC

namespace GC

theorem lower (k R b : ℕ)
    (hlift : ∀ i : ℕ, i < 3 → ∀ S : Finset ℤ, S.card < 3*2^k →
      ∃ φ : ℤ → V k, LiftOK k R i S φ)
    (g : Fin 4 → (ℤ →₀ ℝ)) (hne : ∃ i, g i ≠ 0) (hb : (∑ i, (g i).support.card) ≤ b)
    (he : ∀ z : ℤ, g 3 z + h k R 0 (g 0) z + h k R 1 (g 1) z + h k R 2 (g 2) z = 0) :
    3*2^k ≤ b := by
  classical
  by_contra! hlt
  obtain ⟨i,hi,t,ht⟩ := pickLayer g hne he
  let S := Finset.univ.biUnion fun j => (g j).support
  have hs (j : Fin 4) : (g j).support ⊆ S :=
    fun _ hz => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hz⟩
  have hSc : S.card < 3*2^k := lt_of_le_of_lt (Finset.card_biUnion_le.trans hb) hlt
  obtain ⟨φ,hφ⟩ := hlift i.val hi S hSc
  let c := t - code R i.val (φ t)
  let f := sliceAt R i.val φ c (g i)
  let A := (g i).support.image φ
  let B := (Finset.univ.erase i).biUnion fun j => (g j).support.image φ
  have hf : ∃ x, f x ≠ 0 := by
    refine ⟨φ t,?_⟩
    simpa [f,sliceAt,c] using ht
  have ha (x : V k) (hx : f x ≠ 0) : x ∈ A := by
    unfold f sliceAt at hx
    split at hx
    · rename_i hp
      exact Finset.mem_image.mpr ⟨_,Finsupp.mem_support_iff.mpr hx,hp⟩
    exact (hx rfl).elim
  have hout (x : V k) (hx : out f x ≠ 0) : x ∈ B := by
    unfold f at hx
    rw [transfer hi hφ c (g i) (hs i)] at hx
    split at hx
    · rename_i hp
      obtain ⟨j,hji,hj⟩ := otherLayer g i hi _ (he _) hx
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩,?_⟩
      rcases hj with ⟨_,h0⟩ | ⟨h3,h0⟩
      · exact Finset.mem_image.mpr ⟨_,Finsupp.mem_support_iff.mpr h0,hp⟩
      exact hp ▸ offImage h3 (fun h => hji (Fin.ext h)) hφ (g j) (hs j) _ h0
    exact (hx rfl).elim
  have bound : A.card + B.card ≤ b := by
    have hB : B.card ≤ ∑ j ∈ Finset.univ.erase i, (g j).support.card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hb
    exact (Nat.add_le_add Finset.card_image_le hB).trans hb
  exact hlt.not_ge ((growth f A B hf ha hout).trans bound)

end GC

theorem Conjectures.TriangleLogSaving.Gc03 : (open scoped Classical in
∀ k R : ℕ, 0 < k → 200 * 3^k ≤ R →
let h := fun (i : ℕ) (g : ℤ →₀ ℝ) (z : ℤ) =>
 ∑ a : Fin k → Fin 3,
   let d := ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)
   let q := (R:ℤ)^(3*k+i)
   (∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1) * (g (z-d-q) + g (z-d+q))
∀ b : ℕ, (∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧
 (∑ i, (g i).support.card) ≤ b ∧
 ∀ z : ℤ, g 3 z + h 0 (g 0) z + h 1 (g 1) z + h 2 (g 2) z = 0) ↔ 3*2^k ≤ b) := by
  intro k R _ hR h b
  constructor
  · rintro ⟨g,hne,hb,he⟩
    exact GC.lower k R b (GC.obtainProjection hR) g hne hb he
  · exact GC.upper k R b
