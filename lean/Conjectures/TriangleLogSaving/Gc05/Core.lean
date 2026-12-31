import Mathlib

-- Reused from this project's earlier proof of Conjectures.TriangleLogSaving.Gc03.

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

namespace GCfive
open AddMonoidAlgebra

def cost (S : Fin 4 → Finset ℕ) (b : ℕ) : Prop :=
  ∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ b ∧
    ∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0

noncomputable def zInd (P : Finset ℕ) : ℤ →₀ ℝ :=
  Finsupp.onFinset (P.image fun x : ℕ => (x:ℤ))
    (fun z => if z ∈ P.image (fun x : ℕ => (x:ℤ)) then 1 else 0)
    (by
      intro z hz
      by_contra h
      exact hz (ite_eq_right h))

theorem zInd_apply (P : Finset ℕ) (z : ℤ) :
    zInd P z = if z ∈ P.image (fun x : ℕ => (x:ℤ)) then 1 else 0 := rfl

theorem zInd_support (P : Finset ℕ) :
    (zInd P).support = P.image (fun x : ℕ => (x:ℤ)) := by
  ext z
  simp [Finsupp.mem_support_iff, zInd_apply]

private theorem zInd_poly_ne {P : Finset ℕ} (hp : P.Nonempty) :
    ofCoeff (zInd P) ≠ 0 := by
  intro hz
  have hne : zInd P ≠ 0 := Finsupp.support_nonempty_iff.mp (by
    rw [zInd_support]
    exact hp.image _)
  exact hne (congrArg AddMonoidAlgebra.coeff hz)

private theorem zInd_conv (P : Finset ℕ) (g : ℤ →₀ ℝ) (z : ℤ) :
    (ofCoeff (zInd P) * ofCoeff g).coeff z = ∑ x ∈ P, g (z - (x:ℤ)) := by
  rw [coeff_mul_apply_left, coeff_ofCoeff, Finsupp.sum, zInd_support,
    Finset.sum_image (by
      intro x _ y _ h
      exact Int.ofNat_injective h)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h : (x:ℤ) ∈ P.image (fun p : ℕ => (p:ℤ)) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  rw [zInd_apply, ite_eq_left h, one_mul, coeff_ofCoeff, add_comm, ← sub_eq_add_neg]

noncomputable def hKernel (k R i : ℕ) (c : ℤ) : AddMonoidAlgebra ℝ ℤ :=
  ∑ a : Fin k → Fin 3,
    let d := ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i*k+j.val)
    let q := (R:ℤ)^(3*k+i)
    let s := ∏ j : Fin k, if (a j).val = 1 then (-1:ℝ) else 1
    AddMonoidAlgebra.single (c+d+q) s + AddMonoidAlgebra.single (c+d-q) s

theorem hKernel_mul (k R i : ℕ) (c : ℤ) (g : ℤ →₀ ℝ) (z : ℤ) :
    (hKernel k R i c * ofCoeff g).coeff z = GC.h k R i g (z-c) := by
  have singleEq (t : ℤ) (s : ℝ) :
      (AddMonoidAlgebra.single t s * ofCoeff g).coeff z = s * g (z-t) := by
    have he := coeff_single_mul_add (ofCoeff g) s t (z-t)
    rw [show t + (z-t) = z by omega, coeff_ofCoeff] at he
    exact he
  have e₁ (d q : ℤ) : z - (c+d+q) = z-c-d-q := by omega
  have e₂ (d q : ℤ) : z - (c+d-q) = z-c-d+q := by omega
  simp only [hKernel, Finset.sum_mul, add_mul, coeff_sum, Finsupp.finsetSum_apply,
    coeff_add, Finsupp.add_apply, singleEq, e₁, e₂, GC.h, mul_add]

theorem repOfH {k R i : ℕ} {P W : Finset ℕ} {c : ℤ}
    (he : ∀ z : ℤ, zInd W z = GC.h k R i (zInd P) (z-c)) :
    ∃ C : Finset ℤ, ∃ f : ℤ → ℝ, ∀ z : ℤ, zInd W z = ∑ j ∈ C, f j * zInd P (z-j) := by
  refine ⟨(hKernel k R i c).coeff.support, (hKernel k R i c).coeff, ?_⟩
  intro z
  rw [he, ← hKernel_mul, coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_ofCoeff, add_comm, ← sub_eq_add_neg]

private theorem polynomial_zero (u : AddMonoidAlgebra ℝ ℤ) :
    u = 0 ↔ ∀ z, u.coeff z = 0 := by
  rw [AddMonoidAlgebra.ext_iff, coeff_zero, Finsupp.ext_iff]
  rfl

private theorem tableZeroIff {k R : ℕ} {P : Finset ℕ} (hp : P.Nonempty)
    (S : Fin 4 → Finset ℕ) (c : ℤ) (hs : S 3 = P)
    (he : ∀ i : Fin 4, i.val < 3 → ∀ z : ℤ, zInd (S i) z = GC.h k R i.val (zInd P) (z-c))
    (g : Fin 4 → (ℤ →₀ ℝ)) :
    (∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0) ↔
    (∀ z : ℤ, g 3 z + GC.h k R 0 (g 0) (z-c) + GC.h k R 1 (g 1) (z-c) +
      GC.h k R 2 (g 2) (z-c) = 0) := by
  let D := ofCoeff (g 3) + hKernel k R 0 c * ofCoeff (g 0) +
    hKernel k R 1 c * ofCoeff (g 1) + hKernel k R 2 c * ofCoeff (g 2)
  let Z := ∑ i : Fin 4, ofCoeff (zInd (S i)) * ofCoeff (g i)
  have hS (i : Fin 4) (hi : i.val < 3) :
      ofCoeff (zInd (S i)) = hKernel k R i.val c * ofCoeff (zInd P) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro z
    rw [coeff_ofCoeff, he i hi, hKernel_mul]
  have heq : Z = ofCoeff (zInd P) * D := by
    unfold Z D
    rw [Fin.sum_univ_four, hs, hS 0 (by decide), hS 1 (by decide), hS 2 (by decide)]
    change hKernel k R 0 c * ofCoeff (zInd P) * ofCoeff (g 0) +
      hKernel k R 1 c * ofCoeff (zInd P) * ofCoeff (g 1) +
      hKernel k R 2 c * ofCoeff (zInd P) * ofCoeff (g 2) +
      ofCoeff (zInd P) * ofCoeff (g 3) = _
    ring
  calc
    _ ↔ Z = 0 := by
      rw [polynomial_zero]
      simp only [Z, coeff_sum, Finsupp.finsetSum_apply, zInd_conv]
    _ ↔ D = 0 := by rw [heq, mul_eq_zero_iff_left (zInd_poly_ne hp)]
    _ ↔ _ := by
      rw [polynomial_zero]
      simp only [D, coeff_add, Finsupp.add_apply, hKernel_mul]

private noncomputable def costMove (c : ℤ) (g : Fin 4 → (ℤ →₀ ℝ)) (i : Fin 4) :
    ℤ →₀ ℝ :=
  if i = 3 then Finsupp.equivMapDomain (Equiv.addRight c).symm (g i) else g i

private theorem costMove_card (c : ℤ) (g : Fin 4 → (ℤ →₀ ℝ)) (i : Fin 4) :
    (costMove c g i).support.card = (g i).support.card := by
  unfold costMove
  split
  · exact Finset.card_map (Equiv.addRight c).symm.toEmbedding
  · rfl

private theorem costMove_ne (c : ℤ) {g : Fin 4 → (ℤ →₀ ℝ)} (hg : ∃ i, g i ≠ 0) :
    ∃ i, costMove c g i ≠ 0 := by
  obtain ⟨i,hi⟩ := hg
  refine ⟨i, Finsupp.support_nonempty_iff.mp (Finset.card_pos.mp ?_)⟩
  rw [costMove_card]
  exact Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hi)

theorem costIff {k R : ℕ} (hR : 200 * 3^k ≤ R) {P : Finset ℕ} (hp : P.Nonempty)
    (S : Fin 4 → Finset ℕ) (c : ℤ) (hs : S 3 = P)
    (he : ∀ i : Fin 4, i.val < 3 → ∀ z : ℤ, zInd (S i) z = GC.h k R i.val (zInd P) (z-c)) :
    ∀ b : ℕ, cost S b ↔ 3*2^k ≤ b := by
  intro b
  constructor
  · rintro ⟨g,hg,hb,hz⟩
    have hh := (tableZeroIff hp S c hs he g).mp hz
    refine GC.lower k R b (GC.obtainProjection hR) (costMove c g) (costMove_ne c hg) ?_ ?_
    · simpa only [costMove_card] using hb
    · intro z
      have hu := hh (z+c)
      rw [add_sub_cancel_right] at hu
      exact hu
  · intro hb
    obtain ⟨g,hg,hg',hh⟩ := GC.upper k R b hb
    refine ⟨costMove (-c) g, costMove_ne (-c) hg, ?_, (tableZeroIff hp S c hs he _).mpr ?_⟩
    · simpa only [costMove_card] using hg'
    · intro z
      exact hh (z-c)

end GCfive

namespace GCfive
noncomputable section
open scoped Classical

def M (P Q : Finset ℕ) (d x : ℕ) :=
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)

def balanced (P Q E : Finset ℕ) (n : ℕ) (w : ℕ → ℝ) :=
  ∀ d ∈ Finset.Icc 1 n, ∑ x ∈ E, M P Q d x * w x = 0

def valid (P Q E : Finset ℕ) (n : ℕ) (w : ℕ → ℝ) :=
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ balanced P Q E n w

abbrev legal (P Q E : Finset ℕ) (n : ℕ) (W : Finset ℕ) :=
  W ⊆ E ∧ ∀ d ∈ Finset.Icc 1 n, ∑ x ∈ W, M P Q d x = 0

def family (P Q E : Finset ℕ) (n : ℕ) :=
  E.powerset.filter fun W => W.Nonempty ∧ legal P Q E n W

def one (W : Finset ℕ) (x : ℕ) := if x ∈ W then (1:ℝ) else 0

def pack (P Q E : Finset ℕ) (n : ℕ) (t : Finset ℕ → ℝ) :=
  (∀ W ∈ family P Q E n, 0 ≤ t W) ∧
  (∀ x ∈ E, (∑ W ∈ family P Q E n, if x ∈ W then t W else 0) ≤ 1)

def value (P Q E B : Finset ℕ) (n : ℕ) (t : Finset ℕ → ℝ) :=
  ∑ W ∈ family P Q E n, t W * ((W ∩ B).card:ℝ)

def val (E B : Finset ℕ) (w : ℕ → ℝ) := ∑ x ∈ E ∩ B, w x

def opt (P Q E B : Finset ℕ) (n : ℕ) (f t i : ℝ) :=
  (∃ w, valid P Q E n w ∧ val E B w = f) ∧
  (∀ w, valid P Q E n w → val E B w ≤ f) ∧
  (∃ z, pack P Q E n z ∧ value P Q E B n z = t) ∧
  (∀ z, pack P Q E n z → value P Q E B n z ≤ t) ∧
  (∃ W, legal P Q E n W ∧ ((W ∩ B).card:ℝ) = i) ∧
  (∀ W, legal P Q E n W → ((W ∩ B).card:ℝ) ≤ i)

structure LPData (P Q E B : Finset ℕ) (n : ℕ) (D : ℕ → ℝ)
    (W : Fin 3 → Finset ℕ) (l m : ℝ) : Prop where
  lpos : 0 < l
  mpos : 0 < m
  span : ∀ w : ℕ → ℝ, balanced P Q E n w →
    ∃ (a : ℝ) (y : Fin 3 → ℝ), ∀ x ∈ E, w x = a * D x + ∑ i, y i * one (W i) x
  dbal : balanced P Q E n D
  dbox : ∀ x ∈ E, 0 ≤ D x ∧ D x ≤ 2
  wlegal : ∀ i, legal P Q E n (W i)
  dscore : val E B D = 2*l+4*m
  wscore : ∀ i, ((W i ∩ B).card : ℝ) = m
  danchor : ∃ x ∈ E, D x = 1 ∧ ∀ i, x ∉ W i
  wanchor : ∀ i, ∃ x ∈ W i, D x = 0 ∧ ∀ j, j ≠ i → x ∉ W j
  alpha : ∃ x ∈ W 0, x ∈ W 1 ∧ D x = 2
  beta : ∃ x ∈ W 0, x ∈ W 2 ∧ D x = 2
  meet12 : ∃ x ∈ W 1, x ∈ W 2
  notri : ∀ x ∈ W 0, x ∈ W 1 → x ∉ W 2

end
end GCfive

namespace GCfive
open scoped Classical

theorem rawZImage (P : Finset ℕ) :
    P.image (fun x => (x:ℤ)) = P.image (fun x : ℕ => (x:ℤ)) := by
  ext z
  simp

theorem oneZExtension {E W : Finset ℕ} (hw : W ⊆ E) (z : ℤ) :
    (if z ∈ E.image (fun x : ℕ => (x:ℤ)) then one W z.toNat else 0) = zInd W z := by
  rw [zInd_apply]
  by_cases he : z ∈ E.image (fun x : ℕ => (x:ℤ))
  · rw [ite_eq_left he]
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    simp [one]
  · have hn : z ∉ W.image (fun x : ℕ => (x:ℤ)) := fun h => he (Finset.image_subset_image hw h)
    rw [ite_eq_right he, ite_eq_right hn]

theorem repForTable {k R i : ℕ} {P E W : Finset ℕ} {c : ℤ} (hw : W ⊆ E)
    (he : ∀ z : ℤ, zInd W z = GC.h k R i (zInd P) (z-c)) :
    ∃ C : Finset ℤ, ∃ f : ℤ → ℝ, ∀ z : ℤ,
      (if z ∈ E.image (fun x => (x:ℤ)) then one W z.toNat else 0) =
      ∑ j ∈ C, f j * (if z-j ∈ P.image (fun x => (x:ℤ)) then (1:ℝ) else 0) := by
  obtain ⟨C,f,hf⟩ := repOfH he
  refine ⟨C,f,?_⟩
  intro z
  rw [rawZImage E, rawZImage P, oneZExtension hw, hf]
  simp only [zInd_apply]

end GCfive

namespace GCfive
noncomputable section
open scoped Classical

variable {P Q E B : Finset ℕ} {n : ℕ} {D : ℕ → ℝ} {W : Fin 3 → Finset ℕ} {l m : ℝ}

theorem oneValid {U : Finset ℕ} (hu : legal P Q E n U) :
    valid P Q E n (one U) := by
  constructor
  · intro x _
    by_cases h : x ∈ U <;> simp [one, h]
  · intro d hd
    have h : E.filter (fun x => x ∈ U) = U := by
      ext x
      exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨hu.1 hx, hx⟩⟩
    simp only [one, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, h, hu.2 d hd]

theorem oneLegal {U : Finset ℕ} (hs : U ⊆ E) (hu : balanced P Q E n (one U)) :
    legal P Q E n U := by
  refine ⟨hs, fun d hd => ?_⟩
  have h : E.filter (fun x => x ∈ U) = U := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨hs hx, hx⟩⟩
  simpa only [one, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, h] using hu d hd

theorem valOne {U : Finset ℕ} (hu : U ⊆ E) : val E B (one U) = ((U ∩ B).card : ℝ) := by
  have h : (E ∩ B).filter (fun x => x ∈ U) = U ∩ B := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hu h.1, h.2⟩, h.1⟩⟩
  simp only [val, one, ← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul, mul_one]

structure LPSplit (E : Finset ℕ) (D : ℕ → ℝ) (W : Fin 3 → Finset ℕ)
    (w : ℕ → ℝ) (a : ℝ) (y : Fin 3 → ℝ) : Prop where
  eq : ∀ x ∈ E, w x = a * D x + y 0 * one (W 0) x + y 1 * one (W 1) x + y 2 * one (W 2) x
  ra : ∃ x ∈ E, w x = a
  ry : ∀ i, ∃ x ∈ E, w x = y i
  an : 0 ≤ a
  yn : ∀ i, 0 ≤ y i
  c01 : 2*a + y 0 + y 1 ≤ 1
  c02 : 2*a + y 0 + y 2 ≤ 1
  c12 : y 1 + y 2 ≤ 1

namespace LPData
variable (h : LPData P Q E B n D W l m)
include h

theorem inj : Function.Injective W := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx, _, hx'⟩ := h.wanchor i
  exact hx' j (Ne.symm hne) (hij ▸ hx)

theorem table (i : Fin 3) : W i ∈ family P Q E n := by
  obtain ⟨x, hx, _⟩ := h.wanchor i
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (h.wlegal i).1, ⟨x,hx⟩, h.wlegal i⟩

theorem splitValid {w : ℕ → ℝ} (hw : valid P Q E n w) :
    ∃ a y, LPSplit E D W w a y := by
  obtain ⟨a,y,eq⟩ := h.span w hw.2
  have he : ∀ x ∈ E, w x = a * D x + y 0 * one (W 0) x +
      y 1 * one (W 1) x + y 2 * one (W 2) x := by
    intro x hx
    rw [eq x hx, Fin.sum_univ_three]
    ring
  have ra : ∃ x ∈ E, w x = a := by
    obtain ⟨x,hx,hd,hs⟩ := h.danchor
    exact ⟨x,hx,by simp [he x hx,hd,one,hs]⟩
  have ry : ∀ i, ∃ x ∈ E, w x = y i := by
    intro i
    obtain ⟨x,hx,hd,hs⟩ := h.wanchor i
    have hx' := (h.wlegal i).1 hx
    refine ⟨x,hx',?_⟩
    rw [eq x hx', Finset.sum_eq_single i]
    · simp [one,hx,hd]
    · intro j _ hj
      simp [one, hs j hj]
    · simp
  have an : 0 ≤ a := by
    obtain ⟨x,hx,ha⟩ := ra
    exact ha ▸ (hw.1 x hx).1
  have yn : ∀ i, 0 ≤ y i := by
    intro i
    obtain ⟨x,hx,hy⟩ := ry i
    exact hy ▸ (hw.1 x hx).1
  refine ⟨a,y,he,ra,ry,an,yn,?_,?_,?_⟩
  · obtain ⟨x,hx0,hx1,hd⟩ := h.alpha
    have hx := (h.wlegal 0).1 hx0
    have aux := he x hx
    simp only [one, hd, ite_eq_left hx0, ite_eq_left hx1, ite_eq_right (h.notri x hx0 hx1),
      mul_one, mul_zero, add_zero] at aux
    linarith only [aux, (hw.1 x hx).2]
  · obtain ⟨x,hx0,hx2,hd⟩ := h.beta
    have hx := (h.wlegal 0).1 hx0
    have hx1 : x ∉ W 1 := fun e => h.notri x hx0 e hx2
    have aux := he x hx
    simp only [one, hd, ite_eq_left hx0, ite_eq_left hx2, ite_eq_right hx1,
      mul_one, mul_zero, add_zero] at aux
    linarith only [aux, (hw.1 x hx).2]
  · obtain ⟨x,hx1,hx2⟩ := h.meet12
    have hx := (h.wlegal 1).1 hx1
    have hx0 : x ∉ W 0 := fun e => h.notri x e hx1 hx2
    have aux := he x hx
    simp only [one, ite_eq_left hx1, ite_eq_left hx2, ite_eq_right hx0, mul_one, mul_zero, add_zero] at aux
    linarith only [aux, (hw.1 x hx).2, mul_nonneg an (h.dbox x hx).1]

end LPData
end
end GCfive

namespace GCfive.LPData

variable {P Q E B : Finset ℕ} {n : ℕ} {D : ℕ → ℝ} {W : Fin 3 → Finset ℕ} {l m : ℝ}
variable (h : LPData P Q E B n D W l m)
include h

theorem totalScore {w : ℕ → ℝ} {a : ℝ} {y : Fin 3 → ℝ} (e : LPSplit E D W w a y) :
    val E B w = a * (2*l + 4*m) + y 0 * m + y 1 * m + y 2 * m := by
  have hs (i : Fin 3) : val E B (one (W i)) = m :=
    (valOne (h.wlegal i).1).trans (h.wscore i)
  have ht : val E B w = a * val E B D + y 0 * val E B (one (W 0)) +
        y 1 * val E B (one (W 1)) + y 2 * val E B (one (W 2)) := by
    unfold val
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => e.eq x (Finset.mem_inter.mp hx).1
  rw [ht, h.dscore, hs, hs, hs]

theorem best :
    valid P Q E n (fun x => D x / 2) ∧ val E B (fun x => D x / 2) = l+2*m := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨hu,hv⟩ := h.dbox x hx
    constructor <;> linarith
  · intro d hd
    simp only [← mul_div_assoc, ← Finset.sum_div, h.dbal d hd, zero_div]
  · unfold val
    rw [← Finset.sum_div]
    change val E B D / 2 = _
    rw [h.dscore]
    ring

theorem scoreBound (u : ℕ → ℝ) (hu : valid P Q E n u) :
    val E B u ≤ l+2*m ∧ (val E B u = l+2*m → ∀ x ∈ E, u x = D x / 2) := by
  obtain ⟨a,y,e⟩ := h.splitValid hu
  have ha : 2*a ≤ 1 := by linarith only [e.c01,e.yn 0,e.yn 1]
  have bound : val E B u ≤ 2*a*l + 2*m := by
    rw [h.totalScore e]
    linarith only [mul_le_mul_of_nonneg_right e.c01 h.mpos.le,
      mul_le_mul_of_nonneg_right e.c02 h.mpos.le, mul_nonneg (e.yn 0) h.mpos.le]
  refine ⟨by linarith only [bound,mul_le_mul_of_nonneg_right ha h.lpos.le],?_⟩
  intro hv
  have hea : 2*a = 1 := by
    refine le_antisymm ha ?_
    exact le_of_mul_le_mul_right (by linarith only [bound,hv] : 1*l ≤ 2*a*l) h.lpos
  have hy0 : y 0 = 0 := by linarith only [e.c01,e.yn 0,e.yn 1,hea]
  have hy1 : y 1 = 0 := by linarith only [e.c01,e.yn 0,e.yn 1,hea]
  have hy2 : y 2 = 0 := by linarith only [e.c02,e.yn 0,e.yn 2,hea]
  have ha' : a = 1/2 := by linarith only [hea]
  intro x hx
  rw [e.eq x hx, ha', hy0, hy1, hy2]
  ring

theorem unique (u : ℕ → ℝ) (hu : valid P Q E n u) (hv : val E B u = l+2*m) :
    ∀ x ∈ E, u x = D x / 2 := (h.scoreBound u hu).2 hv

end GCfive.LPData

namespace GCfive
open scoped Classical

variable {P Q E B : Finset ℕ} {n : ℕ} {D : ℕ → ℝ} {W : Fin 3 → Finset ℕ} {l m : ℝ}

theorem oneExt {U V : Finset ℕ} (hu : U ⊆ E) (hv : V ⊆ E)
    (he : ∀ x ∈ E, one U x = one V x) : U = V := by
  ext x
  by_cases hx : x ∈ E
  · have a := he x hx
    by_cases h₁ : x ∈ U <;> by_cases h₂ : x ∈ V <;> simp [one,h₁,h₂] at a ⊢
  · exact iff_of_false (fun e => hx (hu e)) (fun e => hx (hv e))

theorem oneBit (U : Finset ℕ) (x : ℕ) : one U x = 0 ∨ one U x = 1 := by
  by_cases hx : x ∈ U <;> simp [one,hx]

namespace LPData
variable (h : LPData P Q E B n D W l m)
include h

theorem mem (U : Finset ℕ) : U ∈ family P Q E n ↔ ∃ i, U = W i := by
  constructor
  · intro hu
    obtain ⟨_, ⟨x,hx⟩, hl⟩ := Finset.mem_filter.mp hu
    obtain ⟨a,y,e⟩ := h.splitValid (oneValid hl)
    have ha : a = 0 := by
      obtain ⟨z,_,hz⟩ := e.ra
      rcases (oneBit U z) with h0|h1
      · exact hz.symm.trans h0
      · linarith only [h1,hz,e.c01,e.yn 0,e.yn 1]
    have hy (i : Fin 3) : y i = 0 ∨ y i = 1 := by
      obtain ⟨z,_,hz⟩ := e.ry i
      rw [← hz]
      exact oneBit U z
    rcases hy 0 with e0|e0
    · rcases hy 1 with e1|e1
      · rcases hy 2 with e2|e2
        · have hs := e.eq x (hl.1 hx)
          simp [one,hx,ha,e0,e1,e2] at hs
        · refine ⟨2,oneExt hl.1 (h.wlegal 2).1 (fun z hz => ?_)⟩
          simp [e.eq z hz,ha,e0,e1,e2]
      · have e2 : y 2 = 0 := by linarith only [e1,e.c12,e.yn 2]
        refine ⟨1,oneExt hl.1 (h.wlegal 1).1 (fun z hz => ?_)⟩
        simp [e.eq z hz,ha,e0,e1,e2]
    · have e1 : y 1 = 0 := by linarith only [e0,e.c01,e.an,e.yn 1]
      have e2 : y 2 = 0 := by linarith only [e0,e.c02,e.an,e.yn 2]
      refine ⟨0,oneExt hl.1 (h.wlegal 0).1 (fun z hz => ?_)⟩
      simp [e.eq z hz,ha,e0,e1,e2]
  · rintro ⟨i,rfl⟩
    exact h.table i

theorem image : family P Q E n = Finset.univ.image W := by
  ext U
  simp only [h.mem, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun _ => eq_comm

theorem card : (family P Q E n).card = 3 := by
  rw [h.image, Finset.card_image_of_injective _ h.inj, Finset.card_univ, Fintype.card_fin]

theorem sumThree (F : Finset ℕ → ℝ) :
    (∑ U ∈ family P Q E n, F U) = F (W 0) + F (W 1) + F (W 2) := by
  rw [h.image, Finset.sum_image h.inj.injOn, Fin.sum_univ_three]

theorem cardBound (U : Finset ℕ) (hu : legal P Q E n U) :
    ((U ∩ B).card : ℝ) ≤ m := by
  by_cases hn : U.Nonempty
  · have hf : U ∈ family P Q E n :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu.1,hn,hu⟩
    obtain ⟨i,rfl⟩ := (h.mem U).mp hf
    exact (h.wscore i).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using h.mpos.le

end LPData
end GCfive

namespace GCfive.LPData

variable {P Q E B : Finset ℕ} {n : ℕ} {D : ℕ → ℝ} {W : Fin 3 → Finset ℕ} {l m : ℝ}
variable (h : LPData P Q E B n D W l m)
include h

theorem packTotal (t : Finset ℕ → ℝ) :
    value P Q E B n t = (t (W 0) + t (W 1) + t (W 2)) * m := by
  unfold value
  rw [h.sumThree, h.wscore, h.wscore, h.wscore]
  ring

theorem halfPack : pack P Q E n (fun _ => 1/2) ∧
    value P Q E B n (fun _ => 1/2) = 3*m/2 := by
  refine ⟨⟨fun _ _ => by norm_num, ?_⟩,?_⟩
  · intro x _
    rw [h.sumThree]
    by_cases h0 : x ∈ W 0
    · by_cases h1 : x ∈ W 1
      · norm_num [h0,h1,h.notri x h0 h1]
      · by_cases h2 : x ∈ W 2 <;> norm_num [h0,h1,h2]
    · by_cases h1 : x ∈ W 1 <;> by_cases h2 : x ∈ W 2 <;> norm_num [h0,h1,h2]
  · rw [h.packTotal]
    ring

theorem packBound (t : Finset ℕ → ℝ) (ht : pack P Q E n t) :
    value P Q E B n t ≤ 3*m/2 := by
  have c01 : t (W 0) + t (W 1) ≤ 1 := by
    obtain ⟨x,hx0,hx1,_⟩ := h.alpha
    have he := ht.2 x ((h.wlegal 0).1 hx0)
    rw [h.sumThree] at he
    simpa only [ite_eq_left hx0,ite_eq_left hx1,ite_eq_right (h.notri x hx0 hx1),add_zero] using he
  have c02 : t (W 0) + t (W 2) ≤ 1 := by
    obtain ⟨x,hx0,hx2,_⟩ := h.beta
    have hx1 : x ∉ W 1 := fun e => h.notri x hx0 e hx2
    have he := ht.2 x ((h.wlegal 0).1 hx0)
    rw [h.sumThree] at he
    simpa only [ite_eq_left hx0,ite_eq_right hx1,ite_eq_left hx2,add_zero] using he
  have c12 : t (W 1) + t (W 2) ≤ 1 := by
    obtain ⟨x,hx1,hx2⟩ := h.meet12
    have hx0 : x ∉ W 0 := fun e => h.notri x e hx1 hx2
    have he := ht.2 x ((h.wlegal 1).1 hx1)
    rw [h.sumThree] at he
    simpa only [ite_eq_right hx0,ite_eq_left hx1,ite_eq_left hx2,zero_add] using he
  rw [h.packTotal]
  have u : t (W 0) + t (W 1) + t (W 2) ≤ 3/2 := by linarith only [c01,c02,c12]
  exact (mul_le_mul_of_nonneg_right u h.mpos.le).trans_eq (by ring)

theorem optimal : opt P Q E B n (l+2*m) (3*m/2) m :=
  ⟨⟨_,h.best⟩,fun u hu => (h.scoreBound u hu).1,
    ⟨_,h.halfPack⟩,h.packBound,⟨W 0,h.wlegal 0,h.wscore 0⟩,h.cardBound⟩

end GCfive.LPData

-- Reused from the same project’s proof of L-triangle-log-saving-gq01.
namespace GQ1
open scoped Classical

noncomputable def extW (E : Finset ℕ) (w : ℕ → ℝ) (z : ℤ) : ℝ :=
  if ∃ x ∈ E, z = (x:ℤ) then w z.toNat else 0

def Sym (P : Finset ℕ) (s : ℕ) (W : ℤ → ℝ) :=
  ∀ d : ℤ, (∑ p ∈ P, W ((p:ℤ)+d)) = ∑ p ∈ P, W ((p:ℤ)+((s:ℤ)-d))

end GQ1

namespace GQ1
open scoped Classical

theorem extWsum (E : Finset ℕ) (w : ℕ → ℝ) (z : ℤ) :
    extW E w z = ∑ x ∈ E, if z = (x:ℤ) then w x else 0 := by
  unfold extW
  split_ifs with h
  · obtain ⟨x,hx,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx (fun y _ hy =>
      ite_eq_right (by omega : (x:ℤ) ≠ (y:ℤ)))]
    simp
  · exact (Finset.sum_eq_zero (fun x hx => ite_eq_right (fun he => h ⟨x,hx,he⟩))).symm

private theorem sumAbs (E P : Finset ℕ) (w : ℕ → ℝ) {d : ℕ} (hd : 0 < d) :
    (∑ x ∈ E, ((P.filter fun p => Nat.dist p x = d).card:ℝ) * w x) =
    (∑ p ∈ P, extW E w ((p:ℤ)+d)) + (∑ p ∈ P, extW E w ((p:ℤ)+(-(d:ℤ)))) := by
  simp only [extWsum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := P)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_boole, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Nat.dist
  split_ifs <;> first | omega | simp

theorem balance {P Q E : Finset ℕ} {n s : ℕ} (hs : 0 < s)
    (hq : Q = P.image (fun x => x+s)) (hb : P ∪ Q ∪ E ⊆ Finset.Icc 0 n)
    (w : ℕ → ℝ) :
    (∀ d ∈ Finset.Icc 1 n, ∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      ((Q.filter fun q => Nat.dist q x = d).card:ℝ)) * w x = 0) ↔ Sym P s (extW E w) := by
  subst Q
  let r (z : ℤ) := ∑ p ∈ P, extW E w ((p:ℤ) + z)
  have sh (z : ℤ) :
      ∑ q ∈ P.image (fun x => x+s), extW E w ((q:ℤ) + z) = r (s+z) := by
    rw [Finset.sum_image (fun _ _ _ _ eq => Nat.add_right_cancel eq)]
    simp only [r, Nat.cast_add, add_assoc]
  have expr (d : ℕ) (hd : 0 < d) :
      (∑ x ∈ E, (((P.filter fun p => Nat.dist p x = d).card:ℝ) -
      (((P.image fun x => x+s).filter fun q => Nat.dist q x = d).card:ℝ)) * w x)
      = r d + r (-d) - (r (s + (d:ℤ)) + r (s - (d:ℤ))) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sumAbs E P w hd, sumAbs E _ w hd, sh, sh, sub_eq_add_neg (s:ℤ)]
  constructor
  · intro hh
    have pos (d : ℕ) (hd : 0 < d) : r d = r (s-(d:ℤ)) := by
      suffices ∀ k : ℕ, ∀ j : ℕ, 0 < j → n < j+k → r j = r (s-(j:ℤ)) by
        exact this n d hd (by omega)
      intro k
      induction k with
      | zero =>
        intro j _ hj
        have zero (z : ℤ) (hz : ∀ p ∈ P, ∀ x ∈ E, (p:ℤ)+z ≠ (x:ℤ)) : r z = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          unfold extW
          exact ite_eq_right (fun ⟨x,hx,he⟩ => hz p hp x hx he)
        rw [zero j, zero (s-(j:ℤ))]
        · intro p hp x _
          have := (Finset.mem_Icc.mp (hb (Finset.mem_union_left _
            (Finset.mem_union_right P (Finset.mem_image_of_mem (fun x => x+s) hp))))).2
          omega
        · intro p _ x hx
          have := (Finset.mem_Icc.mp (hb (Finset.mem_union_right _ hx))).2
          omega
      | succ k ih =>
        intro j hj hle
        by_cases l : j ≤ n
        · have eq := hh j (Finset.mem_Icc.mpr ⟨hj,l⟩)
          rw [expr j hj] at eq
          have eq' := ih (s+j) (by omega) (by omega)
          rw [Nat.cast_add, show (s:ℤ) - (s + (j:ℤ)) = -(j:ℤ) by omega] at eq'
          linarith
        exact ih j hj (by omega)
    intro z
    change r z = r (s-z)
    by_cases hz : 0 < z
    · simpa [Int.toNat_of_nonneg (le_of_lt hz)] using pos z.toNat (by omega)
    have h : 0 < (s:ℤ)-z := by omega
    simpa [Int.toNat_of_nonneg (le_of_lt h)] using (pos ((s:ℤ)-z).toNat (by omega)).symm
  · intro hv d hd
    rw [expr d (Finset.mem_Icc.mp hd).1]
    change ∀ z : ℤ, r z = r (s-z) at hv
    rw [hv d, hv (-(d:ℤ)), sub_neg_eq_add, add_comm, sub_self]

end GQ1

namespace GCfive

abbrev Axis (k : ℕ) := Fin 3 × Fin k
abbrev X (k : ℕ) := Axis k → ℤ
abbrev Side := Fin 4 → ℤ
abbrev Space (k : ℕ) := ℤ × Side × X k

def unitQ (i : Fin 4) : Side := Pi.single i 1

def signs : Finset ℤ := {-1,1}

def rays : Finset Side :=
  Finset.univ.biUnion fun i : Fin 4 => ({unitQ i, -unitQ i} : Finset Side)

def cVec (k : ℕ) (i : Fin 4) : X k := fun a => if i.val = a.1.val then 3 else 1

def box {k : ℕ} (r : X k) (δ : Bool) : Finset (X k) :=
  Fintype.piFinset fun a => if δ then {-r a,0,r a} else {-r a,r a}

def box2 (k : ℕ) (i : Fin 4) : Finset (X k) := box (cVec k i) false

def box3 (k : ℕ) (i : Fin 4) : Finset (X k) := box (cVec k i + 1) true

def tags : Finset ℤ := {1,2,4,8,16,32}

end GCfive

namespace GCfive

abbrev Foot := ℤ × Side

def feet : Finset Foot := {(1,0),(2,0),(4,0),
  (8,unitQ 3),(8,-unitQ 3),(8,-unitQ 0),(8,-unitQ 1),
  (16,unitQ 3),(16,-unitQ 3),(16,-unitQ 0),(16,-unitQ 2),
  (32,-unitQ 1),(32,-unitQ 2)}

def offset (k : ℕ) (q : Side) : X k :=
  if q = 0 then 0 else if q = unitQ 3 then 1 else if q = -unitQ 3 then -1 else
  if q = -unitQ 0 then cVec k 0 else if q = -unitQ 1 then cVec k 1 else cVec k 2

def fiber (k : ℕ) (i : Fin 4) (p : Foot) : Finset (X k) :=
  (if p.1 = 2 ∨ p.1 = 4 then box3 k i else box2 k i).image fun x => offset k p.2 + x

def plane (k : ℕ) (i : Fin 4) : Finset (Space k) :=
  feet.biUnion fun p => (fiber k i p).image fun x => (p.1,p.2,x)

def ray (k : ℕ) (i : Fin 4) : Space k := (0,unitQ i,0)

def pos (k : ℕ) (i : Fin 4) : Finset (Space k) :=
  (plane k i).image fun v => v + ray k i

def negs (k : ℕ) (i : Fin 4) : Finset (Space k) :=
  (plane k i).image fun v => v - ray k i

def band (k : ℕ) (i : Fin 4) := pos k i ∪ negs k i

def unionE (k : ℕ) := Finset.univ.biUnion fun i => band k i

def slab (k : ℕ) (t : ℤ) (q : Side) : Finset (X k) :=
  if (t,q) ∈ feet then fiber k 3 (t,q) else ∅

def wExt {k : ℕ} (F : Finset (Space k)) (z : Space k) : ℝ :=
  if z ∈ F then 1 else 0

def corrSym {k : ℕ} (w : Space k → ℝ) : Prop :=
  ∀ z, (∑ p ∈ plane k 3, w (p+z)) = ∑ p ∈ plane k 3, w (p-z)

end GCfive

namespace GCfive

variable {k : ℕ}

theorem mem_plane (i : Fin 4) (t : ℤ) (q : Side) (x : X k) :
    (t,q,x) ∈ plane k i ↔ (t,q) ∈ feet ∧ x ∈ fiber k i (t,q) := by
  constructor
  · intro h
    obtain ⟨⟨t',q'⟩,hp,hh⟩ := Finset.mem_biUnion.mp h
    obtain ⟨v,hv,h⟩ := Finset.mem_image.mp hh
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact ⟨hp,hv⟩
  · rintro ⟨hp,hv⟩
    exact Finset.mem_biUnion.mpr ⟨(t,q),hp,Finset.mem_image.mpr ⟨x,hv,rfl⟩⟩

theorem mem_pos (i : Fin 4) (v : Space k) : v ∈ pos k i ↔ v - ray k i ∈ plane k i := by
  rw [pos, Finset.mem_image]
  exact ⟨by rintro ⟨w,hw,rfl⟩; simpa using hw, fun h => ⟨_,h,sub_add_cancel _ _⟩⟩

theorem mem_negs (i : Fin 4) (v : Space k) : v ∈ negs k i ↔ v + ray k i ∈ plane k i := by
  rw [negs, Finset.mem_image]
  exact ⟨by rintro ⟨w,hw,rfl⟩; simpa using hw, fun h => ⟨_,h,add_sub_cancel_right _ _⟩⟩

theorem mem_pos3 (i : Fin 4) (t : ℤ) (q : Side) (x : X k) :
    (t,q,x) ∈ pos k i ↔ (t,q-unitQ i) ∈ feet ∧ x ∈ fiber k i (t,q-unitQ i) := by
  rw [mem_pos]
  change (t-0,q-unitQ i,x-0) ∈ plane k i ↔ _
  rw [sub_zero,sub_zero,mem_plane]

theorem mem_negs3 (i : Fin 4) (t : ℤ) (q : Side) (x : X k) :
    (t,q,x) ∈ negs k i ↔ (t,q+unitQ i) ∈ feet ∧ x ∈ fiber k i (t,q+unitQ i) := by
  rw [mem_negs]
  change (t+0,q+unitQ i,x+0) ∈ plane k i ↔ _
  rw [add_zero,add_zero,mem_plane]

def early : Finset ℤ := {1,2,4}

theorem early_feet {t : ℤ} (ht : t ∈ early) (q : Side) :
    (t,q) ∈ feet ↔ q = 0 := by
  have he : ∀ p ∈ feet, p.1 ∈ early → p.2 = 0 := by decide +kernel
  have hb : ∀ s ∈ early, (s,(0 : Side)) ∈ feet := by decide +kernel
  exact ⟨fun h => he (t,q) h ht, by rintro rfl; exact hb t ht⟩

theorem ray_unique : ∀ i j : Fin 4, unitQ i = unitQ j → i = j := by decide +kernel

theorem ray_ne : ∀ i j : Fin 4, unitQ i ≠ -unitQ j := by decide +kernel

theorem ray_ind {i j : Fin 4} {q : Side} (h : q = unitQ i ∨ q = -unitQ i)
    (g : q = unitQ j ∨ q = -unitQ j) : i = j := by
  rcases h with rfl|rfl <;> rcases g with g|g
  · exact ray_unique _ _ g
  · exact (ray_ne i j g).elim
  · exact (ray_ne j i g.symm).elim
  · exact ray_unique _ _ (neg_injective g)

theorem early_band {t : ℤ} (ht : t ∈ early) (i : Fin 4) (q : Side) (x : X k) :
    (t,q,x) ∈ band k i ↔
      (q = unitQ i ∨ q = -unitQ i) ∧ x ∈ fiber k i (t,0) := by
  rw [band, Finset.mem_union, mem_pos3, mem_negs3, early_feet ht, early_feet ht]
  constructor
  · rintro (⟨h,g⟩|⟨h,g⟩)
    · rw [h] at g
      exact ⟨.inl (sub_eq_zero.mp h),g⟩
    · rw [h] at g
      exact ⟨.inr (eq_neg_of_add_eq_zero_left h),g⟩
  · rintro ⟨rfl|rfl,g⟩
    · left; rw [sub_self]; exact ⟨rfl,g⟩
    · right; rw [neg_add_cancel]; exact ⟨rfl,g⟩

theorem early_union {t : ℤ} (ht : t ∈ early) (q : Side) (x : X k) :
    (t,q,x) ∈ unionE k ↔ ∃ i, (q = unitQ i ∨ q = -unitQ i) ∧ x ∈ fiber k i (t,0) := by
  simp only [unionE,Finset.mem_biUnion,Finset.mem_univ,true_and,early_band ht]

theorem early_fiber {t : ℤ} (ht : t ∈ early) (i : Fin 4) (q : Side)
    (hq : q = unitQ i ∨ q = -unitQ i) (x : X k) :
    (t,q,x) ∈ unionE k ↔ x ∈ fiber k i (t,0) := by
  rw [early_union ht]
  constructor
  · rintro ⟨j,hj,hx⟩
    rwa [ray_ind hq hj]
  · exact fun h => ⟨i,hq,h⟩

theorem anchorE (i : Fin 4) (q : Side) (hq : q = unitQ i ∨ q = -unitQ i) (x : X k) :
    ((1,q,x) ∈ unionE k ↔ x ∈ box2 k i) ∧
    ((2,q,x) ∈ unionE k ↔ x ∈ box3 k i) ∧
    ((4,q,x) ∈ unionE k ↔ x ∈ box3 k i) := by
  rw [early_fiber (by decide : (1 : ℤ) ∈ early) i q hq x,
    early_fiber (by decide : (2 : ℤ) ∈ early) i q hq x,
    early_fiber (by decide : (4 : ℤ) ∈ early) i q hq x]
  norm_num [fiber, offset]

end GCfive

namespace GCfive

abbrev Digit (k : ℕ) := Fin k → Fin 3

def drift {k : ℕ} (i : Fin 3) (a : Digit k) : X k :=
  fun u => if u.1 = i then (((a u.2).val : ℤ)-1)*2 else 0

def taps (k : ℕ) : Finset (Space k) :=
  Finset.univ.biUnion fun i : Fin 3 => Finset.univ.biUnion fun a : Digit k =>
    ({(0,unitQ i.castSucc,drift i a),(0,-unitQ i.castSucc,drift i a)} : Finset (Space k))

def baseSet (k : ℕ) : Finset (Space k) := insert 0 (plane k 3 ∪ unionE k ∪ taps k)

def sumSet (k : ℕ) : Finset (Space k) :=
  ((baseSet k) ×ˢ (baseSet k)).image (fun p => p.1 + p.2)

def digitVal {k : ℕ} (R : ℕ) (i : Fin 3) (a : Digit k) : ℤ :=
  ∑ j : Fin k, (((a j).val:ℤ)-1)*2*(R:ℤ)^(i.val*k+j.val)

structure Grid (k : ℕ) where
  R : ℕ
  hR : 200*3^k ≤ R
  e : Space k →+ ℤ
  sep : Set.InjOn e (↑(sumSet k))
  ep : ∀ (i : Fin 4), e (ray k i) = (R:ℤ)^(3*k+i.val)
  et : ∀ i (a : Digit k), e (0,0,drift i a) = digitVal R i a
  K : ℕ
  small : ∀ x ∈ baseSet k, 4*|e x| < K

namespace Grid
variable {k : ℕ} (G : Grid k)

def put (j : ℕ) (x : Space k) : ℕ := ((j : ℤ)*G.K + G.e x).toNat

def p := (plane k 3).image (G.put 1)
def q := G.p.image (fun x => x + 2*G.K)
def ee := (unionE k).image (G.put 2)
def w (i : Fin 3) := (band k i.castSucc).image (G.put 2)
def dp := (pos k 3).image (G.put 2)
def dn := (negs k 3).image (G.put 2)
def d (x : ℕ) := one G.dp x + one G.dn x
def nn := 4*G.K

end Grid
end GCfive

namespace GCfive
variable {k : ℕ} {i : Fin 4} {x y : Space k}

theorem baseZ (k : ℕ) : (0 : Space k) ∈ baseSet k := Finset.mem_insert_self _ _

theorem baseP {v : Space k} (h : v ∈ plane k 3) : v ∈ baseSet k :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))

theorem baseE {v : Space k} (h : v ∈ unionE k) : v ∈ baseSet k :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h))

theorem baseT {v : Space k} (h : v ∈ taps k) : v ∈ baseSet k :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _ h)

theorem bandE (k : ℕ) (i : Fin 4) : band k i ⊆ unionE k :=
  fun _ h => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩

theorem posE (k : ℕ) (i : Fin 4) : pos k i ⊆ unionE k :=
  fun _ h => bandE k i (Finset.mem_union_left _ h)

theorem negE (k : ℕ) (i : Fin 4) : negs k i ⊆ unionE k :=
  fun _ h => bandE k i (Finset.mem_union_right _ h)

theorem addSum (hx : x ∈ baseSet k) (hy : y ∈ baseSet k) : x+y ∈ sumSet k :=
  Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem baseSum (hx : x ∈ baseSet k) : x ∈ sumSet k := by
  simpa using addSum hx (baseZ k)

namespace Grid
variable (G : Grid k)

theorem kpos : 0 < G.K := by
  have := G.small 0 (baseZ k)
  rw [map_zero,abs_zero] at this
  omega

theorem esep (hx : x ∈ baseSet k) (hy : y ∈ baseSet k) (he : G.e x = G.e y) :
    x = y := G.sep (baseSum hx) (baseSum hy) he

theorem esum {z t : Space k} (hx : x ∈ baseSet k) (hy : y ∈ baseSet k)
    (hz : z ∈ baseSet k) (ht : t ∈ baseSet k)
    (he : G.e x + G.e y = G.e z + G.e t) : x+y = z+t :=
  G.sep (addSum hx hy) (addSum hz ht) (by rwa [map_add,map_add])

theorem put_eq {j : ℕ} (hj : 1 ≤ j) (hx : x ∈ baseSet k) :
    (G.put j x : ℤ) = (j:ℤ)*G.K + G.e x := by
  apply Int.toNat_of_nonneg
  have := G.small x hx
  have hl := Nat.mul_le_mul_right G.K hj
  rw [one_mul] at hl
  have h : (G.K:ℤ) ≤ (j:ℤ)*G.K := by exact_mod_cast hl
  have := neg_le_abs (G.e x)
  have := G.small x hx
  omega

theorem pinj {j : ℕ} (hj : 1 ≤ j) : Set.InjOn (G.put j) (↑(baseSet k)) := by
  intro v hv u hu he
  apply G.esep hv hu
  have h := congrArg (fun n : ℕ => (n:ℤ)) he
  change (G.put j v : ℤ) = G.put j u at h
  rw [G.put_eq hj hv, G.put_eq hj hu] at h
  exact add_left_cancel h

theorem image_mem {j : ℕ} (hj : 1 ≤ j) {F : Finset (Space k)} (hf : F ⊆ baseSet k)
    (hx : x ∈ baseSet k) : G.put j x ∈ F.image (G.put j) ↔ x ∈ F := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
    rwa [← G.pinj hj (hf hz) hx he]
  · exact fun h => Finset.mem_image_of_mem _ h

theorem wsub (i : Fin 3) : G.w i ⊆ G.ee := Finset.image_subset_image (bandE k _)

theorem dpsub : G.dp ⊆ G.ee := Finset.image_subset_image (posE k _)
theorem dnsub : G.dn ⊆ G.ee := Finset.image_subset_image (negE k _)

end Grid
end GCfive

namespace GCfive
variable {k : ℕ}

theorem cancelBox {F : Finset (X k)} (hf : F.Nonempty) {u : X k → ℝ}
    (hu : (Function.support u).Finite) (he : ∀ z : X k, ∑ x ∈ F, u (z-x) = 0) :
    ∀ z, u z = 0 := by
  let c : X k →₀ ℝ := Finsupp.onFinset F (fun x => if x ∈ F then 1 else 0)
    (by
      intro x hx
      by_contra h
      exact hx (ite_eq_right h))
  let v := Finsupp.ofSupportFinite u hu
  have hs : c.support = F := by
    ext x
    simp [c, Finsupp.mem_support_iff]
  have hc : AddMonoidAlgebra.ofCoeff c ≠ 0 := by
    intro h
    have hne : c ≠ 0 := Finsupp.support_nonempty_iff.mp (hs.symm ▸ hf)
    exact hne (congrArg AddMonoidAlgebra.coeff h)
  have hv : AddMonoidAlgebra.ofCoeff c * AddMonoidAlgebra.ofCoeff v = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro z
    rw [AddMonoidAlgebra.coeff_mul_apply_left, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.sum,
      hs, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← he z]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : c x = 1 := ite_eq_left hx
    rw [hx', one_mul, add_comm, ← sub_eq_add_neg]
    rfl
  have hz : v = 0 := congrArg AddMonoidAlgebra.coeff ((mul_eq_zero_iff_left hc).mp hv)
  intro z
  change v z = 0
  rw [hz,Finsupp.zero_apply]

theorem sliceFinite {w : Space k → ℝ} (hs : ∀ x, x ∉ unionE k → w x = 0) (t : ℤ) (q : Side) :
    (Function.support fun z => w (t,q,z)).Finite := by
  refine ((unionE k).image fun p => p.2.2).finite_toSet.subset ?_
  intro z hz
  exact Finset.mem_image.mpr ⟨(t,q,z), by_contra fun h => hz (hs (t,q,z) h), rfl⟩

theorem box2Nonempty (k : ℕ) (i : Fin 4) : (box2 k i).Nonempty := by
  exact ⟨cVec k i, Fintype.mem_piFinset.mpr (fun j => by simp)⟩

theorem box3Nonempty (k : ℕ) (i : Fin 4) : (box3 k i).Nonempty := by
  exact ⟨0, Fintype.mem_piFinset.mpr (fun j => by simp)⟩

private theorem crossTag : ∀ p ∈ feet, p.1 ∈ tags := by decide +kernel

theorem planeTag {p : Space k} {i : Fin 4} (h : p ∈ plane k i) : p.1 ∈ tags := by
  obtain ⟨t,q,x⟩ := p
  exact crossTag (t,q) ((mem_plane i t q x).mp h).1

theorem unionTag {p : Space k} (h : p ∈ unionE k) : p.1 ∈ tags := by
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,q,x⟩ := p
  rcases Finset.mem_union.mp hi with hpos | hneg
  · exact crossTag _ ((mem_pos3 i t q x).mp hpos).1
  · exact crossTag _ ((mem_negs3 i t q x).mp hneg).1

theorem tagDifference :
    ∀ a ∈ tags, ∀ b ∈ tags, a ≠ b → ∀ t ∈ tags, ∀ s ∈ tags,
      s - t = b - a → t = a ∧ s = b := by
  decide +kernel

private theorem earlyTag : ∀ t ∈ early, t ∈ tags := by decide +kernel

private def crossFiber (k : ℕ) (t : ℤ) : Finset (X k) :=
  if t = 2 ∨ t = 4 then box3 k 3 else box2 k 3

private theorem crossMem {t : ℤ} (ht : t ∈ early) (q : Side) (x : X k) :
    (t,q,x) ∈ plane k 3 ↔ q = 0 ∧ x ∈ crossFiber k t := by
  rw [mem_plane, early_feet ht]
  refine and_congr_right fun hq => ?_
  subst q
  simp [fiber, offset, crossFiber]

theorem negBox {r : X k} {δ : Bool} {x : X k} (hx : x ∈ box r δ) : -x ∈ box r δ := by
  rw [box, Fintype.mem_piFinset] at hx ⊢
  intro a
  have ha := hx a
  cases δ
  · simp only [Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_singleton,
      Pi.neg_apply] at ha ⊢
    rcases ha with h | h <;> simp [h]
  · simp only [ite_true, Finset.mem_insert, Finset.mem_singleton, Pi.neg_apply] at ha ⊢
    rcases ha with h | h | h <;> simp [h]

private theorem negCrossFiber {t : ℤ} {x : X k} (hx : x ∈ crossFiber k t) :
    -x ∈ crossFiber k t := by
  unfold crossFiber at hx ⊢
  split_ifs at hx ⊢ <;> exact negBox hx

private theorem planeAtEarly {a : ℤ} (ha : a ∈ early) (f : Space k → ℝ)
    (hz : ∀ p ∈ plane k 3, p.1 ≠ a → f p = 0) :
    (∑ p ∈ plane k 3, f p) = ∑ x ∈ crossFiber k a, f (a,0,x) := by
  let emb : X k → Space k := fun x => (a,0,x)
  have hi : Set.InjOn emb ↑(crossFiber k a) :=
    fun _ _ _ _ he => congrArg (fun p : Space k => p.2.2) he
  have hsub : (crossFiber k a).image emb ⊆ plane k 3 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (crossMem ha 0 x).mpr ⟨rfl,hx⟩
  rw [← Finset.sum_image (f := f) hi]
  symm
  refine Finset.sum_subset hsub ?_
  rintro ⟨t,q,x⟩ hp hn
  apply hz _ hp
  change t ≠ a
  intro he
  subst t
  obtain ⟨rfl,hx⟩ := (crossMem ha q x).mp hp
  exact hn (Finset.mem_image.mpr ⟨x,hx,rfl⟩)

private theorem crossForward {w : Space k → ℝ} (hs : ∀ x, x ∉ unionE k → w x = 0)
    {a b : ℤ} (ha : a ∈ early) (hb : b ∈ tags) (hab : a ≠ b)
    (q : Side) (z : X k) :
    (∑ p ∈ plane k 3, w (p+(b-a,q,z))) = ∑ x ∈ crossFiber k a, w (b,q,z-x) := by
  have hz (p : Space k) (hp : p ∈ plane k 3) (hne : p.1 ≠ a) :
      w (p+(b-a,q,z)) = 0 := by
    apply hs
    intro he
    have ht : p.1 + (b-a) ∈ tags := unionTag he
    exact hne (tagDifference a (earlyTag a ha) b hb hab p.1 (planeTag hp)
      _ ht (by omega)).1
  rw [planeAtEarly ha (fun p => w (p+(b-a,q,z))) hz]
  refine Finset.sum_bij' (fun x _ => -x) (fun x _ => -x) (fun _ h => negCrossFiber h)
    (fun _ h => negCrossFiber h) (fun x _ => neg_neg x) (fun x _ => neg_neg x) ?_
  intro x _
  change w (a+(b-a),0+q,x+z) = w (b,q,z - -x)
  rw [show a+(b-a) = b by omega, zero_add, sub_neg_eq_add, add_comm x z]

private theorem crossBackwardTag {a b : ℤ} (ha : a ∈ tags) (hb : b ∈ tags) (hab : a ≠ b)
    {p : Space k} (hp : p ∈ plane k 3) {q : Side} {z : X k}
    (h : p-(b-a,q,z) ∈ unionE k) :
    (p-(b-a,q,z)).1 = a ∧ p.1 = b := by
  apply tagDifference a ha b hb hab _ (unionTag h) _ (planeTag hp)
  change p.1 - (p.1 - (b-a)) = b-a
  omega

private theorem crossAt {w : Space k → ℝ} (hs : ∀ x, x ∉ unionE k → w x = 0)
    (hc : corrSym w) {a b : ℤ} (ha : a ∈ early) (hb : b ∈ early) (hab : a ≠ b)
    (q : Side) (z : X k) :
    (∑ x ∈ crossFiber k a, w (b,q,z-x)) = ∑ x ∈ crossFiber k b, w (a,-q,x-z) := by
  have hz (p : Space k) (hp : p ∈ plane k 3) (hne : p.1 ≠ b) :
      w (p-(b-a,q,z)) = 0 := by
    apply hs
    intro he
    exact hne (crossBackwardTag (earlyTag a ha) (earlyTag b hb) hab hp he).2
  rw [← crossForward hs ha (earlyTag b hb) hab q z, hc,
    planeAtEarly hb (fun p => w (p-(b-a,q,z))) hz]
  refine Finset.sum_congr rfl fun x _ => ?_
  change w (b-(b-a),0-q,x-z) = w (a,-q,x-z)
  rw [sub_sub_cancel, zero_sub]

theorem cross21 {w : Space k → ℝ} (hs : ∀ x, x ∉ unionE k → w x = 0)
    (hc : corrSym w) (q : Side) (z : X k) :
    (∑ x ∈ box2 k 3, w (2,q,z-x)) = ∑ x ∈ box3 k 3, w (1,-q,x-z) :=
  crossAt hs hc (a := 1) (b := 2) (by decide) (by decide) (by decide) q z

theorem cross41 {w : Space k → ℝ} (hs : ∀ x, x ∉ unionE k → w x = 0)
    (hc : corrSym w) (q : Side) (z : X k) :
    (∑ x ∈ box2 k 3, w (4,q,z-x)) = ∑ x ∈ box3 k 3, w (1,-q,x-z) :=
  crossAt hs hc (a := 1) (b := 4) (by decide) (by decide) (by decide) q z

theorem cross42 {w : Space k → ℝ} (hs : ∀ x, x ∉ unionE k → w x = 0)
    (hc : corrSym w) (q : Side) (z : X k) :
    (∑ x ∈ box3 k 3, w (4,q,z-x)) = ∑ x ∈ box3 k 3, w (2,-q,x-z) :=
  crossAt hs hc (a := 2) (b := 4) (by decide) (by decide) (by decide) q z

theorem residual {w : Space k → ℝ} (hs : ∀ x, x ∉ unionE k → w x = 0)
    (hc : corrSym w) (ha : ∀ q z, w (1,q,z) = 0) : ∀ x, w x = 0 := by
  rintro ⟨t,q,x⟩
  by_cases h : (t,q,x) ∈ unionE k
  · by_cases he : t = 1
    · exact he.symm ▸ ha q x
    have ht : t ∈ tags := unionTag h
    refine cancelBox (box2Nonempty k 3) (sliceFinite hs t q) ?_ x
    intro z
    change (∑ y ∈ crossFiber k 1, w (t,q,z-y)) = 0
    rw [← crossForward hs (by decide : (1:ℤ) ∈ early) ht (Ne.symm he) q z, hc]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hv : p-(t-1,q,z) ∈ unionE k
    · have htag := (crossBackwardTag (by decide : (1:ℤ) ∈ tags) ht (Ne.symm he) hp hv).1
      let v := p - (t-1,q,z)
      change v.1 = 1 at htag
      change w (v.1,v.2.1,v.2.2) = 0
      rw [htag, ha]
    · exact hs _ hv
  · exact hs _ h

end GCfive

namespace GCfive

theorem lineEq {r : ℤ} (hr : r = 1 ∨ r = 3) (f g : ℤ → ℝ)
    (hf : ∀ z, f z ≠ 0 → z = -r ∨ z = r)
    (hg : ∀ z, g z ≠ 0 → z = -(r+1) ∨ z = 0 ∨ z = r+1)
    (he : ∀ t, g (t+1) + g (t-1) = f (t+2) + (f t + f (t-2))) :
    f (-r) = f r := by
  have fo (z : ℤ) (h₁ : z ≠ -r) (h₂ : z ≠ r) : f z = 0 := by
    by_contra hn
    exact (hf z hn).elim h₁ h₂
  have go (z : ℤ) (h₁ : z ≠ -(r+1)) (h₂ : z ≠ 0) (h₃ : z ≠ r+1) : g z = 0 := by
    by_contra hn
    exact (hg z hn).elim h₁ (fun h => h.elim h₂ h₃)
  have e₁ := he (-1)
  have e₂ := he 1
  have e₃ := he (-3)
  have e₄ := he 3
  rcases hr with h | h
  · subst r
    norm_num at e₁ e₂ e₃ e₄ ⊢
    rw [fo (-3) (by decide) (by decide)] at e₁
    rw [fo 3 (by decide) (by decide)] at e₂
    rw [go (-4) (by decide) (by decide) (by decide),fo (-3) (by decide) (by decide),
        fo (-5) (by decide) (by decide)] at e₃
    rw [go 4 (by decide) (by decide) (by decide),fo 5 (by decide) (by decide),
        fo 3 (by decide) (by decide)] at e₄
    linarith
  subst r
  norm_num at e₁ e₂ ⊢
  rw [go (-2) (by decide) (by decide) (by decide),fo (-1) (by decide) (by decide),
    fo 1 (by decide) (by decide)] at e₁
  rw [go 2 (by decide) (by decide) (by decide),fo (-1) (by decide) (by decide),
    fo 1 (by decide) (by decide)] at e₂
  linarith

end GCfive

namespace GCfive

theorem bx2Mem {k : ℕ} {i : Fin 4} {x : X k} :
    x ∈ box2 k i ↔ ∀ j, x j = -(cVec k i j) ∨ x j = cVec k i j := by
  simp [box2,box,Fintype.mem_piFinset]

theorem bx3Mem {k : ℕ} {i : Fin 4} {x : X k} :
    x ∈ box3 k i ↔ ∀ j, x j = -(cVec k i j + 1) ∨ x j = 0 ∨ x j = cVec k i j + 1 := by
  simp [box3,box,Fintype.mem_piFinset]

theorem axisRadius {k : ℕ} (i : Fin 4) (j : Axis k) :
    cVec k i j = 1 ∨ cVec k i j = 3 := by
  unfold cVec
  split <;> simp

theorem axisD {k : ℕ} (j : Axis k) : cVec k 3 j = 1 := by
  unfold cVec
  rw [ite_eq_right]
  exact (show 3 ≠ j.1.val by omega)

theorem boxFlip {k : ℕ} {i : Fin 4} (f : X k → ℝ)
    (hee : ∀ x ∈ box2 k i, ∀ j : Axis k,
      f (Function.update x j (-cVec k i j)) = f (Function.update x j (cVec k i j))) :
    ∀ x ∈ box2 k i, ∀ y ∈ box2 k i, f x = f y := by
  have aux (S : Finset (Axis k)) (x : X k) (hx : x ∈ box2 k i)
      (y : X k) (hy : y ∈ box2 k i) (h : ∀ j, j ∉ S → x j = y j) : f x = f y := by
    induction S using Finset.induction_on generalizing x with
    | empty =>
      have he : x = y := funext fun j => h j (Finset.notMem_empty _)
      exact congrArg f he
    | @insert j S hj ih =>
      let z := Function.update x j (y j)
      have hz : z ∈ box2 k i := by
        refine bx2Mem.mpr fun a => ?_
        by_cases hi : a = j
        · subst a
          simpa only [z,Function.update_self] using bx2Mem.mp hy j
        simpa only [z,Function.update_of_ne hi] using bx2Mem.mp hx a
      have hz' : ∀ a, a ∉ S → z a = y a := by
        intro a ha
        by_cases h' : a = j
        · subst a
          exact Function.update_self _ _ _
        exact (Function.update_of_ne h' _ _).trans (h a (by simp [ha,h']))
      refine Eq.trans ?_ (ih z hz hz')
      have H : f (Function.update x j (x j)) = f (Function.update x j (y j)) := by
        rcases bx2Mem.mp hx j with h₁ | h₁ <;>
          rcases bx2Mem.mp hy j with h₂ | h₂ <;> rw [h₁,h₂] <;>
          first | exact hee x hx j | exact (hee x hx j).symm
      rw [Function.update_eq_self] at H
      exact H
  exact fun x hx y hy => aux Finset.univ x hx y hy (by simp)

end GCfive

namespace GCfive
variable {k : ℕ}

theorem axisSum (A : Finset (X k)) (L : Finset ℤ)
    (hc : ∀ u, u ∈ A ↔ ∀ a, u a ∈ L)
    (f : X k → ℝ) (j : Axis k) (t : ℤ) (z r : X k) (hr : r ∈ A)
    (hz : ∀ u ∈ A, f (Function.update z j t - u) ≠ 0 → ∀ a, a ≠ j → u a = r a) :
    ∑ u ∈ A, f (Function.update z j t - u) =
      ∑ a ∈ L, f (Function.update (z-r) j (t-a)) := by
  let e := Function.update r j
  have hi : Function.Injective e := by
    intro a b he
    simpa only [e,Function.update_self] using congrFun he j
  have sub : L.image e ⊆ A := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    refine (hc _).mpr fun i => ?_
    by_cases h : i = j
    · subst i
      simpa only [e,Function.update_self] using ha
    simpa only [e,Function.update_of_ne h] using (hc r).mp hr i
  trans ∑ u ∈ L.image e, f (Function.update z j t - u)
  · symm
    refine Finset.sum_subset sub fun u hu hn => ?_
    by_contra he
    apply hn
    refine Finset.mem_image.mpr ⟨u j,(hc u).mp hu j,?_⟩
    funext a
    by_cases h : a = j
    · subst a
      exact Function.update_self _ _ _
    exact (Function.update_of_ne h _ _).trans (hz u hu he a h).symm
  rw [Finset.sum_image hi.injOn]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  funext u
  by_cases h : u = j
  · subst u
    simp [e]
  simp [e,h]

theorem radius2 : ∀ x, x ∈ box2 k 3 ↔ ∀ a, x a ∈ ({-1,1} : Finset ℤ) := by
  simp [bx2Mem,axisD]

theorem radius3 : ∀ x, x ∈ box3 k 3 ↔ ∀ a, x a ∈ ({-2,0,2} : Finset ℤ) := by
  intro x
  simp only [bx3Mem,axisD,Finset.mem_insert,Finset.mem_singleton]
  norm_num

theorem anchorConst (i : Fin 4) (f g : X k → ℝ)
    (hf : ∀ z, f z ≠ 0 → z ∈ box2 k i) (hg : ∀ z, g z ≠ 0 → z ∈ box3 k i)
    (he : ∀ z, (∑ x ∈ box2 k 3, g (z-x)) = ∑ x ∈ box3 k 3, f (z-x)) :
    ∀ x ∈ box2 k i, ∀ y ∈ box2 k i, f x = f y := by
  refine boxFlip f fun x hx j => ?_
  let s : X k := fun a => if 0 < x a then 1 else -1
  have hsign (a : Axis k) : s a = 1 ∨ s a = -1 := by unfold s; split <;> simp
  have hs : s ∈ box2 k 3 := (radius2 s).mpr fun a => by simpa using (hsign a).symm
  have hss : s+s ∈ box3 k 3 := (radius3 _).mpr fun a => by
    have h := hsign a
    simp only [Finset.mem_insert,Finset.mem_singleton,Pi.add_apply]
    omega
  let z := x + (s+s)
  let F := fun t => f (Function.update x j t)
  let G := fun t => g (Function.update (z-s) j t)
  have hf' (t : ℤ) (ht : F t ≠ 0) : t = -cVec k i j ∨ t = cVec k i j := by
    simpa only [Function.update_self] using bx2Mem.mp (hf _ ht) j
  have hg' (t : ℤ) (ht : G t ≠ 0) :
      t = -(cVec k i j + 1) ∨ t = 0 ∨ t = cVec k i j + 1 := by
    simpa only [Function.update_self] using bx3Mem.mp (hg _ ht) j
  refine lineEq (axisRadius i j) F G hf' hg' fun t => ?_
  have h1 := axisSum _ _ radius2 g j t z s hs (by
    intro u hu hn a hne
    have h := bx3Mem.mp (hg _ hn) a
    have h' := bx2Mem.mp hu a
    have ha := bx2Mem.mp hx a
    have hr := axisRadius i a
    simp only [z,Pi.sub_apply, Function.update_of_ne hne, Pi.add_apply,s] at h
    rw [axisD] at h'
    unfold s
    split <;> omega)
  have h2 := axisSum _ _ radius3 f j t z (s+s) hss (by
    intro u hu hn a hne
    have h := bx2Mem.mp (hf _ hn) a
    have h' := bx3Mem.mp hu a
    have ha := bx2Mem.mp hx a
    have hr := axisRadius i a
    simp only [z,Pi.sub_apply, Function.update_of_ne hne, Pi.add_apply,s] at h
    rw [axisD] at h'
    simp only [Pi.add_apply,s]
    split <;> omega)
  have hh := he (Function.update z j t)
  rw [h1,h2,show z-(s+s) = x from add_sub_cancel_right _ _] at hh
  simpa [F,G] using hh

end GCfive

namespace GCfive

variable {k : ℕ}

theorem cornerSum (T : Finset (X k)) (a b : X k) (f : X k → ℝ)
    (ha : a ∈ T) (hs : ∀ x ∈ T, ∀ j, x j ≤ a j)
    (hf : ∀ x, f x ≠ 0 → ∀ j, x j ≤ b j) :
    (∑ x ∈ T, f (a+b-x)) = f b := by
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [add_sub_cancel_left]
  intro x hx hn
  by_contra h
  apply hn
  funext j
  have he := hf _ h j
  have hx' := hs x hx j
  simp only [Pi.sub_apply,Pi.add_apply] at he
  omega

theorem cornerLow (T : Finset (X k)) (a b : X k) (f : X k → ℝ)
    (ha : -a ∈ T) (hs : ∀ x ∈ T, ∀ j, -a j ≤ x j)
    (hf : ∀ x, f x ≠ 0 → ∀ j, -b j ≤ x j) :
    (∑ x ∈ T, f (-(a+b)-x)) = f (-b) := by
  rw [Finset.sum_eq_single_of_mem (-a) ha]
  · rw [show -(a+b) - -a = -b by abel]
  intro x hx hn
  by_contra h
  apply hn
  funext j
  have he := hf _ h j
  have hx' := hs x hx j
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply] at he ⊢
  omega

theorem box2Neg {i : Fin 4} {x : X k} (hx : x ∈ box2 k i) : -x ∈ box2 k i := by
  refine bx2Mem.mpr fun j => ?_
  have h := bx2Mem.mp hx j
  rw [Pi.neg_apply]
  omega

theorem boundTwo {i : Fin 4} {x : X k} (hx : x ∈ box2 k i) (j : Axis k) :
    -(cVec k i j) ≤ x j ∧ x j ≤ cVec k i j := by
  have h := bx2Mem.mp hx j
  have r := axisRadius i j
  omega

theorem boundThree {i : Fin 4} {x : X k} (hx : x ∈ box3 k i) (j : Axis k) :
    -(cVec k i j+1) ≤ x j ∧ x j ≤ cVec k i j + 1 := by
  have h := bx3Mem.mp hx j
  have r := axisRadius i j
  omega

theorem cornerEq {i : Fin 4} (f g : X k → ℝ)
    (hf : ∀ z, f z ≠ 0 → z ∈ box2 k i) (hg : ∀ z, g z ≠ 0 → z ∈ box3 k i)
    (he : ∀ z, (∑ x ∈ box2 k 3, g (z-x)) = ∑ x ∈ box3 k 3, f (z-x)) :
    g (cVec k i + 1) = f (cVec k i) ∧
    g (-(cVec k i + 1)) = f (-(cVec k i)) := by
  let a := cVec k 3
  let b := a + 1
  let r := cVec k i
  have ha : a ∈ box2 k 3 := bx2Mem.mpr (fun _ => .inr rfl)
  have hb : b ∈ box3 k 3 := bx3Mem.mpr (fun _ => .inr (.inr rfl))
  have hb' : -b ∈ box3 k 3 := bx3Mem.mpr (fun _ => .inl rfl)
  have eq : a+(r+1) = b+r := by unfold b; abel
  constructor
  · have e := he (a+(r+1))
    rw [cornerSum _ a (r+1) g ha (fun _ h j => (boundTwo h j).2)
      (fun _ h j => (boundThree (hg _ h) j).2),eq,
      cornerSum _ b r f hb (fun _ h j => (boundThree h j).2)
        (fun _ h j => (boundTwo (hf _ h) j).2)] at e
    exact e
  have e := he (-(a+(r+1)))
  rw [cornerLow _ a (r+1) g (box2Neg ha) (fun _ h j => (boundTwo h j).1)
    (fun _ h j => (boundThree (hg _ h) j).1),eq,
    cornerLow _ b r f hb' (fun _ h j => (boundThree h j).1)
      (fun _ h j => (boundTwo (hf _ h) j).1)] at e
  exact e

end GCfive

namespace GCfive

theorem anchorValues {k : ℕ} (w : Space k → ℝ) (hs : ∀ z, w z ≠ 0 → z ∈ unionE k)
    (hab : ∀ q z, (∑ x ∈ box2 k 3, w (2,q,z-x)) = ∑ x ∈ box3 k 3, w (1,-q,x-z))
    (hac : ∀ q z, (∑ x ∈ box2 k 3, w (4,q,z-x)) = ∑ x ∈ box3 k 3, w (1,-q,x-z))
    (hbc : ∀ q z, (∑ x ∈ box3 k 3, w (4,q,z-x)) = ∑ x ∈ box3 k 3, w (2,-q,x-z)) :
    ∃ y : Fin 4 → ℝ, ∀ i q, q = unitQ i ∨ q = -unitQ i → ∀ x ∈ box2 k i, w (1,q,x) = y i := by
  refine ⟨fun i => w (1,unitQ i,cVec k i),?_⟩
  intro i
  let F (q : Side) (x : X k) := w (1,-q,-x)
  let G (q : Side) (x : X k) := w (2,q,x)
  let H (q : Side) (x : X k) := w (4,q,x)
  let r := cVec k i
  have neg (q : Side) (hq : q = unitQ i ∨ q = -unitQ i) :
      -q = unitQ i ∨ -q = -unitQ i := by
    rcases hq with h | h <;> simp [h]
  have f (q : Side) (hq : q = unitQ i ∨ q = -unitQ i) (x : X k) (h : F q x ≠ 0) :
      x ∈ box2 k i := by
    have he := (anchorE i (-q) (neg q hq) (-x)).1.mp (hs _ h)
    simpa only [neg_neg] using box2Neg he
  have g (q : Side) (hq : q = unitQ i ∨ q = -unitQ i) (x : X k) (h : G q x ≠ 0) :
      x ∈ box3 k i := (anchorE i q hq x).2.1.mp (hs _ h)
  have l (q : Side) (hq : q = unitQ i ∨ q = -unitQ i) (x : X k) (h : H q x ≠ 0) :
      x ∈ box3 k i := (anchorE i q hq x).2.2.mp (hs _ h)
  have ab (q : Side) (z : X k) :
      (∑ x ∈ box2 k 3, G q (z-x)) = ∑ x ∈ box3 k 3, F q (z-x) := by
    simpa only [G,F,neg_sub] using hab q z
  have ac (q : Side) (z : X k) :
      (∑ x ∈ box2 k 3, H q (z-x)) = ∑ x ∈ box3 k 3, F q (z-x) := by
    simpa only [H,F,neg_sub] using hac q z
  have eqOne (q : Side) (hq : q = unitQ i ∨ q = -unitQ i) (x : X k)
      (hx : x ∈ box2 k i) : w (1,q,x) = w (1,q,r) := by
    have hn := neg q hq
    have h := anchorConst i _ _ (f _ hn) (g _ hn) (ab _) (-x) (box2Neg hx)
      (-r) (bx2Mem.mpr fun _ => .inl rfl)
    simpa only [F,neg_neg] using h
  have mid (q : Side) (hq : q = unitQ i ∨ q = -unitQ i) :
      H q (r+1) = G (-q) (-(r+1)) := by
    let b := cVec k 3 + 1
    have hb : b ∈ box3 k 3 := bx3Mem.mpr (fun _ => .inr (.inr rfl))
    let G' := fun z => G (-q) (-z)
    have bnd (z : X k) (hz : G' z ≠ 0) (j : Axis k) : z j ≤ (r+1) j := by
      have he := (boundThree (g _ (neg q hq) _ hz) j).1
      rw [Pi.neg_apply] at he
      exact neg_le_neg_iff.mp he
    have h1 := cornerSum _ b (r+1) (H q) hb (fun _ h j => (boundThree h j).2)
      (fun _ h j => (boundThree (l _ hq _ h) j).2)
    have h2 := cornerSum _ b (r+1) G' hb (fun _ h j => (boundThree h j).2) bnd
    exact h1.symm.trans ((show (∑ x ∈ box3 k 3, H q (b+(r+1)-x)) =
      ∑ x ∈ box3 k 3, G' (b+(r+1)-x) by simpa only [H,G',G,neg_sub] using hbc q _).trans h2)
  have hm : w (1,-unitQ i,-r) = w (1,unitQ i,r) := by
    let q := unitQ i
    have h1 := (cornerEq _ _ (f q (.inl rfl)) (l q (.inl rfl)) (ac q)).1
    have h2 := (cornerEq _ _ (f (-q) (.inr rfl)) (g (-q) (.inr rfl)) (ab (-q))).2
    simpa only [F,neg_neg] using h1.symm.trans ((mid q (.inl rfl)).trans h2)
  intro q hq x hx
  rcases hq with rfl | rfl
  · exact eqOne _ (.inl rfl) x hx
  exact (eqOne _ (.inr rfl) x hx).trans
    ((eqOne _ (.inr rfl) (-r) (bx2Mem.mpr fun _ => .inl rfl)).symm.trans hm)

end GCfive

namespace GCfive

theorem box2_card (k : ℕ) (i : Fin 4) : (box2 k i).card = 2^(3*k) := by
  have h (a : Axis k) : ({-cVec k i a,cVec k i a} : Finset ℤ).card = 2 := by
    by_cases ha : i.val = a.1.val <;> simp [cVec,ha]
  simp only [box2,box,Fintype.card_piFinset,Bool.false_eq_true,ite_false,h,
    Finset.prod_const,Finset.card_univ,Axis,Fintype.card_prod,Fintype.card_fin]

theorem box3_card (k : ℕ) (i : Fin 4) : (box3 k i).card = 3^(3*k) := by
  have h (a : Axis k) : ({-(cVec k i + 1) a,0,(cVec k i + 1) a} : Finset ℤ).card = 3 := by
    by_cases ha : i.val = a.1.val <;> simp [cVec,ha]
  simp only [box3,box,Fintype.card_piFinset,ite_true,h,
    Finset.prod_const,Finset.card_univ,Axis,Fintype.card_prod,Fintype.card_fin]

theorem box2_nonempty (k : ℕ) (i : Fin 4) : (box2 k i).Nonempty := by
  rw [← Finset.card_pos,box2_card]
  positivity

theorem box3_nonempty (k : ℕ) (i : Fin 4) : (box3 k i).Nonempty := by
  rw [← Finset.card_pos,box3_card]
  positivity

theorem fiber_card (k : ℕ) (i : Fin 4) (p : Foot) :
    (fiber k i p).card = if p.1 = 2 ∨ p.1 = 4 then 3^(3*k) else 2^(3*k) := by
  rw [fiber,Finset.card_image_of_injective _ (add_right_injective _)]
  split
  · exact box3_card k i
  · exact box2_card k i

def taggedPiece (k : ℕ) (i : Fin 4) (p : Foot) (q : Side) : Finset (Space k) :=
  (fiber k i p).image fun x => (p.1,q,x)

theorem taggedPiece_card (k : ℕ) (i : Fin 4) (p : Foot) (q : Side) :
    (taggedPiece k i p q).card = if p.1 = 2 ∨ p.1 = 4 then 3^(3*k) else 2^(3*k) := by
  have hi : Function.Injective (fun x : X k => (p.1,q,x)) := by
    intro x y he
    exact (Prod.mk.inj (Prod.mk.inj he).2).2
  rw [taggedPiece,Finset.card_image_of_injective _ hi,fiber_card]

theorem planeCard (k : ℕ) : (plane k 3).card = 11*2^(3*k)+2*3^(3*k) := by
  have hd : (↑feet : Set Foot).PairwiseDisjoint (fun p => taggedPiece k 3 p p.2) := by
    intro p _ q _ hpq
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hz'
    exact hpq (Prod.ext (Prod.mk.inj he).1.symm (Prod.mk.inj (Prod.mk.inj he).2).1.symm)
  change (feet.biUnion fun p => taggedPiece k 3 p p.2).card = _
  rw [Finset.card_biUnion hd]
  simp only [taggedPiece_card]
  have e3 : (feet.filter (fun p => p.1 = 2 ∨ p.1 = 4)).card = 2 := by decide +kernel
  have e2 : (feet.filter (fun p => ¬(p.1 = 2 ∨ p.1 = 4))).card = 11 := by decide +kernel
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, e3,e2]
  simp only [smul_eq_mul,add_comm]

end GCfive

namespace GCfive

def scoreSet (k : ℕ) : Finset (Space k) :=
  (unionE k).filter fun v =>
    v.1 ∈ early ∧ ((v.2.1 = unitQ 3 ∨ v.2.1 = -unitQ 3) ∨
      (v.1 = 2 ∧ ∃ i : Fin 3, v.2.1 = unitQ i.castSucc))

theorem scoreSub (k : ℕ) : scoreSet k ⊆ unionE k := Finset.filter_subset _ _

def scoreFace (k : ℕ) (q : Side) :=
  early.biUnion fun t => taggedPiece k 3 (t,0) q

theorem mem_scoreFace {k : ℕ} (r : Side) (t : ℤ) (q : Side) (x : X k) :
    (t,q,x) ∈ scoreFace k r ↔ t ∈ early ∧ q = r ∧ x ∈ fiber k 3 (t,0) := by
  constructor
  · intro h
    obtain ⟨a,ha,hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hm
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    exact ⟨ha,rfl,hy⟩
  · rintro ⟨ht,rfl,hx⟩
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩

theorem scoreFace_card (k : ℕ) (q : Side) :
    (scoreFace k q).card = 2^(3*k)+2*3^(3*k) := by
  have hd : (↑early : Set ℤ).PairwiseDisjoint (fun t => taggedPiece k 3 (t,0) q) := by
    intro t _ u _ htu
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hz'
    exact htu (Prod.mk.inj he).1.symm
  rw [scoreFace, Finset.card_biUnion hd]
  simp only [taggedPiece_card]
  norm_num [early,Finset.sum_insert]
  ring

theorem pos_score (k : ℕ) :
    pos k 3 ∩ scoreSet k = scoreFace k (unitQ 3) := by
  ext ⟨t,q,x⟩
  rw [Finset.mem_inter,scoreSet,Finset.mem_filter,mem_scoreFace]
  constructor
  · rintro ⟨hp,_,ht,_⟩
    change t ∈ early at ht
    rw [mem_pos3,early_feet ht] at hp
    exact ⟨ht,sub_eq_zero.mp hp.1,by simpa only [hp.1] using hp.2⟩
  · rintro ⟨ht,rfl,hx⟩
    have hp : (t,unitQ 3,x) ∈ pos k 3 := by
      rw [mem_pos3,early_feet ht,sub_self]
      exact ⟨rfl,hx⟩
    exact ⟨hp,(early_fiber ht 3 _ (.inl rfl) x).mpr hx,ht,.inl (.inl rfl)⟩

theorem neg_score (k : ℕ) :
    negs k 3 ∩ scoreSet k = scoreFace k (-unitQ 3) := by
  ext ⟨t,q,x⟩
  rw [Finset.mem_inter,scoreSet,Finset.mem_filter,mem_scoreFace]
  constructor
  · rintro ⟨hp,_,ht,_⟩
    change t ∈ early at ht
    rw [mem_negs3,early_feet ht] at hp
    exact ⟨ht,eq_neg_of_add_eq_zero_left hp.1,by simpa only [hp.1] using hp.2⟩
  · rintro ⟨ht,rfl,hx⟩
    have hp : (t,-unitQ 3,x) ∈ negs k 3 := by
      rw [mem_negs3,early_feet ht,neg_add_cancel]
      exact ⟨rfl,hx⟩
    exact ⟨hp,(early_fiber ht 3 _ (.inr rfl) x).mpr hx,ht,.inl (.inr rfl)⟩

theorem scoreD (k : ℕ) :
    (pos k 3 ∩ scoreSet k).card + (negs k 3 ∩ scoreSet k).card =
      2*2^(3*k)+4*3^(3*k) := by
  rw [pos_score,neg_score,scoreFace_card,scoreFace_card]
  ring

theorem band_score (k : ℕ) (i : Fin 3) :
    band k i.castSucc ∩ scoreSet k = taggedPiece k i.castSucc (2,0) (unitQ i.castSucc) := by
  ext ⟨t,q,x⟩
  rw [Finset.mem_inter,scoreSet,Finset.mem_filter]
  constructor
  · rintro ⟨hp,_,ht,hq⟩
    change t ∈ early at ht
    change (q = unitQ 3 ∨ q = -unitQ 3) ∨ (t = 2 ∧ ∃ j : Fin 3, q = unitQ j.castSucc) at hq
    rw [early_band ht] at hp
    rcases hq with hd | ⟨rfl,j,hj⟩
    · exact (Fin.castSucc_ne_last i (ray_ind hp.1 hd)).elim
    · have e : q = unitQ i.castSucc := by
        rw [ray_ind hp.1 (.inl hj : q = unitQ j.castSucc ∨ q = -unitQ j.castSucc)]
        exact hj
      exact Finset.mem_image.mpr ⟨x,hp.2,by rw [e]⟩
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    have ht : (2 : ℤ) ∈ early := by decide
    exact ⟨(early_band ht i.castSucc _ y).mpr ⟨.inl rfl,hy⟩,
      (early_fiber ht i.castSucc _ (.inl rfl) y).mpr hy,ht,.inr ⟨rfl,i,rfl⟩⟩

theorem scoreW (k : ℕ) (i : Fin 3) :
    (band k i.castSucc ∩ scoreSet k).card = 3^(3*k) := by
  rw [band_score,taggedPiece_card]
  simp

end GCfive

namespace GCfive
variable {k : ℕ}

theorem noOverlap (k : ℕ) (i : Fin 3) :
    Disjoint (pos k i.castSucc) (negs k i.castSucc) := by
  have h : ∀ a : Fin 3, ∀ p ∈ feet, (p.1, p.2 + unitQ a.castSucc + unitQ a.castSucc) ∉ feet := by
    decide +kernel
  apply Finset.disjoint_left.mpr
  rintro ⟨t,q,x⟩ hp hn
  have h' := h i (t,q-unitQ i.castSucc) ((mem_pos3 _ _ _ _).mp hp).1
  simp only [sub_add_cancel] at h'
  exact h' ((mem_negs3 _ _ _ _).mp hn).1

private theorem dMeetTag {t : ℤ} {q : Side} (hp : (t,q-unitQ 3) ∈ feet)
    (hn : (t,q+unitQ 3) ∈ feet) : (t = 8 ∨ t = 16) ∧ q = 0 := by
  have h : ∀ p ∈ feet, (p.1, p.2+unitQ 3+unitQ 3) ∈ feet →
      (p.1 = 8 ∨ p.1 = 16) ∧ p.2+unitQ 3 = 0 := by decide +kernel
  have aux := h (t,q-unitQ 3) hp
  simp only [sub_add_cancel] at aux
  exact aux hn

theorem corner2 (k : ℕ) (i : Fin 4) : -cVec k i ∈ box2 k i := by
  simp [box2,box,Fintype.mem_piFinset]

theorem cvLast (k : ℕ) : cVec k 3 = 1 := by
  funext a
  simp [cVec]; omega

theorem off_neg (k : ℕ) (i : Fin 3) : offset k (-unitQ i.castSucc) = cVec k i.castSucc := by
  have hz : ∀ j : Fin 4, -unitQ j ≠ 0 := by decide +kernel
  have hi : ∀ j : Fin 3, -unitQ j.castSucc ≠ -unitQ 3 := by decide +kernel
  have hq : ∀ j : Fin 4, -unitQ j ≠ unitQ 3 := by decide +kernel
  rw [offset,ite_eq_right (hz _),ite_eq_right (hq _),ite_eq_right (hi i)]
  fin_cases i
  · exact ite_eq_left (by decide)
  · rw [ite_eq_right (by decide),ite_eq_left (by decide)]; rfl
  · rw [ite_eq_right (by decide),ite_eq_right (by decide)]; rfl

theorem wcPoint (k : ℕ) (i : Fin 3) (t : ℤ) (ht : (t,-unitQ i.castSucc) ∈ feet) :
    (t,0,0) ∈ band k i.castSucc := by
  have hn : ∀ j : Fin 3, ∀ a ∈ tags, (a,-unitQ j.castSucc) ∈ feet → ¬ (a=2 ∨ a=4) := by
    decide +kernel
  have hs : ∀ p ∈ feet, p.1 ∈ tags := by decide +kernel
  have ht' := hn i t (hs _ ht) ht
  apply Finset.mem_union_left
  rw [mem_pos3,zero_sub]
  refine ⟨ht,?_⟩
  simp only [fiber,ite_eq_right ht',off_neg]
  exact Finset.mem_image.mpr ⟨_,corner2 k i.castSucc,add_neg_cancel _⟩

private theorem offPosD (k : ℕ) : offset k (unitQ 3) = 1 := by
  rw [offset,ite_eq_right (by decide),ite_eq_left rfl]

private theorem offNegD (k : ℕ) : offset k (-unitQ 3) = -1 := by
  rw [offset,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl]

private theorem atCenter {t : ℤ} (ht : t = 8 ∨ t = 16) (x : X k) :
    (t,0,x) ∈ pos k 3 ∩ negs k 3 ↔ x = 0 := by
  have hh : (t,-unitQ 3) ∈ feet ∧ (t,unitQ 3) ∈ feet := by
    rcases ht with rfl|rfl <;> decide +kernel
  have hn : ¬(t=2 ∨ t=4) := by omega
  rw [Finset.mem_inter,mem_pos3,mem_negs3,zero_sub,zero_add,
    and_iff_right hh.1,and_iff_right hh.2]
  simp only [fiber,ite_eq_right hn,offNegD,offPosD,Finset.mem_image]
  constructor
  · rintro ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩
    funext j
    simp only [box2,box,cvLast,Fintype.mem_piFinset,Bool.false_eq_true,ite_false,
      Finset.mem_insert,Finset.mem_singleton,Pi.one_apply] at hu hv
    have huj : -1 + u j = x j := congrFun hu' j
    have hvj : 1 + v j = x j := congrFun hv' j
    have := hu j
    have := hv j
    change x j = 0
    omega
  · rintro rfl
    have hv : (-1:X k) ∈ box2 k 3 := by simpa only [cvLast] using corner2 k 3
    have hu : (1:X k) ∈ box2 k 3 := by simp [box2,box,cvLast,Fintype.mem_piFinset]
    exact ⟨⟨1,hu,neg_add_cancel _⟩,⟨-1,hv,add_neg_cancel _⟩⟩

theorem dCenters (k : ℕ) :
    pos k 3 ∩ negs k 3 = {(8,0,0),(16,0,0)} := by
  ext ⟨t,q,x⟩
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hp,hn⟩ := Finset.mem_inter.mp h
    obtain ⟨ht,rfl⟩ := dMeetTag ((mem_pos3 _ _ _ _).mp hp).1 ((mem_negs3 _ _ _ _).mp hn).1
    have hx := (atCenter ht x).mp h
    rcases ht with rfl|rfl <;> simp [hx]
  · rintro (he|he)
    · rw [he]; exact (atCenter (Or.inl rfl) _).mpr rfl
    · rw [he]; exact (atCenter (Or.inr rfl) _).mpr rfl

theorem dOverlap (k : ℕ) : (pos k 3 ∩ negs k 3).card = 2 := by
  rw [dCenters,Finset.card_insert_of_notMem,Finset.card_singleton]
  · simp

end GCfive

namespace GCfive
open Filter
variable {k : ℕ}

private abbrev Node (k : ℕ) := Option (Fin 4 ⊕ Axis k)

private def exponent : Node k → ℕ
  | none => 3*k+4
  | some (.inl i) => 3*k+i.val
  | some (.inr (i,j)) => i.val*k+j.val

private def readAt (x : Space k) : Node k → ℤ
  | none => x.1
  | some (.inl i) => x.2.1 i
  | some (.inr u) => x.2.2 u

private theorem idx_lt (i : Fin 3) (j : Fin k) : (i.val*k+j.val) < 3*k := by
  calc
    _ < i.val*k+k := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*k := (Nat.succ_mul _ _).symm
    _ ≤ 3*k := Nat.mul_le_mul_right k i.isLt

private theorem exp_inj : Function.Injective (exponent (k:=k)) := by
  rintro (_|i|⟨i,j⟩) (_|l|⟨l,h⟩) he <;> simp only [exponent] at he
  · rfl
  · omega
  · have := idx_lt l h; omega
  · omega
  · have : i = l := by omega
    rw [this]
  · have := idx_lt l h; omega
  · have := idx_lt i j; omega
  · have := idx_lt i j; omega
  · rw [mul_comm i.val k, mul_comm l.val k] at he
    have hk : 0 < k := by omega
    have hd := congrArg (· / k) he
    simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt h.isLt] at hd
    have hi : i = l := by omega
    subst l
    have hj : j = h := by omega
    rw [hj]

private noncomputable def polyVec (x : Space k) : Polynomial ℤ :=
  ∑ j : Node k, Polynomial.C (readAt x j) * Polynomial.X ^ exponent j

private theorem vecCoeff (x : Space k) (j : Node k) :
    (polyVec x).coeff (exponent j) = readAt x j := by
  rw [polyVec, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, exp_inj.eq_iff]
  simp

private theorem vecInj : Function.Injective (polyVec (k:=k)) := by
  intro x y he
  have h (j : Node k) : readAt x j = readAt y j := by rw [← vecCoeff, he, vecCoeff]
  exact Prod.ext (h none) (Prod.ext (funext fun i => h (some (.inl i)))
    (funext fun a => h (some (.inr a))))

private noncomputable def encode (R : ℕ) : Space k →+ ℤ where
  toFun x := ∑ j : Node k, readAt x j * (R:ℤ)^(exponent j)
  map_zero' := by
    apply Finset.sum_eq_zero
    rintro (_|i|u) _ <;> simp [readAt]
  map_add' := by
    intro x y
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro (_|i|u) _ <;> simp [readAt,add_mul]

private theorem encode_eval (x : Space k) (R : ℕ) :
    encode R x = (polyVec x).eval (R:ℤ) := by
  simp [polyVec, encode, Polynomial.eval_finsetSum]

private theorem encode_big (x : Space k) (R : ℕ) :
    encode R x =
    x.1 * (R:ℤ)^(3*k+4) + ((∑ i : Fin 4, x.2.1 i * (R:ℤ)^(3*k+i.val)) +
    ∑ i : Fin 3, ∑ j : Fin k, x.2.2 (i,j) * (R:ℤ)^(i.val*k+j.val)) := by
  simp [encode, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, readAt, exponent]

private theorem ev_inj (x y : Space k) :
    ∀ᶠ R : ℕ in atTop, encode R x = encode R y → x = y := by
  by_cases h : x = y
  · exact Eventually.of_forall (fun _ _ => h)
  have hn : polyVec x - polyVec y ≠ 0 := sub_ne_zero.mpr (vecInj.ne h)
  obtain ⟨u,hu⟩ := (Polynomial.finite_setOfPred_isRoot hn).bddAbove
  filter_upwards [eventually_gt_atTop u.toNat] with R hR he
  have hf : (polyVec x - polyVec y).IsRoot (R:ℤ) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, ← encode_eval, ← encode_eval, he, sub_self]
  have := hu (show (R:ℤ) ∈ {z | (polyVec x - polyVec y).IsRoot z} from hf)
  omega

theorem existsGrid (k : ℕ) : Nonempty (Grid k) := by
  have hi : ∀ᶠ R : ℕ in atTop, ∀ x ∈ sumSet k, ∀ y ∈ sumSet k,
      encode R x = encode R y → x = y := by
    apply (eventually_all_finset _).mpr
    intro x _
    exact (eventually_all_finset _).mpr fun y _ => ev_inj x y
  obtain ⟨R,hR,hinj⟩ := ((eventually_ge_atTop (200*3^k)).and hi).exists
  have hl : ∀ᶠ K : ℕ in atTop, ∀ x ∈ baseSet k, 4*|encode R x| < (K:ℤ) := by
    apply (eventually_all_finset _).mpr
    intro x _
    filter_upwards [eventually_gt_atTop (4*|encode R x|).toNat] with K hk
    omega
  obtain ⟨K,hK⟩ := hl.exists
  refine ⟨⟨R,hR,encode R,fun x hx y hy => hinj x hx y hy,?_,?_,K,hK⟩⟩
  · intro i
    rw [encode_big]
    simp [ray,unitQ, Pi.single_apply, ite_mul]
  · intro i a
    rw [encode_big]
    simp [drift,ite_mul,digitVal,Finset.sum_ite_irrel]

end GCfive

namespace GCfive.Grid
variable {k : ℕ} (G : Grid k)

theorem pBounds {x : ℕ} (hx : x ∈ G.p) : 3*G.K < 4*x ∧ 4*x < 5*G.K := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  have hp := G.put_eq (by decide : 1 ≤ 1) (baseP hv)
  simp only [Nat.cast_one,one_mul] at hp
  have hs := G.small _ (baseP hv)
  have := le_abs_self (G.e v)
  have := neg_le_abs (G.e v)
  omega

theorem eBounds {x : ℕ} (hx : x ∈ G.ee) : 7*G.K < 4*x ∧ 4*x < 9*G.K := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  have hp := G.put_eq (by decide : 1 ≤ 2) (baseE hv)
  norm_num at hp
  have hs := G.small _ (baseE hv)
  have := le_abs_self (G.e v)
  have := neg_le_abs (G.e v)
  omega

theorem qBounds {x : ℕ} (hx : x ∈ G.q) : 11*G.K < 4*x ∧ 4*x < 13*G.K := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  have := G.pBounds hv
  omega

theorem subsetAll : G.p ∪ G.q ∪ G.ee ⊆ Finset.Icc 0 G.nn := by
  intro x hx
  rw [nn,Finset.mem_Icc]
  simp only [Finset.mem_union] at hx
  rcases hx with (hp|hq)|he
  · have := G.pBounds hp; omega
  · have := G.qBounds hq; omega
  · have := G.eBounds he; omega

theorem pqDis : Disjoint G.p G.q := by
  apply Finset.disjoint_left.mpr
  intro x hp hq
  have := G.pBounds hp
  have := G.qBounds hq
  omega

theorem eDis : Disjoint (G.p ∪ G.q) G.ee := by
  apply Finset.disjoint_left.mpr
  intro x h he
  have := G.eBounds he
  rcases Finset.mem_union.mp h with hp|hq
  · have := G.pBounds hp; omega
  · have := G.qBounds hq; omega

theorem gb (w : ℕ → ℝ) :
    balanced G.p G.q G.ee G.nn w ↔ GQ1.Sym G.p (2*G.K) (GQ1.extW G.ee w) :=
  GQ1.balance (by have := G.kpos; omega) rfl G.subsetAll w

theorem shiftQ : ∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ x ∈ G.p, z = (x:ℤ)+s) ↔
    ∃ y ∈ G.q, z = (y:ℤ) := by
  refine ⟨↑(2*G.K : ℕ),by have := G.kpos; omega,fun z => ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x+2*G.K,Finset.mem_image_of_mem _ hx,(Nat.cast_add _ _).symm⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x,hx,Nat.cast_add _ _⟩

end GCfive.Grid
