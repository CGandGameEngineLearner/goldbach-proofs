import Conjectures.Goldbach.DswStepGammaProgression.Actual
import Conjectures.Goldbach.DswStepGammaProgression.GPGood

/- Excise -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

variable [NeZero b] {d : ℕ}

def point (u a g Y : K[X]) := if g ∣ u*Y-a then (1 : ℤ) else 0

def twinned (r : K) (Q : ℤ) (k d : ℕ) (W : K[X] → ℤ) :=
  tally f hq true k (fun B => tally f hq false d (fun D => W (B*D)) (mark (f r) Q))
    (mark (f r) Q)

def small (k d : ℕ) (W : K[X] → ℤ) :=
  signed k (fun B => ∑ D : M K d, W (B*D.val))

lemma signed_scale {L : Type} (s : Finset L) (x : L → ℤ) (W : L → K[X] → ℤ) (l : ℤ) :
    signed k (fun B => l * ∑ j ∈ s, x j * W j B) =
    l * ∑ j ∈ s, x j * signed k (W j) := by
  simp only [signed,mul_sum]
  rw [sum_comm (s:=s)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_shift (r : K) (Q : ℤ) (k d : ℕ) (W : K[X] → ℤ) :
    twinned f hq r Q k d W =
      fac k * fac d * ∑ i ∈ range (k+1), Q^i * ∑ j ∈ range (d+1), Q^j * coeff false j *
        small (k-i) (d-j) (fun Y => W ((X-C r)^(i+j)*Y)) := by
  rw [twinned,tally_mark, mul_assoc]
  simp only [group, Bool.false_eq_true, ite_true, coeff, mul_one, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi (B : K[X]) := tally_mark f hq false r Q d (fun D => W (((X-C r)^i * B) * D))
  simp_rw [hi]
  rw [signed_scale]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he (B D : K[X]) :
      (X-C r)^i*B*((X-C r)^j*D) = (X-C r)^(i+j)*(B*D) := by rw [pow_add]; ring
  simp only [he,group,small,coeff, Bool.false_eq_true,ite_false]
  ring

omit [Fintype K] in
lemma powers_unit {P g R : K[X]} (h : g ∣ P*R-1) (i : ℕ) : g ∣ P^i * R^i - 1 := by
  rw [← mul_pow]
  exact dvd_trans h (by simpa using sub_dvd_pow_sub_pow (P*R) (1 : K[X]) i)

omit [Fintype K] in
lemma dvd_move {P g R : K[X]} (h : g ∣ P*R-1) (Y a : K[X]) :
    g ∣ P*Y-a ↔ g ∣ Y-R*a := by
  constructor
  · intro hd
    convert dvd_sub (dvd_mul_of_dvd_right hd R) (dvd_mul_of_dvd_left h Y) using 1
    ring
  · intro hd
    convert dvd_add (dvd_mul_of_dvd_right hd P) (dvd_mul_of_dvd_left h a) using 1
    ring

lemma small_shift {P g R : K[X]} (h : g ∣ P*R-1) (a : K[X]) (i : ℕ) :
    small k d (fun Y => point 1 a g (P^i*Y)) =
    signedClass (k+d) d g (R^i*a) := by
  simp only [small,point,one_mul,dvd_move (powers_unit h i),signedClass,Nat.add_sub_cancel]

theorem shift (r : K) (Q : ℤ) (k d : ℕ) {g R : K[X]} (h : g ∣ (X-C r)*R-1) (a : K[X]) :
    twinned f hq r Q k d (point 1 a g) =
      fac k * fac d * ∑ i ∈ range (k+1), Q^i * ∑ j ∈ range (d+1), Q^j * coeff false j *
        signedClass (k-i+(d-j)) (d-j) g (R^(i+j)*a) := by
  rw [pair_shift]
  simp_rw [small_shift h]
end Word
end GammaProg
end
end

/- Cycles -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

lemma cut_sign [DecidableEq I] (θ : Perm I) (P : I → Prop) [DecidablePred P]
    (h : ∀ i, P (θ i) ↔ P i) :
    twist θ = twist (θ.subtypePerm h) * twist (θ.subtypePerm (p:=fun i => ¬P i) (fun i => not_congr (h i))) := by
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at hc
  have hv : (θ.subtypePerm h).subtypeCongr (θ.subtypePerm (p:=fun i => ¬P i) (fun i => not_congr (h i))) = θ := by
    ext i
    by_cases hp : P i
    · rw [Perm.subtypeCongr.left_apply _ _ hp]; rfl
    · rw [Perm.subtypeCongr.right_apply _ _ hp]; rfl
  have hs := congrArg Perm.sign hv
  rw [Perm.sign_subtypeCongr] at hs
  rw [twist,← hc,← hs,Units.val_mul,pow_add,twist,twist]
  ring

omit [Fintype I] in
lemma cut_reaches (σ : Perm I) {P : I → Prop} [DecidablePred P]
    (h : ∀ i, P (σ i) ↔ P i) (x y : {i // P i})
    (a : ∃ k : ℕ, (σ^k) x.val = y.val) :
    ∃ k : ℕ, ((σ.subtypePerm h)^k) x = y := by
  obtain ⟨k,hk⟩ := a
  refine ⟨k,Subtype.ext ?_⟩
  rw [Perm.subtypePerm_pow]
  exact hk

omit [Fintype J] in
theorem count_sign [DecidableEq I] (T : Finset J) (σ : Perm I) (c : I → J)
    (hc : ∀ j, j ∈ T ↔ ∃ x, c x = j) (hi : ∀ i, c (σ i) = c i)
    (hr : ∀ x y, c x = c y → ∃ k : ℕ, (σ^k) x = y) :
    twist σ = (-1 : ℤ)^T.card := by
  induction T using Finset.induction_on generalizing I with
  | empty =>
    have : IsEmpty I := ⟨fun i => notMem_empty (c i) ((hc _).mpr ⟨i,rfl⟩)⟩
    simp [twist,show σ = 1 from Subsingleton.elim _ _]
  | @insert j T hj ih =>
    let P := fun i => c i = j
    have h (i) : P (σ i) ↔ P i := by simp [P,hi]
    have hn (i) : ¬P (σ i) ↔ ¬P i := not_congr (h i)
    have hne : Nonempty {i // P i} := by
      obtain ⟨i,hi'⟩ := (hc j).mp (mem_insert_self _ _)
      exact ⟨⟨i,hi'⟩⟩
    have ht : twist (σ.subtypePerm h) = -1 := by
      apply twist_cycle
      intro x y
      obtain ⟨k,hk⟩ := cut_reaches σ h x y (hr _ _ (x.property.trans y.property.symm))
      exact ⟨(k:ℤ), by simpa using hk⟩
    rw [cut_sign σ P h, ht, card_insert_of_notMem hj, pow_succ']
    exact congrArg ((-1:ℤ) * ·) (ih (σ.subtypePerm (p:=fun i => ¬P i) hn) (fun i => c i.val)
      (fun j' => by
        constructor
        · intro hj'
          obtain ⟨i,hci⟩ := (hc j').mp (mem_insert_of_mem hj')
          exact ⟨⟨i,fun hp => hj (((hci.symm.trans hp) ▸ hj' : j ∈ T))⟩,hci⟩
        · rintro ⟨i,rfl⟩
          exact (mem_insert.mp ((hc _).mpr ⟨i.val,rfl⟩)).resolve_left i.property)
      (fun i => hi _) (fun x y e => cut_reaches σ hn x y (hr _ _ e)))
end Word
end GammaProg
end
end

/- Stable -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

def stable (θ : Perm I) (S : Finset I) := ∀ a, θ a ∈ S ↔ a ∈ S

def fst (S : Part n i) : Fin i ≃ {x // x ∈ S.val} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {x // x ∈ S.val} = i by simp [S.property])).symm

def snd (S : Part n i) : Fin (n-i) ≃ {x // x ∉ S.val} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {x // x ∉ S.val} = n-i by
    rw [Fintype.card_subtype_compl,Fintype.card_fin, Fintype.card_congr (fst S).symm,
      Fintype.card_fin])).symm

lemma scatter_left (S : Part n i) (σ : Perm (Fin i)) (τ : Perm (Fin (n-i))) (a : Fin i) :
    scatter (arrange S) σ τ (fst S a).val = (fst S (σ a)).val := by
  change scatter (arrange S) σ τ (arrange S (.inl a)) = _
  rw [scatter,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

lemma scatter_right (S : Part n i) (σ : Perm (Fin i)) (τ : Perm (Fin (n-i))) (a : Fin (n-i)) :
    scatter (arrange S) σ τ (snd S a).val = (snd S (τ a)).val := by
  change scatter (arrange S) σ τ (arrange S (.inr a)) = _
  rw [scatter,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

lemma stable_scatter (S : Part n i) (σ : Perm (Fin i)) (τ : Perm (Fin (n-i))) :
    stable (scatter (arrange S) σ τ) S.val := by
  intro a
  obtain ⟨a,rfl⟩ := (arrange S).surjective a
  cases a with
  | inl a => exact iff_of_true ((scatter_left S σ τ a).symm ▸ (fst S (σ a)).property) (fst S a).property
  | inr a => exact iff_of_false ((scatter_right S σ τ a).symm ▸ (snd S (τ a)).property) (snd S a).property

lemma recover {θ : Perm (Fin n)} (S : Part n i) (h : stable θ S.val) :
    ∃ (σ : Perm (Fin i)) (τ : Perm (Fin (n-i))),
      scatter (arrange S) σ τ = θ ∧
      twist σ = twist (θ.subtypePerm (p:=fun x => x ∈ S.val) h) := by
  let α := θ.subtypePerm (p:=fun x => x ∈ S.val) h
  let β := θ.subtypePerm (p:=fun x => x ∉ S.val) (fun x => not_congr (h x))
  refine ⟨(fst S).symm.permCongr α,(snd S).symm.permCongr β,?_,?_⟩
  · apply Equiv.ext
    intro a
    obtain ⟨a,rfl⟩ := (arrange S).surjective a
    cases a with
    | inl a =>
      change scatter _ _ _ (fst S a).val = θ (fst S a).val
      rw [scatter_left, Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
      rfl
    | inr a =>
      change scatter _ _ _ (snd S a).val = θ (snd S a).val
      rw [scatter_right, Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
      rfl
  · rw [twist,twist,Fintype.card_congr (fst S),Perm.sign_permCongr]

lemma scatter_uniq (S : Part n i) {σ σ' : Perm (Fin i)} {τ τ' : Perm (Fin (n-i))}
    (h : scatter (arrange S) σ τ = scatter (arrange S) σ' τ') : σ = σ' ∧ τ = τ' := by
  constructor
  · apply Equiv.ext
    intro a
    apply (fst S).injective
    exact Subtype.ext (by rw [← scatter_left S σ τ,h,scatter_left])
  · apply Equiv.ext
    intro a
    apply (snd S).injective
    exact Subtype.ext (by rw [← scatter_right S σ τ,h,scatter_right])

def block (θ : Perm I) [DecidableEq I] (S : Finset I) : ℤ :=
  if h : stable θ S then twist (θ.subtypePerm (p:=fun x => x ∈ S) h) else 0

lemma pickup (z : Bar p) (x : Fin n → Bar p) (S : Part n i) :
    pick (arrange S) z x ↔ ∀ a ∈ S.val, x a = z := by
  constructor
  · intro h a ha
    obtain ⟨b,hb⟩ := (fst S).surjective ⟨a,ha⟩
    rw [← (show (fst S b).val = a from congrArg Subtype.val hb)]
    exact h b
  · exact fun h b => h _ (fst S b).property

lemma weight_part (z : Bar p) (x : Fin n → Bar p) (θ : Perm (Fin n)) (S : Part n i) :
    (∑ σ : Perm (Fin i), ∑ τ : Perm (Fin (n-i)), wt (arrange S) σ τ z θ x) =
      if ∀ a ∈ S.val, x a = z then block θ S.val else 0 := by
  by_cases h : stable θ S.val
  · obtain ⟨σ,τ,he,ht⟩ := recover S h
    rw [sum_eq_single σ]
    · rw [sum_eq_single τ]
      · simp only [wt,he,ite_true,pickup,block,dite_eq_left h,ht]
      · intro t _ hne
        have hh : scatter (arrange S) σ t ≠ θ :=
          fun hh => hne (scatter_uniq S (hh.trans he.symm)).2
        exact ite_eq_right hh
      · simp
    · intro s _ hne
      exact sum_eq_zero fun t _ => ite_eq_right fun hh =>
        hne (scatter_uniq S (hh.trans he.symm)).1
    · simp
  · simp only [block,dite_eq_right h,ite_self]
    exact sum_eq_zero fun σ _ => sum_eq_zero fun τ _ =>
      ite_eq_right fun (he : scatter (arrange S) σ τ = θ) => h (he ▸ stable_scatter S σ τ)

lemma marked (z : Bar p) (Q : ℤ) (θ : Perm (Fin n)) (x : Fin n → Bar p) :
    mark z Q θ x =
      ∑ S : Finset (Fin n), Q^S.card * if ∀ a ∈ S, x a = z then block θ S else 0 := by
  have hm (S : Finset (Fin n)) (_ : S ∈ univ) : S.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw [← sum_fiberwise_of_maps_to (g:=Finset.card) hm,mark]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_subtype _ (show ∀ S : Finset (Fin n), S ∈ univ.filter (fun s => s.card = i)
    ↔ S.card = i by simp),mul_sum]
  exact sum_congr rfl fun S _ => by rw [weight_part,S.property]
end Word
end GammaProg
end
end

/- Orbits -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

variable (θ : Perm I) (c : I → J)

structure Partition : Prop where
  surj : Function.Surjective c
  step : ∀ i, c (θ i) = c i
  reach : ∀ x y, c x = c y → ∃ k : ℕ, (θ^k) x = y

def pull (T : Finset J) := univ.filter (fun i => c i ∈ T)

omit [Fintype J] in
lemma in_pull (T : Finset J) (x : I) : x ∈ pull c T ↔ c x ∈ T := by simp [pull]

lemma pull_card (T : Finset J) : (pull c T).card = ∑ j ∈ T, Fintype.card {i // c i = j} := by
  have hh := Fintype.sum_fiberwise c (fun x => if c x ∈ T then 1 else (0:ℕ))
  have he (j : J) (x : {i // c i = j}) : c x.val = j := x.property
  simp_rw [he] at hh
  simpa [pull, mul_ite, ← sum_filter] using hh.symm

variable {θ c}
variable (h : Partition θ c)
include h

omit [Fintype J] in
lemma pull_stable (T : Finset J) : stable θ (pull c T) := by
  intro x
  rw [in_pull,in_pull,h.step]

omit [Fintype J] in
lemma pull_inv (S : Finset I) (hs : stable θ S) : pull c (S.image c) = S := by
  ext x
  rw [in_pull,mem_image]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨k,rfl⟩ := h.reach y x he
    clear he
    induction k with
    | zero => exact hy
    | succ k ih => rw [pow_succ',Perm.mul_apply]; exact (hs _).mpr ih
  · exact fun hx => ⟨x,hx,rfl⟩

omit [Fintype J] in
lemma pull_image (T : Finset J) : (pull c T).image c = T := by
  ext j
  simp only [mem_image,in_pull]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx,fun hj => by
    obtain ⟨i,rfl⟩ := h.surj j
    exact ⟨i,hj,rfl⟩⟩

omit [Fintype J] in
lemma pull_sign [DecidableEq I] (T : Finset J) :
    block θ (pull c T) = (-1:ℤ)^T.card := by
  rw [block,dite_eq_left (pull_stable h T)]
  apply count_sign T _ (fun i => c i.val)
  · intro j
    constructor
    · intro hj
      obtain ⟨x,rfl⟩ := h.surj j
      exact ⟨⟨x,(in_pull c T x).mpr hj⟩,rfl⟩
    · rintro ⟨i,rfl⟩; exact (in_pull c T i.val).mp i.property
  · exact fun _ => h.step _
  · intro x y he
    apply cut_reaches
    exact h.reach _ _ he

lemma sum_pull {R : Type} [AddCommMonoid R] (w : Finset I → R)
    (hw : ∀ S, ¬stable θ S → w S = 0) :
    ∑ S, w S = ∑ T : Finset J, w (pull c T) := by
  rw [← sum_subset (subset_univ (univ.filter (stable θ))) (fun S _ hn =>
    hw S fun hs => hn (mem_filter.mpr ⟨mem_univ _,hs⟩))]
  symm
  apply sum_bij (fun T _ => pull c T)
  · exact fun T _ => mem_filter.mpr ⟨mem_univ _,pull_stable h T⟩
  · intro T _ U _ he
    rw [← pull_image h T,he,pull_image h]
  · intro S hs
    exact ⟨S.image c,mem_univ _,pull_inv h S (mem_filter.mp hs).2⟩
  · exact fun _ _ => rfl

omit h in
def localTerm (c : I → J) (z : Bar p) (Q : ℤ) (x : I → Bar p) (j : J) :=
  if ∀ i, c i = j → x i = z then -(Q^Fintype.card {i // c i = j}) else 0

lemma prod_block [DecidableEq I] (z : Bar p) (Q : ℤ) (x : I → Bar p) (T : Finset J) :
    (∏ j ∈ T, localTerm c z Q x j) =
      Q^(pull c T).card * if ∀ a ∈ pull c T, x a = z then block θ (pull c T) else 0 := by
  by_cases hh : ∀ a ∈ pull c T, x a = z
  · rw [ite_eq_left hh,pull_sign h,pull_card,← prod_pow_eq_pow_sum]
    have he (j : J) (hj : j ∈ T) :
        localTerm c z Q x j = -(Q^Fintype.card {i // c i = j}) := by
      apply ite_eq_left
      intro i hi
      exact hh i ((in_pull c T _).mpr (hi.symm ▸ hj))
    rw [prod_congr rfl he,prod_neg,mul_comm]
  · rw [ite_eq_right hh,mul_zero]
    push Not at hh
    obtain ⟨i,hi,hx⟩ := hh
    exact prod_eq_zero ((in_pull c _ _).mp hi) (ite_eq_right fun he => hx (he i rfl))

omit h in
theorem mark_prod {θ : Perm (Fin n)} {c : Fin n → J} (h : Partition θ c)
    (z : Bar p) (Q : ℤ) (x : Fin n → Bar p) :
    mark z Q θ x = ∏ j, (localTerm c z Q x j + 1) := by
  rw [marked,prod_add_one,show (univ : Finset J).powerset = univ by ext; simp,
    sum_pull h]
  · refine sum_congr rfl fun T _ => ?_
    rw [prod_block h]
    congr 2
  · intro S hs
    simp [block,hs]

omit h in
abbrev Class (θ : Perm I) := Quotient (Equiv.Perm.SameCycle.setoid θ)

omit h in
def orbit (θ : Perm I) (i : I) : Class θ := Quotient.mk _ i

omit h [Fintype J] in
theorem orbit_partition (σ : Perm I) : Partition σ (orbit σ) where
  surj := Quotient.exists_rep
  step i := Quotient.sound ((Perm.SameCycle.refl σ i).apply_left)
  reach _ _ he := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact he)

omit h [Fintype J] in
theorem mark_orbits (θ : Perm (Fin n)) (z : Bar p) (Q : ℤ) (x : Fin n → Bar p) :
    mark z Q θ x = ∏ j, (localTerm (orbit θ) z Q x j + 1) :=
  mark_prod (orbit_partition θ) z Q x
end Word
end GammaProg
end
end

/- Avoid -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

variable {d : ℕ} {θ : Perm (Fin n)}

include hq in
lemma orbit_constant (r : K) (u : Descent.V θ p b) (a : Fin n) (ha : u.val a = f r) (j : Fin n)
    (hj : orbit θ j = orbit θ a) : u.val j = f r := by
  obtain ⟨t,ht⟩ := (orbit_partition θ).reach a j hj.symm
  rw [← ht]
  clear ht hj
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ',Perm.mul_apply,Descent.move,ih,← hq,← map_pow,FiniteField.pow_card]

include hq in
lemma avoid (r : K) (u : Descent.V θ p b) :
    mark (f r) 1 θ u.val = if ∀ j, u.val j ≠ f r then 1 else 0 := by
  rw [mark_orbits]
  split
  · rename_i he
    refine prod_eq_one fun j _ => ?_
    obtain ⟨i,rfl⟩ := (orbit_partition θ).surj j
    simp only [localTerm,ite_eq_right (show ¬∀ a, orbit θ a = orbit θ i → u.val a = f r
      from fun h => he i (h i rfl)), zero_add]
  · rename_i he
    push Not at he
    obtain ⟨a,ha⟩ := he
    refine prod_eq_zero (mem_univ (orbit θ a)) ?_
    rw [localTerm,ite_eq_left (orbit_constant f hq r u a ha),one_pow,neg_add_cancel]

lemma avoid_poly (r : K) (u : Descent.V θ p b) :
    mark (f r) 1 θ u.val = if (polyOf f hq u).val.eval r ≠ 0 then 1 else 0 := by
  rw [avoid f hq]
  have he : (polyOf f hq u).val.eval r ≠ 0 ↔ ∀ j, u.val j ≠ f r := by
    rw [← map_ne_zero_iff f f.injective, ← eval_map_apply,polyOf_map,rootPoly,eval_prod,
      prod_ne_zero_iff]
    simp only [eval_sub,eval_X,eval_C,mem_univ,forall_true_left,sub_ne_zero]
    exact forall_congr' fun _ => ne_comm
  simp only [he]

variable [NeZero b]

def restrict (r : K) (n d : ℕ) (W : K[X] → ℤ) :=
  small (n-d) d (fun Y => if Y.eval r ≠ 0 then W Y else 0)

theorem at_one (r : K) (n d : ℕ) (W : K[X] → ℤ) :
    twinned f hq r 1 (n-d) d W = fac (n-d) * fac d * restrict r n d W := by
  have he := pair_average f hq d (n-d)
    (fun B D => if (B*D).eval r ≠ 0 then W (B*D) else 0)
  rw [mul_comm (fac (n-d)),restrict,small,fac,fac,← he]
  simp only [twinned,tally,mul_sum,tag,ite_true,Bool.false_eq_true,ite_false,one_mul]
  rw [sum_comm (s:=(univ : Finset (Perm (Fin d))))]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [avoid_poly f hq r v,avoid_poly f hq r u,eval_mul]
  simp only [mul_ne_zero_iff,ite_and,mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul]
  split_ifs <;> rfl
end Word
end GammaProg
end
end

/- UnitSlices -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

open RH.ProductFiber
variable {d : ℕ} {g a R : K[X]} {r : K}

def unitSum (r : K) (n d : ℕ) (g a : K[X]) :=
  restrict r n d (point 1 a g)

lemma unit_slices (hr : g.eval r ≠ 0) (n d : ℕ) (a : K[X]) :
    unitSum r n d g a =
      ∑ z : K, if z ≠ 0 then signedClass n d (extendG g r) (extendA g a r z) else 0 := by
  simp only [unitSum,restrict,small,signedClass,signed,point,one_mul,← sum_filter
    (p:=fun z : K => z ≠ 0)]
  rw [sum_comm (s:=univ.filter (fun z : K => z ≠ 0))]
  refine sum_congr rfl fun B _ => ?_
  rw [← mul_sum,sum_comm (s:=univ.filter (fun z : K => z ≠ 0))]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  simp_rw [extend_dvd hr,ite_and]
  rw [sum_filter]
  by_cases he : g ∣ B.val*D.val-a
  · simp only [ite_eq_left he]
    rw [sum_eq_single ((B.val*D.val).eval r)]
    · simp
    · intro z _ hz
      simp only [ite_eq_right (Ne.symm hz),ite_self]
    · simp
  · simp [he]

lemma unit_expansion (h : g ∣ (X-C r)*R-1) (k d : ℕ) (a : K[X]) :
    unitSum r (k+d) d g a =
    ∑ i ∈ range (k+1), ∑ j ∈ range (d+1), coeff false j *
        signedClass (k-i+(d-j)) (d-j) g (R^(i+j)*a) := by
  obtain ⟨p,b,_,_,f,hq⟩ := embedded K
  have he := at_one f hq r (k+d) d (point 1 a g)
  rw [Nat.add_sub_cancel,shift f hq r 1 k d h a] at he
  have ht (l) : 0 < fac l := by unfold fac;exact_mod_cast Nat.factorial_pos l
  simp only [one_pow,one_mul] at he
  exact (mul_left_cancel₀ (mul_pos (ht k) (ht d)).ne' he.symm)

lemma two_terms (d : ℕ) (u : ℕ → ℤ) :
    ∑ j ∈ range (d+1), coeff false j * u j =
      u 0 - if d = 0 then 0 else u 1 := by
  cases d with
  | zero => simp [coeff]
  | succ d =>
    rw [sum_range_succ',sum_range_succ']
    simp [coeff]
    ring

theorem unit_rec (h : g ∣ (X-C r)*R-1) (k d : ℕ) (a : K[X]) :
    unitSum r (k+1+d) d g a =
      unitSum r (k+d) d g (R*a) + (signedClass (k+1+d) d g a -
        if d = 0 then 0 else signedClass (k+d) (d-1) g (R*a)) := by
  rw [unit_expansion h,unit_expansion h,sum_range_succ']
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show k+1-(i+1)=k-i by omega,show i+1+j=i+j+1 by omega,pow_succ,mul_assoc]
  · rw [two_terms]
    simp only [Nat.sub_zero,Nat.zero_add,pow_zero,one_mul,pow_one]
    by_cases hd : d=0
    · simp [hd]
    rw [ite_eq_right hd,ite_eq_right hd,show k+1+(d-1)=k+d by omega]
end Word
end GammaProg
end
end

/- Sliced -/
section
open Polynomial Finset GammaBezoutAux GpFruit.Weak
open scoped Classical
noncomputable section
namespace GammaProg.Fiber

open Word RH.ProductFiber
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]} {r : K}
variable {m d k n s : ℕ} {A B C : ℝ}

def clean (n d : ℕ) (g a : K[X]) (r : K) : ℝ := Word.unitSum r n d g a

lemma slices (hr : g.eval r ≠ 0) (hd : d ≤ n) (a : K[X]) :
    clean n d g a r =
      ∑ z : K, if z ≠ 0 then prog n d (extendG g r) (extendA g a r z) else 0 := by
  rw [clean,unit_slices hr,Int.cast_sum]
  simp only [apply_ite Int.cast,actual hd,Int.cast_zero]

lemma clean_filter (hr : g.eval r ≠ 0) (hd : d ≤ n) (a : K[X]) :
    clean n d g a r =
      ∑ Y ∈ (mon n).filter (fun Y => g ∣ Y-a), if Y.eval r ≠ 0 then G d Y else 0 := by
  rw [slices hr hd,← sum_filter,sum_filter (s:=mon n)]
  simp_rw [prog,sum_filter (s:=mon n)]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  simp_rw [extend_dvd hr]
  by_cases h : g ∣ Y-a
  · simp [h]
  simp [h]

lemma clean_trivial (hg : g.Monic) (hm : g.natDegree ≤ n) (hd : d ≤ n)
    (a : K[X]) (hr : g.eval r ≠ 0) :
    |clean n d g a r| ≤ (Fintype.card K:ℝ)^(n-g.natDegree) * n.choose d := by
  rw [clean_filter hr hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (n.choose d:ℝ) (fun Y hY => ?_)).trans ?_
  · split
    · exact G_le (mem_filter.mp hY).1 _
    · rw [abs_zero]; positivity
  rw [nsmul_eq_mul,card_fiber hg hm,Nat.cast_pow]

lemma shift_unit (ha : IsCoprime a g) (hr : g.eval r ≠ 0) (hd : d < n) :
    ∃ u : K[X], IsCoprime u g ∧
      prog n d g a = clean n d g a r - clean (n-1) d g u r +
        (if d = 0 then 0 else prog (n-1) (d-1) g u) := by
  obtain ⟨R,S,he⟩ := (linear_unit hr).symm
  have hv : g ∣ (X-C r)*R-1 := by
    refine ⟨-S,?_⟩
    linear_combination he
  have hu : IsCoprime R g := ⟨X-C r,S,by rw [mul_comm _ R,he]⟩
  refine ⟨R*a,hu.mul_left ha,?_⟩
  have h := congrArg (fun x : ℤ => (x:ℝ)) (unit_rec hv (n-1-d) d a)
  rw [show n-1-d+1+d=n by omega,show n-1-d+d=n-1 by omega] at h
  simp only [Int.cast_add,Int.cast_sub,apply_ite Int.cast,Int.cast_zero,actual hd.le,
    actual (show d-1 ≤ n-1 by omega)] at h
  unfold clean
  linarith only [h]
end Fiber
end GammaProg
end
end

/- WeakField -/
section
open Polynomial Finset GammaBezoutAux GpFruit.Weak
open scoped Classical
noncomputable section
namespace GammaProg.Fiber

open Word RH.ProductFiber
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]} {r : K}
variable {m d k n s : ℕ} {A B C : ℝ}

def Hold (K : Type) [Field K] [Fintype K] [DecidableEq K] (m s d : ℕ) (B : ℝ) : Prop :=
  ∀ g ∈ mon m, Squarefree g → ∀ a : K[X], IsCoprime a g →
    |prog (m+s) d g a| ≤ B * Real.sqrt (Fintype.card K)^(s+1) ∧
    ∀ r : K, g.eval r ≠ 0 → |clean (m+s) d g a r| ≤ B * Real.sqrt (Fintype.card K)^(s+1)

lemma one_sqrt (K : Type) [Fintype K] [Nonempty K] :
    1 ≤ Real.sqrt (Fintype.card K) :=
  Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)

lemma start (K : Type) [Field K] [Fintype K] [DecidableEq K] (hd : d < m) :
    Hold K m 0 d (m.choose d) := by
  intro g hg _ a _
  obtain ⟨hh,he⟩ := mem_mon_iff.mp hg
  have hu : (Fintype.card K:ℝ)^(m-g.natDegree) * m.choose d ≤
      m.choose d * Real.sqrt (Fintype.card K)^(0+1) := by
    rw [he,Nat.sub_self,pow_zero,one_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_sqrt K))
  exact ⟨(prog_trivial hh he.le a d).trans hu,fun r hr =>
    (clean_trivial hh he.le hd.le a hr).trans hu⟩

def charge (H : ℕ) (A B : ℝ) := H*(B+1)+A

lemma better_slices {H : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (good : GoodAt K (m+(s+1)) m d H A) (prev : Hold K (m+1) s d B)
    (hd : d < m) (hg : g ∈ mon m) (hs : Squarefree g) (ha : IsCoprime a g)
    (hr : g.eval r ≠ 0) :
    |clean (m+(s+1)) d g a r| ≤ charge H A B * Real.sqrt (Fintype.card K)^(s+2) := by
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  have hg' : extendG g r ∈ mon (m+1) :=
    mem_mon_iff.mpr ⟨extendG_monic hmon _,(extendG_degree hmon r).trans (by rw [he])⟩
  obtain ⟨bad,hbad,hg''⟩ := good g hg hs a ha r hr
  rw [slices hr (by omega : d ≤ m+(s+1))]
  refine scale_split hB hA hbad _ ?_ ?_
  · intro z _
    split
    · rename_i hz
      have h := (prev _ hg' (extendG_square hs hr) _ (extendA_unit ha hr hz)).1
      rw [show m+1+s=m+(s+1) by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [abs_zero]; positivity
  · intro z he
    split
    · rename_i hz
      simpa only [Nat.add_sub_cancel_left,Nat.add_sub_cancel] using hg'' z hz he
    · rw [abs_zero]; positivity

lemma recover_cost {x y z q U V W : ℝ} (hq : 1 ≤ q) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hx : |x| ≤ U*q^(s+2)) (hy : |y| ≤ V*q^(s+1)) (hz : |z| ≤ W*q^(s+1)) :
    |x-y+z| ≤ (U+V+W)*q^(s+2) := by
  rw [add_mul,add_mul]
  have hq' : q^(s+1) ≤ q^(s+2) := pow_le_pow_right₀ hq (by omega)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hx (hy.trans (mul_le_mul_of_nonneg_left hq' hV))))
    (hz.trans (mul_le_mul_of_nonneg_left hq' hW)))

lemma advance {U V W : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hU : ∀ g ∈ mon (F:=K) m, Squarefree g → ∀ a : K[X], IsCoprime a g →
      ∀ r, g.eval r ≠ 0 → |clean (m+(s+1)) d g a r| ≤ U * Real.sqrt (Fintype.card K)^(s+2))
    (hstep : Hold K m s d V) (hlower : Hold K m s (d-1) W)
    (hd : d < m) (hq : plenty K (m+(s+1))) :
    Hold K m (s+1) d (U+V+W) := by
  intro g hg hs a ha
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  constructor
  · have hq' := hq.2
    obtain ⟨r,hr⟩ := fresh hmon (by omega)
    obtain ⟨u,hu,heq⟩ := shift_unit ha hr (show d < m+(s+1) by omega)
    rw [heq,show m+(s+1)-1=m+s by omega]
    refine recover_cost (one_sqrt _) hV hW (hU g hg hs a ha r hr)
      ((hstep g hg hs u hu).2 r hr) ?_
    split
    · rw [abs_zero]; positivity
    · exact (hlower g hg hs u hu).1
  · intro r hr
    exact (hU g hg hs a ha r hr).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable (p : ℕ) [Fact p.Prime]

def All (m s d : ℕ) (B : ℝ) :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p], plenty K (m+s) → Hold K m s d B

theorem simultaneous (hm : 2 ≤ m) (hd : d < m) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ All p m s d B := by
  induction s generalizing m d with
  | zero =>
    exact ⟨m.choose d, by positivity, fun K _ _ _ _ _ => start K hd⟩
  | succ s ih =>
    obtain ⟨B,hB,hB'⟩ := ih (show 2 ≤ m+1 by omega) (show d < m+1 by omega)
    obtain ⟨V,hV,hV'⟩ := ih hm hd
    obtain ⟨W,hW,hW'⟩ := ih hm (show d-1 < m by omega)
    obtain ⟨H,A,hA,hA'⟩ := good p hm (show m < m+(s+1) by omega) hd
    refine ⟨charge H A B + V + W,by unfold charge;positivity,?_⟩
    intro K _ _ _ _ hq
    have hq' : plenty K (m+s) :=
      ⟨hq.1,le_trans (by omega : 2*(m+s+1) ≤ 2*(m+(s+1)+1)) hq.2⟩
    have hq'' : plenty K (m+1+s) := by rw [show m+1+s=m+(s+1) by omega]; exact hq
    apply advance hV hW _ (hV' K hq') (hW' K hq') hd hq
    intro g hg hs a ha r hr
    exact better_slices hA hB (hA' K hq) (hB' K hq'') hd hg hs ha hr

theorem all_fields (hm : 2 ≤ m) (hd : d < m) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
      ∀ g ∈ mon (F:=K) m, Squarefree g → ∀ a : K[X], IsCoprime a g →
      |prog (m+s) d g a| ≤ B * Real.sqrt (Fintype.card K)^(s+1) := by
  obtain ⟨B,hB,h⟩ := simultaneous p hm hd s
  let N := 9 + 2*(m+s+1)
  let T := (N:ℝ)^s * (m+s).choose d
  refine ⟨max B T,hB.trans (le_max_left _ _),?_⟩
  intro K _ _ _ _ g hg hs a ha
  by_cases hq : plenty K (m+s)
  · exact ((h K hq g hg hs a ha).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hq' : Fintype.card K ≤ N := by unfold N;unfold plenty at hq;omega
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  have h0 := prog_trivial hmon (show g.natDegree ≤ m+s by omega) a d
  rw [he,Nat.add_sub_cancel_left] at h0
  have ht : |prog (m+s) d g a| ≤ T := h0.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq') _) (by positivity))
  exact ht.trans ((le_max_right B T).trans (le_mul_of_one_le_right (hB.trans (le_max_left _ _))
    (one_le_pow₀ (one_sqrt K))))
end Fiber
end GammaProg
end
end
