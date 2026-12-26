import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.LiftPositive

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.ProbeMass
section
/- Vanish -/
section
noncomputable section
open Equiv Finset GammaDwork GammaProg.RH GammaProg.Word
open GpFruit
open GpFruit.Word.Slots (Rows perm char)
open scoped Classical
namespace GammaProg.Cancel
variable {p n d k t : ℕ} [Fact p.Prime]
variable {F : Perm (Fin n) → ℂ_[p]} {u : ℕ → ℂ_[p]}

def Presents (F : Perm (Fin n) → ℂ_[p]) (u : ℕ → ℂ_[p]) :=
  ∀ i ≤ n, ∀ e : Fin n ≃ Fin i ⊕ Fin (n-i), Stage.mean e p F = u i

lemma part_sign (F : Perm (Fin n) → ℂ_[p]) (S : Part n d) :
    (∑ θ, (∑ σ : Perm (Fin d), ∑ τ : Perm (Fin (n-d)),
      (wt (arrange S) σ τ (0:Bar p) θ (fun _ => 0) : ℂ_[p])) * F θ) =
    (-1:ℂ_[p])^d * (Fintype.card (Rows d (n-d)):ℂ_[p]) *
      Stage.mean (arrange S).symm p F := by
  simp only [sum_mul]
  rw [sum_comm]
  have hu (σ : Perm (Fin d)) (τ : Perm (Fin (n-d))) :
      (∑ θ, (wt (arrange S) σ τ (0:Bar p) θ (fun _ => 0) : ℂ_[p]) * F θ) =
        (-1 : ℂ_[p])^d * char ℂ_[p] (σ,τ) * F (perm (arrange S).symm (σ,τ)) := by
    simp [wt,pick,twist,char,scatter,perm]
    rfl
  refine Eq.trans (b:=∑ σ : Perm (Fin d), ∑ τ : Perm (Fin (n-d)),
      (-1:ℂ_[p])^d * char ℂ_[p] (σ,τ) * F (perm (arrange S).symm (σ,τ))) ?_ ?_
  · apply sum_congr rfl
    intro σ _
    rw [sum_comm]
    exact sum_congr rfl (fun τ _ => hu σ τ)
  have hn : (Fintype.card (Rows d (n-d)):ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Stage.mean,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc,mul_div_cancel₀ _ hn,
    Fintype.sum_prod_type,mul_sum]

lemma part_total (h : Presents F u) (hi : d ≤ n) :
    (∑ θ, (∑ S : Part n d, ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin (n-d)),
      (wt (arrange S) σ τ (0:Bar p) θ (fun _ => 0) : ℂ_[p])) * F θ) =
    ((n.factorial:ℕ):ℂ_[p]) * ((-1:ℂ_[p]) ^ d * u d) := by
  simp_rw [sum_mul (s:=univ (α:=Part n d))]
  rw [sum_comm]
  simp_rw [part_sign,h d hi]
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset_len,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  have he := Nat.choose_mul_factorial_mul_factorial hi
  rw [← he]
  push_cast
  ring

theorem vanishes (hn : 0 < n) (h : Presents F u) :
    ∑ d ∈ range (n+1), (-1 : ℂ_[p])^d * u d = 0 := by
  have ho (θ : Perm (Fin n)) : mark (0:Bar p) 1 θ (fun _ => 0) = 0 := by
    rw [mark_orbits]
    apply prod_eq_zero (mem_univ (orbit θ (⟨0,hn⟩)))
    simp [localTerm]
  apply mul_left_cancel₀ (show (n.factorial:ℂ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [mul_zero,mul_sum]
  have he := sum_congr (rfl : range (n+1) = _) fun i hi =>
    part_total h (show i ≤ n from Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← he,sum_comm]
  apply sum_eq_zero
  intro θ _
  rw [← sum_mul]
  have hh := congrArg (Int.cast (R:=ℂ_[p])) (ho θ)
  simp only [mark,one_pow,one_mul,Int.cast_sum,Int.cast_zero] at hh
  rw [hh,zero_mul]

theorem all_mean {A : Type} [Fintype A] (hn : 0 < n) (e : Fin n ≃ A)
    (T : Perm A → ℂ_[p]) (hu : ∀ d ≤ n, ∀ f : A ≃ Fin d ⊕ Fin (n-d), Stage.mean f p T = u d) :
    ∑ d ∈ range (n+1), (-1 : ℂ_[p])^d * u d = 0 := by
  apply vanishes (F:=fun σ => T (e.permCongr σ)) hn
  intro d hd f
  rw [← hu d hd (e.symm.trans f)]
  unfold Stage.mean
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  refine congrArg (· / (Fintype.card (Rows d (n-d)) : ℂ_[p])) (sum_congr rfl fun g _ => ?_)
  rfl

theorem top_mean {A : Type} [Fintype A] (hn : 0 < n) (ht : t ≤ n) (e : Fin n ≃ A)
    (T : Perm A → ℂ_[p]) (v : ℂ_[p])
    (hu : ∀ d < t, ∀ f : A ≃ Fin d ⊕ Fin (n-d), Stage.mean f p T = u d)
    (hv : ∀ f : A ≃ Fin t ⊕ Fin (n-t), Stage.mean f p T = v)
    (hw : ∀ d, t < d → d ≤ n → ∀ f : A ≃ Fin d ⊕ Fin (n-d), Stage.mean f p T = 0) :
    (-1:ℂ_[p])^t * v = -∑ d ∈ range t, (-1:ℂ_[p])^d * u d := by
  let w (d : ℕ) := if d < t then u d else if d = t then v else 0
  have hh := all_mean (u:=w) hn e T (by
    intro d hd f
    unfold w
    split_ifs with h hr
    · exact hu d h f
    · subst d;exact hv f
    exact hw d (by omega) hd f)
  rw [← sum_subset (range_mono (Nat.succ_le_succ ht)) (by
    intro i hi h'
    simp only [mem_range] at h'
    simp [w,show ¬i < t by omega,show i ≠ t by omega]),sum_range_succ] at hh
  have hm : (∑ d ∈ range t, (-1:ℂ_[p])^d * w d) = ∑ d ∈ range t, (-1:ℂ_[p])^d * u d :=
    sum_congr rfl fun d hd => by rw [show w d = u d from ite_eq_left (mem_range.mp hd)]
  rw [hm,show w t = v by simp [w]] at hh
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hh)
end Cancel
end GammaProg
end
end

/- Wide -/
section
noncomputable section
open Equiv Finset GammaDwork
open GpFruit GpFruit.Silent.Tate GpFruit.Fiber.Shell
open GpFruit.Word.Slots (Rows perm perm_left perm_right perm_mul char)
open scoped Classical
namespace GammaProg.Cancel
variable {p n d k t : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (e : A ≃ Fin d ⊕ Fin k)

def bare (p : ℕ) [Fact p.Prime] (B J : Type) : Operator p (A → B) J :=
  Nuclear.average (fun g : Rows d k => char ℂ_[p] g • reorder (perm e g))

omit [Fintype A] [Fintype B] [Fintype J] in
lemma bare_apply (x : Coeffs p (A → B) J) :
    bare e p B J x = (Fintype.card (Rows d k) : ℂ_[p])⁻¹ •
      ∑ g : Rows d k, char ℂ_[p] g • reorder (perm e g) x := by
  simp only [bare,Nuclear.average_apply,smul_apply]

omit [Fintype A] [Fintype B] [Fintype J] in
lemma bare_flip (i j : Fin d) (h : i ≠ j) (x : Coeffs p (A → B) J)
    (hx : reorder (perm e (swap i j, 1)) x = x) : bare e p B J x = 0 := by
  let G (g : Rows d k) : Operator p (A → B) J := char ℂ_[p] g • reorder (perm e g)
  have hg (g r : Rows d k) (x) : G g (G r x) = G (g*r) x := by
    simp only [G,smul_apply,map_smul,smul_smul,char,Prod.fst_mul,
      Perm.sign_mul,Units.val_mul,Int.cast_mul,perm_mul,← reorder_comp]
    rw [mul_comm]
    rfl
  have hr : G (swap i j,1) x = -x := by
    simp [G,char,Perm.sign_swap h,hx]
  have h₁ := Nuclear.average_invariant hg (swap i j,1) x
  rw [hr,map_neg] at h₁
  have hz : (2 : ℂ_[p]) • bare e p B J x = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact h₁.symm
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

omit [Fintype A] [Fintype B] [Fintype J] in
lemma bare_small (a : A → B) (m : J →₀ ℕ)
    (h : ¬ Function.Injective (fun i : Fin d => a (e.symm (.inl i)))) :
    bare e p B J (basis p a m) = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,hij,hne⟩ := h
  apply bare_flip e i j hne
  rw [reorder_basis]
  have ha : a ∘ (perm e (swap i j,1)).symm = a := by
    symm
    rw [Equiv.eq_comp_symm]
    funext b
    obtain ⟨w,rfl⟩ := e.symm.surjective b
    cases w with
    | inr r => rw [Function.comp_apply,perm_right];rfl
    | inl r =>
      rw [Function.comp_apply,perm_left]
      change a (e.symm (Sum.inl (swap i j r))) = a (e.symm (Sum.inl r))
      by_cases hi : r = i
      · rw [hi,swap_apply_left]; exact hij.symm
      by_cases hj : r = j
      · rw [hj,swap_apply_right]; exact hij
      rw [swap_apply_of_ne_of_ne hi hj]
  rw [ha]

omit [Fintype A] in
lemma bare_zero (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J]
    (hd : Fintype.card B < d) : bare e p B J = 0 := by
  apply ext_basis
  intro a m
  apply bare_small
  intro h
  have hl := Fintype.card_le_of_injective _ h
  rw [Fintype.card_fin] at hl
  omega

omit [Fintype A] in
lemma bare_sweep (hd : Fintype.card B < d) (l : List A) (hl : l.Nodup)
    (a : A → Option B) (m : Option B →₀ ℕ) (ha : ∀ x, x ∉ l → a x ≠ none) :
    bare e p (Option B) (Option B) (sweep p none l (basis p a m)) = 0 := by
  induction l generalizing a m with
  | nil =>
    rw [sweep_nil]
    apply bare_small
    intro h
    have hn (i : Fin d) : (a (e.symm (.inl i))).isSome :=
      Option.isSome_iff_ne_none.mpr (ha _ (by simp))
    let f (i : Fin d) := (a (e.symm (.inl i))).get (hn i)
    have hf : Function.Injective f := by
      intro i j hij
      apply h
      have he := congrArg some hij
      simpa only [f,Option.some_get] using he
    have hb := Fintype.card_le_of_injective _ hf
    rw [Fintype.card_fin] at hb
    omega
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hs (x : A) (hx : x ∉ l) (hne : x ≠ i) : a x ≠ none :=
      ha x (by simp [hx,hne])
    rw [sweep_cons,remove_basis,map_sub,map_sub]
    split
    · rename_i h
      rw [insert_basis,map_sum,map_sum,Finset.sum_eq_single (none:Option B)]
      · rw [show Function.update a i none = a by rw [← h,Function.update_eq_self],sub_self]
      · intro b _ hb
        apply ih hl.2
        intro x hx
        by_cases he : x = i
        · rwa [he,Function.update_self]
        rw [Function.update_of_ne he]
        exact hs x hx he
      simp
    · rename_i h
      rw [map_zero,map_zero,sub_zero]
      apply ih hl.2
      intro x hx
      by_cases he : x = i
      · rwa [he]
      exact hs x hx he

omit [Fintype A] [Fintype B] [Fintype J] in
lemma bare_var (j : J) (n : ℕ) (x : Coeffs p (A → B) J) :
    bare e p B J ((mulVar j ^ n) x) = (mulVar j ^ n) (bare e p B J x) := by
  induction n with
  | zero => rw [pow_zero];rfl
  | succ n ih =>
    rw [pow_succ']
    change bare e p B J (mulVar j ((mulVar j ^ n) x)) =
      mulVar j ((mulVar j ^ n) (bare e p B J x))
    rw [← ih]
    simp only [bare_apply,map_smul,map_sum,reorder,labels_var]

omit [Fintype A] in
lemma bare_rel {x : Space p A J} (hx : x ∈ rel p A J) : bare e p J J x ∈ rel p A J := by
  rw [bare_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro g _
  apply Submodule.smul_mem
  refine maps_rel ?_ x hx
  intro i y
  erw [← ContinuousLinearMap.comp_apply,← reorder_insert,ContinuousLinearMap.comp_apply]
  exact insert_mem _ _

lemma wide_saturated (p : ℕ) [Fact p.Prime] (hd : Fintype.card B < d) :
    (P p A (none : Option B)).comp (bare e p (Option B) (Option B)) = 0 := by
  apply ext_basis
  intro a m
  rw [ContinuousLinearMap.comp_apply,zero_apply,P_iff (j:=none)]
  have h := bare_rel e (W_difference none (basis p a m))
  rw [map_sub,bare_var,W,bare_sweep e hd _ (nodup_toList _) a m
    (fun x hx => False.elim (hx (by simp))),sub_zero] at h
  exact h

theorem wide_project (p : ℕ) [Fact p.Prime] (hd : Fintype.card B < d) (t : ℕ)
    (ht : t ≤ Fintype.card B + 1) : Stage.project e p B t = 0 := by
  have h : Stage.project e p B t =
      (Stage.trim p A B t).comp (bare e p (Stage.Seat B t) (Option B)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Stage.project,Nuclear.average_apply,Stage.acting_apply,bare_apply,
      ContinuousLinearMap.comp_apply,Stage.permute,map_smul,map_sum]
  rw [h]
  cases t with
  | zero => exact wide_saturated e p hd
  | succ t =>
    have hsmall : Fintype.card (Stage.Seat B (t+1)) < d := by
      change Fintype.card (Fin (Fintype.card B+1-(t+1)) ⊕ ↥(Stage.shelf B t)) < d
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
        Stage.shelf_card _ (by omega)]
      omega
    rw [bare_zero _ _ _ hsmall,ContinuousLinearMap.comp_zero]
end Cancel
end GammaProg
end
end

/- RowTrace -/
section
noncomputable section
open Equiv Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open GpFruit GpFruit.Stage GpFruit.Nuclear.Cube GpFruit.Pivot
open GpFruit.Word.Slots (Rows perm char)
open scoped Classical
namespace GammaProg.Cancel
variable {p n d k t b j l : ℕ} [Fact p.Prime] {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
variable {S : Stage p B} {π : Perm (Option B)}

omit [Fintype A] in
lemma equal_mean {T : Perm A → ℂ_[p]} (e f : A ≃ Fin d ⊕ Fin k)
    (h : ∀ σ τ : Perm A, T (σ*τ) = T (τ*σ)) :
    Stage.mean e p T = Stage.mean f p T := by
  simp only [Stage.mean,LinearMap.coe_mk,AddHom.coe_mk]
  refine congrArg (· / (Fintype.card (Rows d k) : ℂ_[p])) (sum_congr rfl fun g _ =>
    congrArg (char ℂ_[p] g * ·) ?_)
  let ρ := e.trans f.symm
  have he : ρ * perm e g = perm f g * ρ := by
    ext x
    simp [ρ,perm]
  rw [← one_mul (perm e g),← inv_mul_cancel (ρ:Perm A),mul_assoc,he,h,mul_assoc,
    mul_inv_cancel,mul_one]

omit [DecidableEq B] in
lemma mean_uni (e f : A ≃ Fin d ⊕ Fin k) {U : Maps p A B l l}
    (hu : IsNuclear U) (hc : ∀ σ x, permute A p B l σ (U x) = U (permute A p B l σ x)) :
    Stage.mean e p (fun σ => nuclearTrace ((permute A p B l σ).comp U)) =
      Stage.mean f p (fun σ => nuclearTrace ((permute A p B l σ).comp U)) := by
  apply equal_mean
  intro σ τ
  have he : (permute A p B l τ).comp U = U.comp (permute A p B l τ) :=
    ContinuousLinearMap.ext (hc τ)
  rw [← permute_mul,← permute_mul,ContinuousLinearMap.comp_assoc,he,
    ← ContinuousLinearMap.comp_assoc,nuclearTrace_comp_comm (hu.comp_left _),
    ContinuousLinearMap.comp_assoc]

lemma project_mean (e : A ≃ Fin d ⊕ Fin k) {U : Maps p A B l l} (hu : IsNuclear U) :
    Stage.mean e p (fun σ => nuclearTrace ((permute A p B l σ).comp U)) =
      nuclearTrace ((project e p B l).comp U) := by
  rw [project_trace e hu]
  simp only [Stage.mean,LinearMap.coe_mk,AddHom.coe_mk,div_eq_mul_inv,mul_comm]

variable [LinearOrder (Option B)] [NeZero b] [NeZero j]
variable (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) (hs : Steps S S b π)

def total (A : Type) [Fintype A] (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B)
    (S : Stage p B) (b j : ℕ) [NeZero b] [NeZero j] (π : Perm (Option B))
    (σ : Perm A) : ℂ_[p] :=
  ∑ l ∈ range (Fintype.card (Option B)+1), (-1 : ℂ_[p])^l *
    ∑ I ∈ univ.filter (fun I : Finset (Option B) => I.card=l ∧ Digits.send (π^j) I=I),
      nuclearTrace ((permute A p B l σ).comp (transfer A hp hb S S (b*j) (π^j) l I))

variable [LinearOrder A]

theorem total_mean (e : A ≃ Fin d ⊕ Fin k) (j : ℕ) [NeZero j] :
    Stage.mean e p (total A hp hb S b j π) = (cube e hp hb hs).alternating j := by
  unfold total
  rw [mean_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mean_mul,mean_sum]
  apply congrArg (_ * ·)
  apply sum_congr
  · ext I; simp only [mem_filter]; rfl
  intro I hI
  simp only [mem_filter] at hI
  have hi := hI.2.1
  rw [project_mean e (transfer_nuc A hp hb (hs.move.repeat j) hi),
    iterate_cube e hp hb hs hi j (NeZero.pos j)]
  rfl

include hs in
lemma total_fixed (e f : A ≃ Fin d ⊕ Fin k) (j : ℕ) [NeZero j] :
    Stage.mean e p (total A hp hb S b j π) = Stage.mean f p (total A hp hb S b j π) := by
  unfold total
  rw [mean_sum,mean_sum f]
  refine sum_congr rfl fun l _ => ?_
  rw [mean_mul,mean_mul f,mean_sum,mean_sum f]
  refine congrArg (_ * ·) (sum_congr rfl fun I hI => ?_)
  simp only [mem_filter] at hI
  have hi := hI.2.1
  exact mean_uni e f (transfer_nuc A hp hb (hs.move.repeat j) hi)
    (transfer_perm A hp hb (hs.move.repeat j) hi)

include hs in
theorem total_wide (e : A ≃ Fin d ⊕ Fin k) (hd : Fintype.card B < d) (j : ℕ) [NeZero j] :
    Stage.mean e p (total A hp hb S b j π) = 0 := by
  unfold total
  rw [mean_sum]
  apply sum_eq_zero
  intro l hl
  have ht : l ≤ Fintype.card B + 1 := by simpa using (mem_range.mp hl)
  rw [mean_mul,mean_sum]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro I hI
  simp only [mem_filter] at hI
  have hi := hI.2.1
  rw [project_mean e (transfer_nuc A hp hb (hs.move.repeat j) hi),wide_project _ _ hd l ht,
    ContinuousLinearMap.zero_comp,nuclearTrace_zero]
end Cancel
end GammaProg
end
end

/- Reindex -/
section
noncomputable section
open Equiv Finset GammaDwork GammaProg.RH GammaProg.RH.Toric
open GpFruit GpFruit.Stage GpFruit.Nuclear.Cube GpFruit.Pivot
open GpFruit.Word.Slots (Rows perm char)
open scoped Classical
namespace GammaProg.Cancel
variable {p n d k t b j l : ℕ} [Fact p.Prime] {A E : Type} [Fintype A] [Fintype E]
variable [NeZero b] {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

lemma count_words {σ : Perm A} (e : A ≃ E) :
    (Toric.Table.words (e.permCongr σ) b x y).card = (Toric.Table.words σ b x y).card := by
  symm
  apply Finset.card_equiv (GammaProg.Word.reword σ e p b)
  intro z
  simp only [Toric.Table.words,mem_filter,mem_univ,true_and]
  apply forall_congr'
  intro a
  have h := e.symm.prod_comp (fun i => z.val i - x a)
  exact (congrArg (· = y a) h.symm).to_iff

variable [DecidableEq A] [DecidableEq E] [Nonempty A] [Nonempty E]

lemma circle_congr (hp : 2 ≤ p) (h : Marked.Based τ x y b) (e : A ≃ E) (σ : Perm A) :
    Grid.circle (e.permCongr σ) τ b (fun _ => Marked.matrix x) y =
      Grid.circle σ τ b (fun _ => Marked.matrix x) y := by
  rw [Grid.circle_words _ hp h.1 h.2.1 h.2.2.1 h.2.2.2,
    Grid.circle_words _ hp h.1 h.2.1 h.2.2.1 h.2.2.2,count_words]
  simp only [Silent.orientation,Grid.ySign,Fintype.card_congr e,Perm.sign_permCongr]

section
variable {A : Type} [Fintype A] [LinearOrder A] [Nonempty A] [LinearOrder (Option (Fin t))]

omit [LinearOrder (Option (Fin t))] in
theorem transfer_eq (e : A ≃ Fin d ⊕ Fin (n-d)) (hp : 2 ≤ p)
    (h : Marked.Based τ x y b) (hd : d < n) (j : ℕ) [NeZero j] :
    Stage.mean e p (fun σ => Grid.circle σ ((rotate τ)^j) (b*j)
      (fun _ => (place h.1 y 0).coeff) (place h.1 y 0).β) =
        Marked.projected (b*j) n d (τ^j) x y := by
  let _ : NeZero (n-d) := ⟨by omega⟩
  rw [place_site,place_values,← rotate_pow]
  change ((∑ g : Rows d (n-d), char ℂ_[p] g *
    Grid.circle (perm e g) (rotate (τ^j)) (b*j) (fun _ => site x) (values y)) /
    (Fintype.card (Rows d (n-d)):ℂ_[p])) = _
  rw [order_eq,Fintype.sum_prod_type,Marked.projected]
  congr 1
  refine sum_congr rfl fun σ _ => sum_congr rfl fun ρ _ => congrArg (_ * ·) ?_
  have hi : Toric.Table.follows (perm e (σ,ρ)) (τ^j) (p^(b*j)) (fun _ => Marked.matrix x) :=
    fun _ => Marked.matrix_turn h.1 (Marked.orbit_power h.2.1 _)
  have hr := Grid.rename_circle _ _ (finSuccEquiv t) hp hi (Marked.orbit_power h.2.2.1 _) h.2.2.2
  have hw : Marked.Based (τ^j) x y (b*j) :=
    ⟨h.1,Marked.orbit_power h.2.1 _,Marked.orbit_power h.2.2.1 _,h.2.2.2⟩
  exact hr.trans (circle_congr hp hw e.symm (Equiv.sumCongr σ ρ))

theorem standard (e : A ≃ Fin d ⊕ Fin (n-d)) (hp : 2 ≤ p)
    (ht : 1 ≤ Fintype.card (Fin t)) (h : Marked.Based τ x y b)
    (hd : d < t) (hn : t ≤ n) (j : ℕ) [NeZero j] :
    Stage.mean e p (total A hp ht (place h.1 y 0) b j (rotate τ)) =
      Marked.projected (b*j) n d (τ^j) x y := by
  have hr : Restored p (Fin t) e := by
    intro π q a hq ha U V hu hv hx
    exact Rank.Facial.super_projected e (by simpa only [Fintype.card_fin]) hq ha hu hv hx
  rw [total_mean hp ht (place_cycle h),← return_powers e hp ht hr (place_cycle h)]
  convert transfer_eq e hp h (by omega) j using 1
end
end Cancel
end GammaProg
end
end

/- Crown -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

open GammaProg.Cancel

def crown (b n : ℕ) [NeZero b] (τ : Perm (Fin (t+1))) (x y : Fin (t+1) → Bar p) (j : ℕ) : ℤ :=
  (-1:ℤ)^t * (-∑ i ∈ range t, (-1:ℤ)^i * signal b n i τ x y j)

variable [LinearOrder (Positions n t)] [LinearOrder (Option (Fin t))]

theorem peak_eq (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (h : Regular b τ x y) (hn : t < n) (j : ℕ) [NeZero j] :
    (-1 : ℂ_[p])^t * (board n t hp ht h).alternating j =
      -∑ i ∈ range t, (-1:ℂ_[p])^i * Marked.projected (b*j) n i (τ^j) x y := by
  let f := (Fintype.equivFinOfCardEq (cardPos hn.le)).symm
  let _ : Nonempty (Positions n t) := ⟨.inr ⟨0,by omega⟩⟩
  refine top_mean (by omega) hn.le f
    (Cancel.total (Positions n t) hp ht (place h.distinct y 0) b j (rotate τ)) _ ?_ ?_ ?_
  · intro d hd e
    exact standard e hp ht h.based hd hn.le j
  · intro e
    exact (total_fixed hp ht (place_cycle h.based) e (Equiv.refl (Positions n t)) j).trans
      (total_mean hp ht (place_cycle h.based) _ j)
  intro d hd _ e
  exact total_wide hp ht (place_cycle h.based) e (by simpa only [Fintype.card_fin]) j

theorem signed_crown (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
    (hn : t < n) :
    Signed (crown b n τ x y)
      (scale (sign p τ n) (period n t hp ht h).even)
      (scale (sign p τ n) (period n t hp ht h).odd) := by
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  let C := board n t hp ht h
  have hh := ((C.total.trace_eq hj).trans (C.trace_eq hj))
  rw [scale_trace,scale_trace,← mul_sub,crown,Int.cast_mul,Int.cast_neg,Int.cast_sum,
    Int.cast_pow,Int.cast_neg,Int.cast_one]
  refine Eq.trans ?_ (congrArg (sign p τ n ^ j * ·) hh.symm)
  have hq : (∑ i ∈ range t, (((-1:ℤ)^i * signal b n i τ x y j : ℤ) : ℂ_[p])) =
      sign p τ n ^ j * ∑ i ∈ range t,
        (-1:ℂ_[p])^i * Marked.projected (b*j) n i (τ^j) x y := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      h.projection hp ((mem_range.mp hi).trans hn),mul_left_comm]
  have hc : (-1:ℂ_[p])^t * (-1:ℂ_[p])^t = 1 := by rw [← mul_pow];simp
  rw [hq,← mul_neg,← peak_eq hp ht h hn j]
  change _ = _ * (board n t hp ht h).alternating j
  rw [mul_left_comm,← mul_assoc _ _ ((board n t hp ht h).alternating j),hc,one_mul]
end Labels
end GammaProg
end
end

/- ColumnTrace -/
section
noncomputable section
open Finset Equiv GammaDwork Module
open GpFruit GpFruit.Thin.Ordered GpFruit.Word.Column
open GpFruit.Word.Slots (Rows perm char)
open scoped Classical
namespace GammaProg.Cancel
variable {p n d k t h : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (E : ℕ → Finset B) (e : A ≃ Fin d ⊕ Fin k)

section
variable {X : Type} [AddCommGroup X] [Module ℂ_[p] X] [FiniteDimensional ℂ_[p] X]
variable (P : Module.End ℂ_[p] X) (N : Submodule ℂ_[p] X)

lemma trace_piece (T : Module.End ℂ_[p] (X ⧸ N)) (hP : ∀ x, P (P x) = P x)
    (he : ∀ x, T (N.mkQ x) = N.mkQ (P x)) :
    LinearMap.trace ℂ_[p] _ T = (finrank ℂ_[p] (Piece P N) : ℂ_[p]) := by
  have hi : IsIdempotentElem T := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := N.mkQ_surjective y
    change T (T _) = _
    rw [he,he,hP]
  have hf (x : X) : quotientMap P N x = 0 ↔ T.comp N.mkQ x = 0 := by
    rw [quotientMap_zero,LinearMap.comp_apply,he]
    exact (Submodule.Quotient.mk_eq_zero N).symm
  have hd := (sameImage _ _ (quotientMap_onto P N) hf).finrank_eq
  rw [LinearMap.range_comp_of_range_eq_top _ N.range_mkQ] at hd
  rw [((LinearMap.isProj_range_iff_isIdempotentElem T).mpr hi).trace,hd]
end

omit [Fintype J] in
lemma move_keep {l : ℕ} (π : Perm A) (x : Model.Dict E A ℂ_[p] l) (hx : x ∈ invisible E A ℂ_[p] l) :
    move E ℂ_[p] l π x ∈ invisible E A ℂ_[p] l := by
  cases l with
  | zero =>
    change Words.saturatedRank A B ℂ_[p] (move E ℂ_[p] 0 π x) = 0
    rw [← shell_zero,include_move,← Silent.Tate.reorder_descend none]
    rw [(shell_zero x).mpr hx,map_zero,map_zero]
  | succ l =>
    change x = 0 at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

omit [Fintype J] in
lemma act_keep (π : Perm A) :
    relations E A J ℂ_[p] 0 h t ≤ Submodule.comap (act E J ℂ_[p] 0 h t π)
      (relations E A J ℂ_[p] 0 h t) := by
  intro x hx M
  change move E ℂ_[p] (0+t) π (x.val M) ∈ invisible E A ℂ_[p] (0+t)
  exact move_keep E π _ (hx M)

def through {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (N : Submodule K V) (f : Module.End K V) (hf : N ≤ N.comap f) :
    Module.End K (V ⧸ N) := N.mapQ N f hf

variable (A J p h t) in
def quotientAct (π : Perm A) :=
  through (K:=ℂ_[p]) (V:=↥(space E A J ℂ_[p] 0 h t)) (relations E A J ℂ_[p] 0 h t) (act (A:=A) E J ℂ_[p] 0 h t π)
    (act_keep (p:=p) (h:=h) (t:=t) (J:=J) E π)

lemma through_comp {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (N : Submodule K V) (f g u : Module.End K V)
    (hf : N ≤ N.comap f) (hg : N ≤ N.comap g) (hu : N ≤ N.comap u)
    (he : ∀ x, u x = f (g x)) :
    through N u hu = (through N f hf).comp (through N g hg) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  exact congrArg N.mkQ (he x)

omit [Fintype J] in
lemma quotient_mul (π ρ : Perm A) :
    quotientAct p t h A J E (π*ρ) =
      (quotientAct p t h A J E π).comp (quotientAct p t h A J E ρ) := by
  unfold quotientAct
  refine through_comp _ _ _ _ _ _ _ (fun x => ?_)
  apply Subtype.ext
  funext M
  apply Finsupp.ext
  rintro ⟨a,m⟩
  rfl

def coefficient (A J : Type) [Fintype A] [Fintype J] (p h t : ℕ) [Fact p.Prime]
    (π : Perm A) := LinearMap.trace ℂ_[p] _ (quotientAct p t h A J E π)

lemma central (π ρ : Perm A) :
    coefficient E A J p h t (π*ρ) = coefficient E A J p h t (ρ*π) := by
  rw [coefficient,coefficient,quotient_mul,quotient_mul,LinearMap.trace_comp_comm']


omit [Fintype A] in
lemma piece_average {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [FiniteDimensional ℂ_[p] V]
    (N : Submodule ℂ_[p] V) (P : Module.End ℂ_[p] V) (f : Perm A → Module.End ℂ_[p] V)
    (hf : ∀ σ, N ≤ N.comap (f σ)) (hp : ∀ x, P (P x) = P x)
    (he : ∀ x, P x = (Fintype.card (Rows d k) : ℂ_[p])⁻¹ • ∑ g : Rows d k,
      char ℂ_[p] g • f (perm e g) x) :
    Stage.mean e p (fun σ => LinearMap.trace ℂ_[p] _ (through N (f σ) (hf σ))) =
      (finrank ℂ_[p] (Piece P N) : ℂ_[p]) := by
  let U := (Fintype.card (Rows d k) : ℂ_[p])⁻¹ • ∑ g : Rows d k,
    char ℂ_[p] g • through N (f (perm e g)) (hf (perm e g))
  have hz (x : V) : U (N.mkQ x) = N.mkQ (P x) := by
    simp only [U,he,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
    rfl
  refine Eq.trans ?_ (trace_piece P N U hp hz)
  simp only [U,Stage.mean,LinearMap.coe_mk,AddHom.coe_mk,map_smul,map_sum,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

variable [LinearOrder A]

theorem component_mean (J : Type) [Fintype J] (p h t : ℕ) [Fact p.Prime] :
    Stage.mean e p (coefficient E A J p h t) =
      (finrank ℂ_[p] (Y E e J ℂ_[p] 0 h t) : ℂ_[p]) :=
  by
    let S := space E A J ℂ_[p] 0 h t
    let P : Module.End ℂ_[p] S := project E e J ℂ_[p] 0 h t
    let N : Submodule ℂ_[p] S := relations E A J ℂ_[p] 0 h t
    let G : Perm A → Module.End ℂ_[p] S := act E J ℂ_[p] 0 h t
    have hi : ∀ σ, N ≤ N.comap (G σ) := act_keep (p:=p) (h:=h) (t:=t) (A:=A) (J:=J) E
    have hf : ∀ x : S, P (P x) = P x := project_fix (J:=J) (K:=ℂ_[p]) (ε:=0)
      (t:=t) (h:=h) E e
    have he := piece_average (p:=p) (V:=↥S) e N P G hi hf
      (project_apply (J:=J) (K:=ℂ_[p]) (ε:=0) (t:=t) (h:=h) E e)
    exact he
end Cancel
end GammaProg
end
end

/- Capacity -/
section
noncomputable section
open Finset Equiv GammaDwork Module
open GpFruit GpFruit.Thin.Ordered GpFruit.Word.Column
open GpFruit.Word.Slots (Rows perm char)
open scoped Classical
namespace GammaProg.Cancel
variable {p n d k t h : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (E : ℕ → Finset B) (e : A ≃ Fin d ⊕ Fin k)

open GpFruit.Nuclear.Cube.Bridge (pack pack_apply)
open GpFruit.Silent.Tate (reorder reorder_basis)

omit [Fintype A] in
lemma move_pack (π : Perm A) (x : Model.Dict E A ℂ_[p] t) :
    pack p _ (move E ℂ_[p] t π x) =
      reorder π (pack p ((A → Model.Letter E t) × Rank.Line.Mon B) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single w a =>
    obtain ⟨w,v⟩ := w
    rw [move_single,pack,Finsupp.linearCombination_single,
      Finsupp.linearCombination_single,map_smul]
    exact congrArg (a • ·) (reorder_basis (p:=p) π w v).symm

omit [Fintype J] in
lemma project_pack (x : space E A J ℂ_[p] 0 h t) (M : Finset J) :
    pack p _ ((project E e J ℂ_[p] 0 h t x).val M) =
      bare e p (Model.Letter E (0+t)) (Option B) (pack p _ (x.val M)) := by
  rw [project_at,bare_apply,map_smul,map_sum]
  apply congrArg
  refine sum_congr rfl fun g _ => ?_
  rw [map_smul,move_pack]

lemma piece_small (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (h : ℕ)
    (hd : Fintype.card B < d) (ht : t ≤ Fintype.card B) :
    finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h (t+1)) = 0 := by
  let E := Sigil.shelves B
  have hz (x : space E A J ℂ_[p] 0 h (t+1)) :
      classMap E e J ℂ_[p] 0 h (t+1) x = 0 := by
    rw [positive_zero E e (by omega)]
    apply Subtype.ext
    funext M
    have hl' : Fintype.card (Fin (Fintype.card B+1-(t+1)) ⊕ ↥(E (t+1))) < d := by
      rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
      have he : (E (t+1)).card = t := by simp [E,Sigil.shelves,Stage.shelf_card _ ht]
      omega
    let _ : Fintype (Model.Letter E (0+(t+1))) := Model.alphabet E _
    have hl : Fintype.card (Model.Letter E (0+(t+1))) < d :=
      lt_of_eq_of_lt (Fintype.card_congr (Equiv.cast
        (show Model.Letter E (0+(t+1)) = (Fin (Fintype.card B+1-(t+1)) ⊕ ↥(E (t+1)))
          from congrArg (Model.Letter E) (Nat.zero_add (t+1))))) hl'
    have hh := project_pack E e x M
    rw [bare_zero _ _ _ hl,zero_apply] at hh
    apply Finsupp.ext
    intro i
    rw [← pack_apply (p:=p),hh]
    rfl
  have : Subsingleton (Y E e J ℂ_[p] 0 h (t+1)) := by
    constructor
    intro x y
    obtain ⟨u,rfl⟩ := representatives E e x
    obtain ⟨v,rfl⟩ := representatives E e y
    rw [hz,hz]
  exact finrank_zero_of_subsingleton

lemma ground_small (p : ℕ) [Fact p.Prime] (J : Type) [Fintype J] (h : ℕ)
    (hd : Fintype.card B < d) :
    finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h 0) = 0 := by
  have hw : shellImage e p B h = ⊥ := by
    rw [shellImage,LinearMap.range_eq_bot,← ContinuousLinearMap.comp_assoc]
    change ((Fiber.Shell.P p A (none:Option B)).comp (bare e p (Option B) (Option B)) |>.comp
      (Fiber.Shell.layer p Fiber.Shell.degree h)).toLinearMap = 0
    rw [wide_saturated e p hd,ContinuousLinearMap.zero_comp]
    rfl
  rw [ground_finrank,hw,finrank_bot]
end Cancel
end GammaProg
end
end

/- EulerTrace -/
section
noncomputable section
open Finset Equiv GammaDwork Module
open GpFruit GpFruit.Thin.Ordered GpFruit.Word.Column
open GpFruit.Word.Slots (Rows perm char)
open scoped Classical
namespace GammaProg.Cancel
variable {p n d k t h : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (e : A ≃ Fin d ⊕ Fin k)

open GpFruit.Rank
variable [LinearOrder A] [LinearOrder J]

def val (B J : Type) [Fintype B] [Fintype J] (p h t : ℕ) [Fact p.Prime] : ℤ :=
  finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h t)

def alt (B J : Type) [Fintype B] [Fintype J] (p h : ℕ) [Fact p.Prime] : ℤ :=
  val e B J p h 0 - ∑ l ∈ range (Fintype.card B+1), (-1:ℤ)^l * val e B J p h (l+1)

def path (A B J : Type) [Fintype A] [Fintype B] [Fintype J] (p h : ℕ) [Fact p.Prime]
    (π : Perm A) : ℂ_[p] :=
  coefficient (Sigil.shelves B) A J p h 0 π - ∑ l ∈ range (Fintype.card B+1),
    (-1:ℂ_[p])^l * coefficient (Sigil.shelves B) A J p h (l+1) π

omit [LinearOrder J] in
lemma cycle_mean (B J : Type) [Fintype B] [Fintype J] (p h : ℕ) [Fact p.Prime] :
    Stage.mean e p (path A B J p h) = (alt e B J p h:ℂ_[p]) := by
  let F := coefficient (Sigil.shelves B) A J p h
  have he : path A B J p h = F 0 -
      (fun π => ∑ l ∈ range (Fintype.card B+1), (-1:ℂ_[p])^l * F (l+1) π) := rfl
  rw [he,map_sub,Stage.mean_sum]
  simp only [F,Stage.mean_mul,component_mean,alt,val,Int.cast_sub,Int.cast_sum,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]

omit [LinearOrder A] [LinearOrder J] in
lemma path_central (u v : Perm A) :
    path A B J p h (u*v) = path A B J p h (v*u) := by
  simp only [path,central _ u v]

omit [LinearOrder A] [LinearOrder J] in
lemma wide_alt (J : Type) [Fintype J] (p h : ℕ) [Fact p.Prime] (hd : Fintype.card B < d) :
    alt e B J p h = 0 := by
  unfold alt val
  rw [ground_small e p J h hd,Nat.cast_zero,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro l hl
  rw [piece_small e p J h hd (Nat.le_of_lt_succ (mem_range.mp hl)),Nat.cast_zero,mul_zero]

lemma short_alt (e : A ≃ Fin d ⊕ Fin (n-d)) (J : Type) [Fintype J] [LinearOrder J]
    (p h : ℕ) [Fact p.Prime] (hd : d < Fintype.card B) (hj : Fintype.card J = Fintype.card B+1) :
    alt e B J p h = euler n (Fintype.card B+1) d h := by
  rw [alt,Full.euler_sum]
  refine congrArg₂ (· - ·) (Rank.Facial.word_ground p e B J hd h).symm ?_
  refine sum_congr rfl fun t ht => congrArg (_ * ·) ?_
  exact (Full.succ_count e J ℂ_[p] B hj (Nat.le_of_lt_succ (mem_range.mp ht)) h).symm

lemma last_alt (e : A ≃ Fin (Fintype.card B) ⊕ Fin (n-Fintype.card B))
    (p h : ℕ) [Fact p.Prime] (hb : 1 ≤ Fintype.card B)
    (hn : Fintype.card B < n) (hj : Fintype.card J = Fintype.card B+1) :
    (-1:ℤ)^Fintype.card B * alt e B J p h =
      -∑ d ∈ range (Fintype.card B), (-1:ℤ)^d * euler n (Fintype.card B+1) d h := by
  have ha : Fintype.card A = n := by
    rw [Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];omega
  apply Int.cast_injective (α:=ℂ_[p])
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_pow,Int.cast_sum]
  refine top_mean (u:=fun d => (euler n (Fintype.card B+1) d h:ℂ_[p]))
    (by omega) hn.le (Fintype.equivFinOfCardEq ha).symm (path A B J p h) _ ?_ ?_ ?_
  · intro d hd f
    rw [cycle_mean,short_alt f _ _ _ hd hj]
  · intro f
    rw [equal_mean f e path_central,cycle_mean]
  intro d hd _ f
  rw [cycle_mean,wide_alt f _ _ _ hd,Int.cast_zero]

section
omit [LinearOrder A] [LinearOrder J] [Fintype A] [Fintype B] [Fintype J]
def kernel (b d : ℕ) (f : ℕ → ℕ) : ℤ :=
  ∑ i ∈ range (d+1), ((b-i).choose (d-i) * f i : ℕ)

lemma step_kernel (b d : ℕ) (f : ℕ → ℕ) :
    kernel (b+1) (d+1) f =
      ((b+1).choose (d+1):ℤ) * f 0 + kernel b d (fun i => f (i+1)) := by
  rw [kernel,sum_range_succ',kernel,add_comm]
  simp only [Nat.sub_zero,Nat.add_sub_add_right,Nat.cast_mul]

lemma signed_kernel (b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (b+1), (-1:ℤ)^i * kernel b i f = (-1:ℤ)^b * f b := by
  induction b generalizing f with
  | zero => simp [kernel]
  | succ b ih =>
    have hm := congrArg (fun z : ℤ => z * f 0)
      (Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero b))
    rw [sum_range_succ'] at hm
    rw [sum_range_succ']
    simp only [step_kernel,mul_add,sum_add_distrib]
    have hz : kernel (b+1) 0 f = f 0 := by simp [kernel]
    have hsum : (∑ i ∈ range (b+1), (-1:ℤ)^(i+1) * kernel b i (fun j => f (j+1))) =
        -((-1:ℤ)^b * f (b+1)) := by
      simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,ih]
    rw [hsum,hz,pow_zero,one_mul]
    simp only [sum_mul,add_mul,pow_zero,one_mul,Nat.choose_zero_right,Nat.cast_one,
      zero_mul,mul_assoc] at hm
    rw [pow_succ,mul_neg_one]
    linarith
end

lemma last_sum (e : A ≃ Fin (Fintype.card B) ⊕ Fin (n-Fintype.card B))
    (p : ℕ) [Fact p.Prime] (hb : 1 ≤ Fintype.card B)
    (hn : Fintype.card B < n) (hj : Fintype.card J = Fintype.card B+1) :
    let b := Fintype.card B
    let s := n-(b+1)
    (∑ h ∈ range (s+1), alt e B J p h) + (b+s).choose s =
      (Ranks.row (b+1) b s:ℤ) := by
  intro b s
  let f (i : ℕ) := (2*b-i+s).choose s
  have hk (i : ℕ) (hi : i ≤ b) : kernel b i f = Ranks.row (b+1) i s := by
    rw [Ranks.row,ite_eq_left (by omega),Nat.add_sub_cancel,show 2*(b+1)-2 = 2*b by omega,
      Ranks.P,Nat.cast_sum]
    rfl
  have hm : ∑ i ∈ range b, (-1:ℤ)^i * kernel b i f =
      -((-1:ℤ)^b * ∑ h ∈ range (s+1), alt e B J p h) := by
    rw [mul_sum,← sum_neg_distrib]
    have he (h : ℕ) : -((-1:ℤ)^b * alt e B J p h) =
        ∑ i ∈ range b, (-1:ℤ)^i * euler n (b+1) i h := by
      rw [last_alt e p h hb hn hj,neg_neg]
    simp_rw [he]
    rw [sum_comm (s:=range (s+1))]
    apply sum_congr rfl
    intro i hi
    have h0 := mem_range.mp hi
    rw [hk i h0.le,Full.row_eq (by dsimp [b]; omega : 2 ≤ b+1) (by exact hn : b+1 ≤ n)
      (by omega),mul_sum]
  have hx := signed_kernel b f
  rw [sum_range_succ,hm,hk b le_rfl,show f b = (b+s).choose s by unfold f; rw [show 2*b-b=b by omega]] at hx
  apply mul_left_cancel₀ (pow_ne_zero b (by norm_num : (-1:ℤ) ≠ 0))
  rw [mul_add]
  linarith

lemma last_stop (e : A ≃ Fin (Fintype.card B) ⊕ Fin (n-Fintype.card B))
    (p : ℕ) [Fact p.Prime] (hb : 1 ≤ Fintype.card B)
    (hn : Fintype.card B < n) (hj : Fintype.card J = Fintype.card B+1)
    (hh : n-(Fintype.card B+1) < h) : alt e B J p h = 0 := by
  have he := last_alt e p h hb hn hj
  have hz (d : ℕ) (hd : d ∈ range (Fintype.card B)) : euler n (Fintype.card B+1) d h = 0 := by
    rw [euler_exact (by omega) hn (by simpa using mem_range.mp hd),ite_eq_right hh.not_ge]
  rw [sum_eq_zero (fun d hd => by rw [hz d hd,mul_zero]),neg_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by norm_num))
end Cancel
end GammaProg
end
end

/- TopRank -/
section
noncomputable section
namespace GammaProg.Ranks
def score (m d s : ℕ) :=
  row m d s - if d+1=m then (m-1+s).choose s else 0
lemma score_le (m d s : ℕ) : score m d s ≤ row m d s := Nat.sub_le _ _
end GammaProg.Ranks

open Finset Equiv Module GpFruit.Thin.Ordered GpFruit
open scoped Classical
namespace GammaProg.Full
open GpFruit.Word.Column GpFruit.Word.Slots
variable {A B J K : Type} [Fintype A] [Fintype B] [Field K] [Fintype J] [LinearOrder J]
  {E : ℕ → Finset B} {D : Model.Arrows E K J} {h t d k r : ℕ} {β : J → K}
  {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}

open Rank
variable [LinearOrder A] [CharZero K]
section
variable {V : ℕ → Type} [∀ t, AddCommGroup (V t)] [∀ t, Module K (V t)]
  [∀ t, FiniteDimensional K (V t)]

omit [CharZero K] in
theorem rank_from_alt {b : ℕ} (L : ∀ t, V (t+1) →ₗ[K] V t)
    (htop : L (b+1) = 0)
    (hker : ∀ t ≤ b, LinearMap.ker (L t) ≤ LinearMap.range (L (t+1)))
    (him : ∀ t, 0 < t → t ≤ b → LinearMap.range (L (t+1)) ≤ LinearMap.ker (L t)) :
    (finrank K (V 0 ⧸ LinearMap.range (L 0)):ℤ) ≤ (finrank K (V 0):ℤ) -
      ∑ t ∈ range (b+1), (-1:ℤ)^t * (finrank K (V (t+1)):ℤ) := by
  let w (t : ℕ) := finrank K (LinearMap.range (L t))
  have hw : w (b+1) = 0 := by simp [w,htop]
  have hu : (∑ t ∈ range (b+1), (-1:ℤ)^t *
      (finrank K (V (t+1)):ℤ)) ≤ (w 0:ℤ) := by
    refine le_trans ?_ (le_of_eq ((boundaries_cancel w b).trans (by simp [hw])))
    refine sum_le_sum fun t ht => ?_
    have hu : t ≤ b := Nat.le_of_lt_succ (mem_range.mp ht)
    have he := (L t).finrank_range_add_finrank_ker
    by_cases he0 : t = 0
    · rw [he0,pow_zero,one_mul,one_mul]
      subst t
      have hm := Submodule.finrank_mono (hker 0 hu)
      unfold w
      omega
    rw [le_antisymm (hker t hu) (him t (Nat.pos_of_ne_zero he0) hu)] at he
    rw [← he,Nat.cast_add]
  have he := (LinearMap.range (L 0)).finrank_quotient_add_finrank
  change _ + w 0 = _ at he
  omega
end
variable [LinearOrder (Option B)]
variable {D : Model.Arrows (Sigil.shelves B) K J}
    (e : A ≃ Fin d ⊕ Fin (r-d)) (H : Preserves (Sigil.shelves B) D β A 0 h)
open GammaDwork
variable {p : ℕ} [Fact p.Prime]
variable {D₁ : Model.Arrows (Sigil.shelves B) ℂ_[p] J} {b₁ : J → ℂ_[p]}
    {a₁ : B → ℂ_[p]} {s₁ : B → ℂ_[p]ˣ}

theorem exact_component
    (H : Preserves (Sigil.shelves B) D₁ b₁ A 0 h)
    (ha : Rank.Line.Nodes a₁) (hg : General a₁ s₁ b₁)
    (hj : Fintype.card J = Fintype.card B+1) (hb : 1 ≤ Fintype.card B)
    (hc : Model.Correct (Sigil.shelves B) a₁ s₁ ι D₁) :
    (finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h 0 ⧸ LinearMap.range (f e H 0)):ℤ) ≤
      Cancel.alt e B J p h := by
  have he := exact_all A ha (Or.inl hg) hj hb (shelves_valid B) hc h
  refine rank_from_alt (b:=Fintype.card B) (f e H) ?_ ?_ ?_
  · rw [← hj]; exact all_top e H
  · exact fun t ht => kernel_le e H he (by omega)
  · exact fun t ht _ => image_le e H hb (shelves_valid B) ha hc hj ht

theorem sum_score (hj : Fintype.card J = Fintype.card B+1)
    (hr : Fintype.card B+1 ≤ r) (hb : 1 ≤ Fintype.card B) (hd : d ≤ Fintype.card B)
    (ha : Rank.Line.Nodes a₁) (hg : General a₁ s₁ b₁)
    (hc : Model.Correct (Sigil.shelves B) a₁ s₁ ι D₁)
    (u : Finset ℕ) :
    (∑ h ∈ u, finrank ℂ_[p] (Y (Sigil.shelves B) e J ℂ_[p] 0 h 0 ⧸
      LinearMap.range (f e (preserves_full A b₁ h hj rfl hc) 0))) ≤
      Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1)) := by

  rcases hd.eq_or_lt with hd | hd
  · subst d
    let S := range (r-(Fintype.card B+1)+1)
    have hi (h : ℕ) := exact_component e (preserves_full A b₁ h hj rfl hc) ha hg hj hb hc
    apply Int.ofNat_le.mp
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum fun i _ => hi i) ?_
    have hn (h : ℕ) : 0 ≤ Cancel.alt e B J p h := (Int.natCast_nonneg _).trans (hi h)
    have hh : ∑ i ∈ u, Cancel.alt e B J p i ≤ ∑ i ∈ S, Cancel.alt e B J p i := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂:=S))
        (fun i _ _ => hn i)) (le_of_eq ?_)
      symm
      apply sum_subset subset_union_right
      intro i _ hu
      exact Cancel.last_stop e p hb hr hj (by simp only [S,mem_range] at hu;omega)
    refine hh.trans ?_
    have hx := Cancel.last_sum e p hb hr hj
    dsimp only at hx
    have hg₀ : 0 ≤ ∑ i ∈ S, Cancel.alt e B J p i := sum_nonneg fun i _ => hn i
    unfold S at *
    rw [Ranks.score,ite_eq_left rfl,Nat.add_sub_cancel]
    omega
  · rw [Ranks.score,ite_eq_right (by omega : d+1 ≠ Fintype.card B+1),Nat.sub_zero]
    exact sum_bound e hj hr hd ha (Or.inl hg) hc u
end Full
end GammaProg
end
end

/- TopPeak -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg Module
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate Thin.Ordered Word
variable {p d k h r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable {e : A ≃ Fin d ⊕ Fin k} {hb : 1 ≤ Fintype.card B} {S : Stage p B}
    {β : Option B → ℂ_[p]} {F : Ball p (Letters B A 0) →L[ℂ_[p]] V}

variable [LinearOrder (Option B)]

variable [LinearOrder A] {e' : A ≃ Fin d ⊕ Fin (r-d)}

theorem Witness.h0_ext {v : Option B → ℂ_[p]}
    (H : Witness e' hb S v F) (hv : ∀ i, v i ≠ 0)
    (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B) :
    Nuclear.Within F.toLinearMap.range
      (Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  let φ := (padicValSubring p).subtype
  obtain ⟨β,G,hβ,hG,he⟩ := H.generic hv (Sigil.alpha φ S) (Sigil.scales φ S)
  have he' : F.toLinearMap.range = G.toLinearMap.range := SetLike.ext' he.symm
  rw [he']
  apply bounded_spans
  intro h
  obtain ⟨hf,hm⟩ := hG.levels h
  exact ⟨hf,hm.trans (Full.sum_score e' Fintype.card_option hr hb hd
    (Fiber.Symbol.alpha_nodes φ S) hβ (stencil_correct hb S φ) (range h))⟩
end Stage
end GpFruit
end

open GammaProg GammaDwork Finset Equiv
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate
variable {p d k r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)
variable [LinearOrder A] [LinearOrder (Option B)] (e' : A ≃ Fin d ⊕ Fin (r-d))

theorem ground_ext (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B)
    (C : Data p (Option B) (Letters B A))
    (hp : C.proj 0 = project e' p B 0) (he : C.D 0 = diff A hb S 0) :
    Nuclear.Within (⊤ : Submodule ℂ_[p] C.baseSpace)
      (Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  have hc := C.baseK_closed
  exact ground_via hb S e' hs hr C hp he (fun _ _ hw hv => hw.h0_ext hv hr hd)

theorem positive_ext (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d ≤ Fintype.card B)
    (C : Data p (Option B) (Letters B A))
    (hp : C.proj 0 = project e' p B 0) (he : C.D 0 = diff A hb S 0)
    {R : ℝ} (hR : 0 < R) (hl : C.High false R) (hq : C.High true R)
    (s : Finset ℂ_[p]) (h : ∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * R) :
    (∑ z ∈ s, (C.total.folded.localChain z).hdim) ≤
      Ranks.score (Fintype.card B+1) d (r-(Fintype.card B+1)) :=
  C.total.sum_hdim 0 (C.kill_rest none hR hl hq)
    (ground_ext hb S e' hs hr hd C hp he) s h
end Stage
end GpFruit
end

/- Probe -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

def probe (b n d : ℕ) [NeZero b] (τ : Perm (Fin (t+1))) (x y : Fin (t+1) → Bar p) :=
  if d = t then crown b n τ x y else signal b n d τ x y

lemma probe_lt (hd : d < t) :
    probe b n d τ x y = signal b n d τ x y := ite_eq_right hd.ne

lemma probe_eq : probe b n t τ x y = crown b n τ x y := ite_eq_left rfl

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]

theorem signed_probe (h : Regular b τ x y) (hp : 2 ≤ p)
    (ht : 1 ≤ Fintype.card (Fin t)) (hd : d ≤ t) (hn : d < n) :
    Signed (probe b n d τ x y)
      (scale (sign p τ n) (period n d hp ht h).even)
      (scale (sign p τ n) (period n d hp ht h).odd) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    rw [probe_eq]
    exact signed_crown hp ht h hn
  rw [probe_lt hd]
  exact signed h hp ht hd hn

lemma low_mass_ext (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (hd : d ≤ t) (hn : t+1 ≤ n)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * GpFruit.radius p (n-(t+1))^b) :
    (∑ z ∈ u, ((period n d hp ht h).localChain z).hdim) ≤ Ranks.score (t+1) d (n-(t+1)) := by
  let C := Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)
  have hc := place_clear h.distinct h.units 0
  have ha := Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin t)) = t+1 by simp)
  have hh (side) : C.High side (GpFruit.radius p (n-(t+1))^b) :=
    Stage.high _ hp ht ha (cardPos (show d ≤ n by omega)) (by simpa using hn)
      side (place_cycle h.based) hc
  have h0 := Stage.positive_ext ht (place h.distinct y 0)
    (r:=n) (d:=d) (Equiv.refl (Positions n d)) (prior_stage h) (by simpa) (by simpa) C rfl rfl
    (pow_pos (GpFruit.radius_pos _ _) _) (hh false) (hh true) u hu
  rw [Fintype.card_fin] at h0
  exact h0

theorem low_plus_ext (h : Regular b τ x y) (hp : 2 ≤ p) (ht₀ : 1 ≤ t)
    (hd : d ≤ t) (hn : t+1 ≤ n)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, Limited p b (n-(t+1)) z)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd₀ : PowerData (probe b n d τ x y) r a c)
    (hr : u ⊆ r) : (∑ z ∈ u,a z) ≤ Ranks.score (t+1) d (n-(t+1)) := by
  have ht : 1 ≤ Fintype.card (Fin t) := by rw [Fintype.card_fin];omega
  let f (z : ℂ_[p]) := z⁻¹ * sign p τ n
  have hf : Function.Injective f := fun _ _ hij =>
    inv_injective (mul_right_cancel₀ (sign_ne p τ n) hij)
  have hl : ∀ z ∈ u.image f, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * GpFruit.radius p (n-(t+1))^b := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    refine ⟨mul_ne_zero (inv_ne_zero (hu w hw).ne) (sign_ne _ _ _),?_⟩
    unfold f
    rw [norm_inv,norm_mul,norm_inv,sign_norm,mul_one,inv_inv]
    exact hu w hw
  have hm := low_mass_ext (d:=d) h hp ht hd hn _ hl
  rw [sum_image hf.injOn] at hm
  refine le_trans (sum_le_sum fun z hz => ?_) hm
  rw [((signed_probe h hp ht hd (by omega : d < n)).orders hd₀ (hr hz)).1,scale_dim,scale_dim]
  exact (period n d hp ht h).local_euler (mul_ne_zero (inv_ne_zero (hu z hz).ne) (sign_ne _ _ _))

open GpFruit.Nuclear.Cube GammaProg.Pins
variable {D : ℕ} [NeZero D]
variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y) (hD : τ^D = 1)
theorem low_minus_ext (hd : d ≤ t) (hn : t+1 ≤ n) (w : ℂ_[p])
    (hw : Limited p (b*D) (n-(t+1)) w)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, z^D = w)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd₀ : PowerData (probe b n d τ x y) r a c)
    (hr : u ⊆ r) : (∑ z ∈ u,c z) ≤
      (endpoint n d hp ht h hD).odd.dim w⁻¹ - (endpoint n d hp ht h hD).even.dim w⁻¹ := by
  let f (z : ℂ_[p]) := z⁻¹ * sign p τ n
  have hf : Function.Injective f := fun _ _ hij =>
    inv_injective (mul_right_cancel₀ (sign_ne p τ n) hij)
  have ha (z) (hz : z ∈ u) : f z ≠ 0 := mul_ne_zero
    (inv_ne_zero (by rintro rfl;exact hd₀.1 (hr hz))) (sign_ne _ _ _)
  have h0 : 0 ∉ u.image f := by
    intro h'
    obtain ⟨z,hz,he⟩ := mem_image.mp h'
    exact ha z hz he
  have h1 (v) (hv : v ∈ u.image f) : v^D = w⁻¹ := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    rw [show f z = z⁻¹ * sign p τ n from rfl,mul_pow,sign_split p n hD,mul_one,inv_pow,hu z hz]
  have hw' := inv_ne_zero hw.ne
  have h2 := (board_runs (n:=n) (d:=d) hp ht h D).bound (NeZero.pos D) _ h0 hw' h1
  rw [sum_image hf.injOn] at h2
  let H := h.power D
  have hb := board_high (n:=n) (d:=d) hp ht H (by omega) hn
  refine le_trans (sum_le_sum fun z hz => ?_) (h2.trans
    ((board n d hp ht H).selected_bound (stationary hp ht h hD)
      (pow_pos (GpFruit.radius_pos _ _) _) (hb false) (hb true) hw' (by rw [inv_inv]; exact hw)))
  rw [((signed_probe h hp ht hd (by omega : d < n)).orders hd₀ (hr hz)).2,scale_dim,scale_dim]
  exact (period n d hp ht h).shift.local_euler (ha z hz)
end Labels
end GammaProg
end
end

/- ProbeMass -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

lemma integral_probe (h : Regular b τ x y) (hd : d ≤ n) :
    IntegralTrace (probe b n d τ x y) := by
  unfold probe
  split
  · rename_i he
    exact integral_unit (IntegralTrace.sum (range t)
      (fun i j => (-1:ℤ)^i * signal b n i τ x y j)
      (fun i hi => integral_unit (h.integral (by have := mem_range.mp hi;omega)) i)).neg t
  exact h.integral hd

lemma growth_probe (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    Orbit.Growth (Real.sqrt (p^b:ℕ)) s (probe b (t+1+s) d τ x y) := by
  unfold probe
  split
  · have hg (i : ℕ) : Orbit.Growth (Real.sqrt (p^b:ℕ)) s
        (signal b (t+1+s) (min i t) τ x y) :=
      h.growth (by omega) (by omega) s
    unfold Orbit.Growth at hg
    choose C hc hg using hg
    refine ⟨∑ i ∈ range t, C i,sum_nonneg fun i _ => hc _,fun j hj => ?_⟩
    simp only [crown,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_sum,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rw [sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    simpa only [min_eq_left (mem_range.mp hi).le] using hg i j hj
  exact h.growth (by omega) (by omega) s

theorem finite_probe (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    ∃ (r : Finset ℂ_[p]) (a c : ℂ_[p] → ℕ), PowerData (probe b (t+1+s) d τ x y) r a c := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  have hq : 1 ≤ Real.sqrt (p^b:ℕ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  exact (signed_probe h hp (by simpa) hd (show d < t+1+s by omega)).finite
    (integral_probe h (by omega)) hq (growth_probe h ht hd s)

theorem probe_rank (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hr : PowerData (probe b (t+1+s) d τ x y) r a c) :
    (s+12) * (∑ z ∈ r,a z) ≤ 11*(s+2)*score (t+1) d s := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  refine (hr.mass_bound (growth_probe h ht hd s)).trans (Nat.mul_le_mul_left _ ?_)
  have hs := low_plus_ext h hp ht hd (Nat.le_add_right (t+1) s)
    (light (GpFruit.radius p s ^ b) r) ?_ hr (filter_subset _ _)
  · simpa only [Nat.add_sub_cancel_left] using hs
  intro z hz
  rw [Nat.add_sub_cancel_left]
  exact (mem_filter.mp hz).2
end Labels
end GammaProg
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Uniform
section
/- Ends -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

lemma full_cancel (hg : g.Monic) (ha : IsCoprime a g) (hn : 1 ≤ n) :
    (∑ i ∈ range (n+1), (prog n i g a:ℂ)) = 0 := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  apply mul_left_cancel₀ (show (phi g : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (phi_pos hg).ne')
  rw [mul_zero,mul_sum]
  simp_rw [← invert hg ha]
  rw [sum_comm]
  apply sum_eq_zero
  intro χ _
  rw [← mul_sum]
  apply mul_eq_zero_of_right
  have h (i) (hi : i ∈ range (n+1)) : tw χ n i = mob χ (n-i)*charCoeff χ i :=
    (tw_eq χ (Nat.le_of_lt_succ (mem_range.mp hi))).trans (mul_comm _ _)
  rw [sum_congr rfl h,← sum_range_reflect]
  have he := convolution χ n
  rw [ite_eq_right (by omega : n ≠ 0)] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-1-i = n-i by omega,show n-(n-i)=i by omega]

lemma large_prog (hg : g.Monic) (ha : IsCoprime a g) (hd : g.natDegree ≤ d) (hn : d ≤ n) :
    (prog n d g a:ℂ) = (Fintype.card K:ℂ)^(d-g.natDegree) * mob (g:=g) 1 (n-d) := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  apply mul_left_cancel₀ (show (phi g : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (phi_pos hg).ne')
  rw [← invert hg ha,sum_eq_single_of_mem 1 (mem_univ _)]
  · have hu : IsUnit (Ring.inverse (AdjoinRoot.mk g a)) :=
      isUnit_iff_exists_inv.mpr ⟨_,Ring.inverse_mul_cancel _ (mk_unit_iff.mpr ha)⟩
    rw [phase,MulChar.one_apply hu,one_mul,tw_eq _ hn,← L,stable hg hd]
    ring
  intro χ _ hχ
  rw [tw_eq _ hn,coeff_vanish hg hχ hd,zero_mul,mul_zero]

def correction (g : K[X]) (s : ℕ) :=
  ∑ i ∈ range (s+1), (Fintype.card K:ℂ)^i * mob (g:=g) 1 (s-i)

theorem head (hg : g.Monic) (he : g.natDegree = m) (ha : IsCoprime a g) (hm : 1 ≤ m) (s : ℕ) :
    (∑ i ∈ range m, (prog (m+s) i g a:ℂ)) = -correction g s := by
  have h := full_cancel (n:=m+s) hg ha (by omega)
  rw [Nat.add_assoc,sum_range_add] at h
  rw [eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ h
  unfold correction
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have := mem_range.mp hi
  rw [large_prog hg ha (by omega) (by omega),he,Nat.add_sub_cancel_left,Nat.add_sub_add_left]

lemma correction_succ (g : K[X]) (s : ℕ) :
    correction g (s+1) = mob (g:=g) 1 (s+1) + Fintype.card K * correction g s := by
  rw [correction,correction,sum_range_succ',add_comm,Nat.sub_zero,pow_zero,one_mul,mul_sum]
  simp only [pow_succ',mul_assoc,Nat.add_sub_add_right]

lemma correction_series (hg : g.Monic) : ∃ f : PowerSeries ℂ,
    f*(poly g : PowerSeries ℂ) = 1 ∧
    (∀ s, correction g s = PowerSeries.coeff s f) ∧
      ∀ s, ‖correction g s‖ ≤ Nat.multichoose g.natDegree s := by
  obtain ⟨f,hf,hh⟩ := smooth hg
  have hc (s) : correction g s = PowerSeries.coeff s f := by
    induction s with
    | zero =>
      have he := congrArg (PowerSeries.coeff 0) hf
      simp [eulerFactor,Polynomial.coe_sub,Polynomial.coe_mul,mul_sub,← mul_assoc] at he
      simpa [correction]
    | succ n ih =>
      have he := congrArg (PowerSeries.coeff (n+1)) hf
      rw [PowerSeries.coeff_mk,factor_step] at he
      rw [correction_succ,he,ih]
      ring
  refine ⟨f,?_,hc,fun s => by rw [hc];exact hh _⟩
  rw [formal hg,mul_left_comm,← hf,mul_comm]
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk,L,convolution]
end Principal
end GammaProg
end
end

/- SplitPrincipal -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Principal
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ}

open GammaProg.Word

def Linear (g : K[X]) (m : ℕ) := ∃ c : Fin m → K, Function.Injective c ∧ g = rootPoly c

omit [Fintype K] [DecidableEq K] in
lemma Linear.monic (hg : Linear g m) : g.Monic := by
  obtain ⟨c,_,rfl⟩ := hg
  exact rootPoly_monic c

omit [Fintype K] [DecidableEq K] in
lemma Linear.degree (hg : Linear g m) : g.natDegree = m := by
  obtain ⟨c,_,rfl⟩ := hg
  rw [rootPoly_degree,Fintype.card_fin]

lemma Linear.shift (hg : Linear g m) {E : Type} [Field E] [Fintype E] [Algebra K E]
    [Module.Finite K E] (he : Module.finrank K E = n) :
    psi (g := g) 1 n - (Fintype.card K : ℂ)^n = -(m:ℂ) := by
  obtain ⟨c,hc,rfl⟩ := hg
  let A := univ.image ((algebraMap K E) ∘ c)
  have hs : A.card = m := by
    unfold A
    rw [card_image_of_injective _ ((algebraMap K E).injective.comp hc),
      card_univ,Fintype.card_fin]
  have hz (x : E) : x ∈ A ↔ aeval x (rootPoly c) = 0 := by
    simp only [A,Function.comp_apply,mem_image,mem_univ,true_and,rootPoly,map_prod,map_sub,aeval_X,aeval_C]
    rw [prod_eq_zero_iff]
    simp only [mem_univ,true_and,sub_eq_zero]
    exact exists_congr fun _ => eq_comm
  have hq : (Fintype.card K : ℂ)^n = ∑ _x : E, (1:ℂ) := by
    symm
    rw [sum_const,nsmul_eq_mul,card_univ,Module.card_eq_pow_finrank (K:=K),he,
      Nat.cast_pow,mul_one]
  rw [psi_orbit _ he,hq,← sum_sub_distrib]
  rw [← sum_subset (subset_univ A) (fun x _ hx =>
    sub_eq_zero.mpr (one_nonroot (mt (hz x).mpr hx)))]
  rw [sum_congr rfl (g:=fun _ => (-1:ℂ)) (by
    intro x hx
    have hu : ¬ IsUnit (AdjoinRoot.mk (rootPoly c) (orbitPoly K x)) := by
      intro h
      obtain ⟨u,v,hg⟩ := mk_unit_iff.mp h
      apply_fun (aeval x) at hg
      simp only [map_add,map_mul,orbit_zero,(hz x).mp hx,mul_zero,add_zero,map_one] at hg
      exact zero_ne_one hg
    rw [MulChar.map_nonunit _ hu,zero_sub]),sum_const,nsmul_eq_mul,hs,mul_neg_one]

theorem Linear.exact (hg : Linear g m) (hn : 1 ≤ n) :
    psi (g := g) 1 n - (Fintype.card K : ℂ)^n = -(m:ℂ) := by
  obtain ⟨p, hchar, b, hp, hq⟩ := FiniteField.card' K
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero n := ⟨by omega⟩
  let E := FiniteField.Extension K p n
  let _ := Fintype.ofFinite E
  exact hg.shift (E:=E) (FiniteField.finrank_extension K p n)

variable {L : Type} [Field L] [Fintype L] [DecidableEq L] {g' : L[X]}

lemma Linear.poly_eq (hg : Linear g m) (hg' : Linear g' m) : poly g = poly g' := by
  ext n
  rw [poly_coeff hg.monic,poly_coeff hg'.monic]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [u_zero,u_zero]
    | succ n =>
      apply mul_left_cancel₀ (show ((n+1:ℕ):ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [← shifted_newton,← shifted_newton]
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi,_⟩ := mem_Icc.mp hi
      rw [hg.exact hi,hg'.exact hi,ih _ (by omega)]

lemma Linear.correction_eq (hg : Linear g m) (hg' : Linear g' m) (s : ℕ) :
    correction g s = correction g' s := by
  obtain ⟨f,hf,h,_⟩ := correction_series hg.monic
  obtain ⟨f',hf',h',_⟩ := correction_series hg'.monic
  rw [hg.poly_eq hg'] at hf
  have he : f = f' := by
    calc
      f = f * (f' * (poly g' : PowerSeries ℂ)) := by rw [hf',mul_one]
      _ = f' := by rw [mul_left_comm,hf,mul_one]
  rw [h,h',he]
end Principal
end GammaProg
end
end

/- ReadProbe -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j i : ℕ} [Fact p.Prime] [NeZero b]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GammaProg.Principal (correction)

theorem Regular.read (h : Regular b π α β) (n : ℕ) :
    ∃ g ∈ mon (F:=FExt p b 1) m, (π = 1 → Principal.Linear g m) ∧
      ∃ a, IsCoprime a g ∧ ∀ d ≤ n, (measured b n d π α β : ℂ) =
        (twist π : ℂ) * (-1:ℂ)^d * (prog n d g a : ℂ) := by
  obtain ⟨g,hg,hs,hr,a,ha,hv⟩ := h.polys (base p b) (base_card p b) n
  have hn (z : Bar p) : z ∈ (g.map (base p b)).roots ↔ ∃ j, α j = z := by
    rw [hr,rootPoly_roots,bag,Multiset.mem_map]
    simp
  refine ⟨g,hg,?_,a,ha,?_⟩
  · intro hπ
    subst π
    have hx (i : Fin m) : α i ∈ Set.range (base p b) := by
      apply (fixed_bar (base p b) (base_card p b) _).mp
      rw [iterateFrobenius_def]
      exact (h.roots i).symm
    choose c hc using hx
    refine ⟨c,fun i j hij => h.distinct (by rw [← hc,← hc,hij]),?_⟩
    apply Polynomial.map_injective (base p b) (base p b).injective
    rw [hr,rootPoly,rootPoly,Polynomial.map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub,map_X,map_C,hc]
  intro d hd
  have he : measured b n d π α β = twist π * (-1:ℤ)^d * signedClass n d g a := by
    conv_lhs => rw [← hv,measured_eq (base p b) (base_card p b) hd hs _ _ _ hn]
  rw [he,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    ← actual hd g a,Complex.ofReal_intCast]

theorem single_error (h : Regular b τ x y) (s : ℕ) :
    ∃ g ∈ mon (F:=FExt p b 1) (t+1), (τ = 1 → Principal.Linear g (t+1)) ∧
    (signal b (t+1+s) t τ x y 1:ℂ) - (probe b (t+1+s) t τ x y 1:ℂ) =
      ((Perm.sign τ:ℤ):ℂ) * correction g s := by
  obtain ⟨g,hg,hu,a,ha,he⟩ := h.read (t+1+s)
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hg
  have hx := Principal.head hm hd ha (by omega) s
  rw [sum_range_succ] at hx
  refine ⟨g,hg,hu,?_⟩
  have hu' : (∑ i ∈ range t, (-1:ℂ)^i * (signal b (t+1+s) i τ x y 1:ℂ)) =
      (twist τ:ℂ) * ∑ i ∈ range t, (prog (t+1+s) i g a:ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [signal_one,he i (by have := mem_range.mp hi; omega)]
    have hc : (-1:ℂ)^i * (-1:ℂ)^i = 1 := by rw [← mul_pow]; simp
    linear_combination (twist τ:ℂ) * (prog (t+1+s) i g a:ℂ) * hc
  rw [probe_eq,crown,signal_one,he t (by omega)]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sum]
  rw [hu',twist,Fintype.card_fin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,pow_succ]
  have hc : (-1:ℂ)^t * (-1:ℂ)^t = 1 := by rw [← mul_pow]; simp
  linear_combination -((Perm.sign τ:ℤ):ℂ) * hx - ((Perm.sign τ:ℤ):ℂ) *
    ((prog (t+1+s) t g a:ℂ) + ∑ i ∈ range t, (prog (t+1+s) i g a:ℂ)) * hc
end Labels
end GammaProg
end
end

/- Constant -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j i : ℕ} [Fact p.Prime] [NeZero b]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GammaProg.Principal (correction)

open GammaProg.Pins GammaProg.Freq

omit [NeZero b] in
lemma split_power (h : Regular b 1 α β) (j : ℕ) [NeZero j] : Regular (b*j) 1 α β := by
  simpa only [one_pow] using h.power j

lemma probe_power (j : ℕ) [NeZero j] :
    probe (b*j) n d (τ^j) x y 1 = probe b n d τ x y j := by
  by_cases he : d = t <;> simp only [probe,he,ite_true,ite_false,crown,signal_power,mul_one]

lemma abs_int {z : ℤ} {c : ℂ} {r : ℕ} (he : (z:ℂ) = c) (hc : ‖c‖ ≤ r) :
    z.natAbs ≤ r := by
  rw [← he,Complex.norm_intCast] at hc
  have hv : |z| ≤ (r:ℤ) := by exact_mod_cast hc
  rw [← Int.natCast_natAbs] at hv
  exact_mod_cast hv

open GammaProg.Principal (Linear)

lemma correction_bound {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}
    (hg : g ∈ mon m) (s : ℕ) : ‖correction g s‖ ≤ Nat.multichoose m s := by
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hg
  obtain ⟨_,_,_,h⟩ := Principal.correction_series hm
  rw [← hd]
  exact h s

lemma probe_distance (h : Regular b τ x y) (s : ℕ) :
    |(signal b (t+1+s) t τ x y 1:ℝ) - (probe b (t+1+s) t τ x y 1:ℝ)| ≤
      ((t+s).choose s:ℝ) := by
  obtain ⟨g,hg,_,he⟩ := single_error h s
  have hu : ‖((Perm.sign τ:ℤ):ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with hs|hs <;> simp [hs]
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_intCast,
    Complex.ofReal_intCast,he,norm_mul,hu,one_mul]
  simpa only [Nat.multichoose_eq,show t+1+s-1 = t+s by omega] using correction_bound hg s

lemma probe_constant (h : Regular b 1 x y) (s : ℕ) :
    ∃ z : ℤ, z.natAbs ≤ (t+s).choose s ∧
      ∀ j, 1 ≤ j →
        signal b (t+1+s) t 1 x y j = probe b (t+1+s) t 1 x y j + z := by
  let f (j : ℕ) := signal b (t+1+s) t 1 x y j - probe b (t+1+s) t 1 x y j
  obtain ⟨g,hg,hu,he⟩ := single_error h s
  have h1 : (f 1:ℂ) = correction g s := by
    simpa only [f,Int.cast_sub,map_one,Units.val_one,Int.cast_one,one_mul] using he
  refine ⟨f 1,abs_int h1 (by
    simpa only [Nat.multichoose_eq,show t+1+s-1 = t+s by omega] using correction_bound hg s),?_⟩
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  obtain ⟨g',_,hu',he'⟩ := single_error (split_power h j) s
  have hs : signal (b*j) (t+1+s) t 1 x y 1 = signal b (t+1+s) t 1 x y j := by
    simpa only [one_pow,mul_one] using
      (signal_power (b:=b) (n:=t+1+s) (d:=t) (j:=j) (π:=1) (α:=x) (β:=y) 1)
  have hp : probe (b*j) (t+1+s) t 1 x y 1 = probe b (t+1+s) t 1 x y j := by
    simpa only [one_pow] using
      (probe_power (b:=b) (n:=t+1+s) (d:=t) (τ:=1) (x:=x) (y:=y) j)
  rw [add_comm _ (f 1),← sub_eq_iff_eq_add]
  apply Int.cast_injective (α:=ℂ)
  rw [h1,← hs,← hp,Int.cast_sub,he',(hu' rfl).correction_eq (hu rfl)]
  simp
end Labels
end GammaProg
end
end

/- Bottom -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j i : ℕ} [Fact p.Prime] [NeZero b]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GammaProg.Principal (correction)

open GammaProg.Pins GammaProg.Freq

variable {k : ℕ}
lemma equal_mob {K : Type} [Field K] [Fintype K] [DecidableEq K] {g g' : K[X]}
    (hg : Principal.Linear g m) (hu : Principal.Linear g' m) (k : ℕ) :
    mob (g:=g) 1 k = mob (g:=g') 1 k := by
  cases k with
  | zero =>
    simpa [correction] using hg.correction_eq hu 0
  | succ k =>
    have h := hg.correction_eq hu (k+1)
    rw [Principal.correction_succ,Principal.correction_succ,hg.correction_eq hu] at h
    exact add_right_cancel h

lemma full_row (ha : Regular b 1 α β) {g : (FExt p b 1)[X]}
    (hg : Principal.Linear g m) (k : ℕ) :
    (measured b (k+m) m 1 α β:ℂ) = mob (g:=g) 1 k := by
  obtain ⟨g',hg',hu,a,hc,he⟩ := ha.read (k+m)
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hg'
  have hx := he m (by omega)
  rw [twist,map_one,Units.val_one,mul_one,Fintype.card_fin,Int.cast_pow,Int.cast_neg,
    Int.cast_one,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul,
    Principal.large_prog hm hc hd.le (by omega),hd,Nat.sub_self,pow_zero,one_mul,
    Nat.add_sub_cancel] at hx
  exact hx.trans (equal_mob (hu rfl) hg k)

def bottomLine (b k : ℕ) [NeZero b] (x y : Fin (t+1) → Bar p) (j : ℕ) :=
  ∑ i ∈ range (k+1), (((p^b:ℕ):ℤ)^i)^j *
    signal b (k-i+t) t 1 (tail x) (advanced x y i) j

theorem bottom_value (h : Regular b 1 x y) (k j : ℕ) [NeZero j] :
    ∃ g : (FExt p (b*j) 1)[X], Principal.Linear g t ∧
      (bottomLine b k x y j:ℂ) = correction g k := by
  obtain ⟨g,_,hg,_⟩ := (split_power (regular_tail h) j).read k
  refine ⟨g,hg rfl,?_⟩
  rw [bottomLine,Int.cast_sum,correction,base_card]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,signal_pos,one_pow,full_row (split_power (advance_regular h i) j) (hg rfl)]
  rw [Int.cast_pow,Int.cast_pow,Int.cast_natCast,Nat.cast_pow,Nat.cast_pow,
    ← pow_mul,← pow_mul,← pow_mul,show b*(i*j)=b*j*i by ring]

theorem bottom_fixed (h : Regular b 1 x y) (k : ℕ) :
    ∃ z : ℤ, z.natAbs ≤ Nat.multichoose t k ∧
      ∀ j, 1 ≤ j → bottomLine b k x y j = z := by
  obtain ⟨g,hg,he⟩ := bottom_value h k 1
  refine ⟨_,abs_int he (correction_bound (mem_mon_iff.mpr ⟨hg.monic,hg.degree⟩) k),?_⟩
  intro j hj
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  obtain ⟨u,hu,he'⟩ := bottom_value h k j
  apply Int.cast_injective (α:=ℂ)
  rw [he,he',hg.correction_eq hu]

omit [NeZero b] in
lemma constant_sheet (p : ℕ) [Fact p.Prime] (R : ℝ) {T : ℕ → ℤ} {m : ℕ}
    (h : ∃ z : ℤ, z.natAbs ≤ m ∧ ∀ j, 1 ≤ j → T j = z) :
    Sheet p R T m := by
  obtain ⟨z,hz,he⟩ := h
  have hd : PowerData T ({1}:Finset ℂ_[p]) (fun _ => z.toNat) (fun _ => (-z).toNat) := by
    refine ⟨by simp,fun _ => by dsimp only;omega,?_⟩
    intro j hj
    rw [he j hj,sums,sums,sum_singleton,sum_singleton,one_pow,mul_one,mul_one]
    have hx : z = ↑z.toNat - ↑(-z).toNat := by omega
    exact_mod_cast hx
  exact hd.sheet R (by rw [sum_singleton]; omega)
end Labels
end GammaProg
end
end

/- TopTier -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

variable {W w : ℕ}

lemma score_credit (t s : ℕ) : score (t+1) t s + (t+s).choose s = row (t+1) t s := by
  rw [score,ite_eq_left rfl,Nat.add_sub_cancel]
  apply Nat.sub_add_cancel
  rw [row,ite_eq_left (by omega : t < t+1),Nat.add_sub_cancel,P]
  refine le_trans ?_ (single_le_sum (f:=fun j => (t-j).choose (t-j) *
    (2*(t+1)-2-j+s).choose s) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self t)))
  rw [Nat.choose_self,one_mul,show 2*(t+1)-2-t=t by omega]

lemma credit (hw : 0 < w) (hw' : w ≤ W) (e s : ℕ) :
    W * e / w + s ≤ W * (e + s) / w := by
  rw [Nat.le_div_iff_mul_le hw,add_mul,mul_add]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (by rw [mul_comm];gcongr)

lemma cover (hw : 0 < w) (hw' : w ≤ W) (h : Regular b 1 x y) (hd : d ≤ t)
    (hc : Sheet p (GpFruit.radius p s ^ b) (probe b (t+1+s) d 1 x y)
      (W * score (t+1) d s / w)) :
    Sheet p (GpFruit.radius p s ^ b) (signal b (t+1+s) d 1 x y)
      (W * row (t+1) d s / w) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    obtain ⟨z,hz,he⟩ := probe_constant h s
    have h1 := constant_sheet p (GpFruit.radius p s ^ b)
      (T:=fun _ => z) ⟨z,hz,fun _ _ => rfl⟩
    rw [← score_credit]
    exact ((hc.add h1).mono (credit hw hw' _ _)).congr fun j hj => (he j hj).symm
  rw [probe_lt hd] at hc
  exact hc.mono (Nat.div_le_div_right (Nat.mul_le_mul_left W (score_le _ _ _)))

theorem extended_tier (hp : 2 ≤ p) (hd : d < t) :
    Tier p b t s d (11*(s+3)) (s+13) := by
  intro e he u hu α β h
  cases t with
  | zero => omega
  | succ t =>
    apply cover (by omega) (by omega) h (by omega)
    by_cases ht : 1 ≤ t
    · obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht (by omega : e ≤ t) u
      exact hr.sheet _ (higher_rank (probe_rank hp h ht (by omega) hr) hu)
    have ht0 : t = 0 := by omega
    have he0 : e = 0 := by omega
    subst t e
    apply ((Sheet.zero p _).mono (Nat.zero_le _)).congr
    intro j _
    simp [probe,crown]

lemma top_count (ht : 1 ≤ t) (s : ℕ) :
    Nat.multichoose t (s+1) + ∑ i ∈ range (s+2), due t s (t-1) (i+1) =
    t.choose t * Small.B t s := by
  have h := packet_count ht (le_refl t) s
  have hz (u) : row t t u = 0 := by simp [row]
  simp only [hz,zero_add,Ranks.bottom] at h
  rw [← h,add_comm (∑ _ ∈ _,_),Nat.multichoose_eq,show t+(s+1)-1=t-1+(s+1) by omega]
  apply congrArg
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  cases t with
  | zero => omega
  | succ t =>
    by_cases he : i = 0
    · subst i
      simp [due,prior]
    rw [show s+2-1-i+1=s+2-i by omega,due,ite_eq_left (by omega)]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    rw [prior,Nat.add_sub_cancel,show s+1-(s+2-(j+1))=j by omega]

lemma Tier.edge_packet (hw : 0 < w) (hw' : w ≤ W)
    (h : Tier p b t s (t-1) W w) (ha : Regular b 1 x y) (ht : 1 ≤ t) :
    Sheet p (GpFruit.radius p s ^ b) (packet b (s+1) t x y)
      (W * (t.choose t * Small.B t s) / w) := by
  let R := GpFruit.radius p s ^ b
  let f (i j : ℕ) := (((p^b:ℕ):ℤ)^(i+1))^j *
      signal b (s+1-i+(t-1)) (t-1) 1 (tail x) (advanced x y (i+1)) j
  have hf (i : ℕ) (hi : i ∈ range (s+2)) : Sheet p R (f i) (W * due t s (t-1) (i+1) / w) := by
    have hil := mem_range.mp hi
    exact h.single (advance_regular ha (i+1)) le_rfl (Nat.le_add_left _ _) (by omega)
  have hc := constant_sheet p R (bottom_fixed ha (s+1))
  apply ((hc.add (Sheet.sum _ hf)).mono ?_).congr
  · intro j _
    simp only [packet,bottomLine,ite_eq_right (by omega : t ≠ 0),sum_add_distrib,f]
  rw [← top_count ht,Nat.le_div_iff_mul_le hw,add_mul,mul_add,sum_mul,mul_sum]
  exact Nat.add_le_add (by rw [mul_comm];gcongr)
    (sum_le_sum (fun i _ => Nat.div_mul_le_self _ _))

lemma Tier.full_packet (hw : 0 < w) (hw' : w ≤ W)
    (h : Tier p b t s (min d (t-1)) W w) (ha : Regular b 1 x y) (ht : 1 ≤ t)
    (hd : d ≤ t) (hk : k+d = t+1+s) :
    Sheet p (GpFruit.radius p s ^ b) (packet b k d x y)
      (W * (t.choose d * Small.B t s) / w) := by
  rcases hd.eq_or_lt with hd|hd
  · subst d
    rw [min_eq_right (by omega)] at h
    rw [show k = s+1 by omega]
    exact h.edge_packet hw hw' ha ht
  rw [min_eq_left (by omega)] at h
  exact h.packet_bound hw ha hd hk
end Labels
end GammaProg
end
end

/- Uniform -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]
variable {D : ℕ} [NeZero D]

variable (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t)) (h : Regular b τ x y)
variable (hD : τ^D = 1)

include hp ht h hD in
theorem negative_probe {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} {N : ℕ}
    (hd : d ≤ t) (hn : t+1 ≤ n) (hd₀ : PowerData (probe b n d τ x y) r a c)
    (hs : Sheet p (GpFruit.radius p (n-(t+1)) ^ (b*D)) (packet (b*D) (n-d) d x y) N)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ N := by
  obtain ⟨hq,h0⟩ := norm_power p (b*D)
  obtain ⟨f,hf,hv⟩ := hs.walk (differ (n:=n) (d:=d) hp ht h hD (by omega)) hq h0
  have he : ‖ι ((p:ℂ_[p])^(b*D))‖ = ((p^b:ℕ):ℝ)^D := by
    rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast,Nat.cast_pow,pow_mul]
  have h1 : 1 ≤ ‖ι ((p:ℂ_[p])^(b*D))‖ := by
    rw [he]
    exact one_le_pow₀ (Nat.one_le_cast.mpr (pow_pos (Fact.out : p.Prime).pos _))
  have hg : Orbit.Growth (Real.sqrt (p^b:ℕ)) (n-(t+1)) (probe b n d τ x y) := by
    simpa only [Nat.add_sub_of_le hn] using growth_probe h (by simpa only [Fintype.card_fin] using ht) hd (n-(t+1))
  refine hf.through hd₀ hg (fun σ => by rw [map_pow,map_natCast]) he h1 h0 ?_ hu hr
  intro w hw v hv' hu'
  exact (hv w hw.ne hw).mono fun k hk =>
    (low_minus_ext hp ht h hD hd hn w hw v hu' hd₀ hv').trans hk

variable {W w : ℕ}

include hp ht h hD in
theorem negative_tier
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd : d ≤ t) (hn : n = t+1+s)
    (hd₀ : PowerData (probe b n d τ x y) r a c)
    (hw : 0 < w) (hw' : w ≤ W) (hrank : Tier p (b*D) t s (min d (t-1)) W w)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ W * (t.choose d * Small.B t s) / w := by
  have ha := h.power D
  rw [hD] at ha
  apply negative_probe hp ht h hD hd (by omega) hd₀ _ ι hu hr
  rw [show n - (t+1) = s by omega]
  exact hrank.full_packet hw hw' ha (by simpa only [Fintype.card_fin] using ht) hd (by omega)

end Labels
end GammaProg
end
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

open GpFruit.Nuclear.Cube GammaProg.Pins
open GammaProg.Ranks
variable {i k u e : ℕ}

theorem negative_general (hp : 2 ≤ p) (h : Regular b τ x y)
    {r u : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (ht : 1 ≤ t) (hd : d ≤ t)
    (hd₀ : PowerData (probe b (t+1+s) d τ x y) r a c)
    (ι : ℂ_[p] ≃+* ℂ) (hu : u ⊆ r) (hr : Thin ι (p^b:ℕ) u) :
    (∑ z ∈ u,c z) ≤ 11*(s+3)*(t.choose d * Small.B t s) / (s+13) := by
  let e := Fintype.equivFin (Positions (t+1+s) d)
  let _ : LinearOrder (Positions (t+1+s) d) := LinearOrder.lift' e e.injective
  let _ : LinearOrder (Option (Fin t)) :=
    LinearOrder.lift' (finSuccEquiv t).symm (finSuccEquiv t).symm.injective
  let _ : NeZero (orderOf τ) := ⟨(orderOf_pos τ).ne'⟩

  exact negative_tier hp (by simpa) h (pow_orderOf_eq_one τ) hd rfl hd₀
    (by omega) (by omega) (extended_tier hp (by omega)) ι hu hr

def adjusted (q : ℝ) (t d s : ℕ) :=
  let first := 11*(s+2)*score (t+1) d s / (s+12)
  let second := 11*(s+3)*(t.choose d * Small.B t s) / (s+13)
  (first:ℝ) * Real.sqrt q^(s+1) + (second:ℝ) * (10/9 * Real.sqrt q^(s+1))

theorem adjusted_bound (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(probe b (t+1+s) d τ x y 1 : ℝ)| ≤ adjusted (p^b:ℕ) t d s := by
  obtain ⟨r,a,c,hr⟩ := finite_probe h hp ht hd s
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hg := growth_probe h ht hd s
  have hs : 0 < Real.sqrt (p^b:ℕ) := Real.sqrt_pos_of_pos (by linarith)
  have hl : (∑ z ∈ r,a z) ≤ 11*(s+2)*score (t+1) d s / (s+12) := by
    rw [Nat.le_div_iff_mul_le (by omega),mul_comm]
    exact probe_rank hp h ht hd hr
  have hc : Band ((p^b:ℕ):ℝ) (fun z => ‖ι z‖) r c
      (11*(s+3)*(t.choose d * Small.B t s) / (s+13)) := by
    intro u hu R hR
    exact negative_general hp h ht hd hr ι hu ⟨R,hR⟩
  have hi (z : ℂ_[p]) (hz : z ∈ r) : 0 < ‖ι z‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hr.1 hz))
  refine (hr.at_one ι).trans (add_le_add ?_ (hc.bound hq hi (pow_pos hs _).le ?_))
  · refine (mass r a _ (pow_pos hs (s+1)).le ?_).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hl) (by positivity))
    exact fun z hz ha => hr.poles ι hs hg hz (.inl ha)
  exact fun z hz ha => hr.poles ι hs hg hz (.inr ha)


lemma general_mass (hp : 2 ≤ p) (h : Regular b τ x y) (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ)
    (hq : 10 ≤ ((p^b:ℕ):ℝ)) :
    |(measured b (t+1+s) d τ x y : ℝ)| ≤ reduced (p^b:ℕ) t d s := by
  have hh := adjusted_bound hp h ht hd s hq
  rw [← signal_one]
  rcases hd.eq_or_lt with hd|hd
  · subst d
    have hx := abs_sub_le (signal b (t+1+s) t τ x y 1:ℝ) (probe b (t+1+s) t τ x y 1:ℝ) 0
    simp only [sub_zero] at hx
    refine hx.trans ?_
    refine le_trans (add_le_add (probe_distance h s) hh) ?_
    have hq₀ : 1 ≤ Real.sqrt (p^b:ℕ) := Real.one_le_sqrt.mpr (by linarith)
    have h1 := credit (W:=11*(s+2)) (w:=s+12) (by omega) (by omega)
      (score (t+1) t s) ((t+s).choose s)
    rw [score_credit] at h1
    unfold adjusted reduced
    dsimp only
    rw [← add_assoc,add_comm (((t+s).choose s):ℝ)]
    apply add_le_add_left
    refine le_trans (add_le_add (le_refl _)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (n:=s+1) hq₀))) ?_
    rw [← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
  rw [probe_lt hd] at hh
  simpa only [adjusted,score,ite_eq_right (by omega : d+1 ≠ t+1),Nat.sub_zero,reduced] using hh

open Polynomial

theorem prog_uniform {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K p]
    {g a : K[X]} (hp : 2 ≤ p) (hq : 10 ≤ Fintype.card K) (ht : 1 ≤ t) (hd : d ≤ t)
    (hsq : Squarefree g) (he : g.natDegree = t+1) (ha : IsCoprime a g) (s : ℕ) :
    |prog (t+1+s) d g a| ≤ reduced (Fintype.card K) t d s := by
  obtain ⟨l,_,hl⟩ := FiniteField.card K p
  let _ : NeZero (l:ℕ) := ⟨l.pos.ne'⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let f := (IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom
  obtain ⟨π,α,β,hi,hu,hv,hn,hw⟩ := actual_words f hl
    (show d ≤ t+1+s by omega) hsq he ha
  rw [hw,hl]
  rw [hl] at hq
  exact general_mass hp ⟨hi,hu,hv,hn⟩ ht hd s (by exact_mod_cast hq)
end Labels
end GammaProg
end
end

end
