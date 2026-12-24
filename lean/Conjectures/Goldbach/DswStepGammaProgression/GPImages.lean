import Conjectures.Goldbach.DswStepGammaProgression.GPChain
import Conjectures.Goldbach.DswStepGammaProgression.GPIntegral
import Conjectures.Goldbach.DswStepGammaProgression.GPCube
import Conjectures.Goldbach.DswStepGammaProgression.GPSlots
-- Adapted from DswStepPerturbedSawinSum/Images by @xiao-qiu-qiu 10423e4295.

/- Project -/
section
open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Digits
open Word.Slots (Rows perm perm_mul char)
open Nuclear.Cube (Data)

variable {p t n m k d : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)} {I : Finset (Option B)}

variable (e : A ≃ Fin d ⊕ Fin k) (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B)

def acting (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) (g : Rows d k) :
    Maps p A B t t := char ℂ_[p] g • permute A p B t (perm e g)

def project (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (t : ℕ) : Maps p A B t t :=
  Nuclear.average (acting e p B t)

lemma acting_apply (g : Rows d k) (x : Sheet p A B t) :
    acting e p B t g x = char ℂ_[p] g • permute A p B t (perm e g) x := rfl

lemma acting_mul (g h : Rows d k) (x : Sheet p A B t) :
    acting e p B t g (acting e p B t h x) = acting e p B t (g*h) x := by
  rw [acting_apply,acting_apply,acting_apply,map_smul,smul_smul,perm_mul,← permute_mul]
  simp only [char,Prod.fst_mul,Perm.sign_mul,Units.val_mul,Int.cast_mul]
  rfl

lemma project_idem (x : Sheet p A B t) :
    project e p B t (project e p B t x) = project e p B t x :=
  Nuclear.average_projector (acting_mul e) x

lemma project_modelDiff (S : Stage p B) (t : ℕ) (i : Option B) (x : Sheet p A B (t+1)) :
    project e p B t (modelDiff A hb S t i x) = modelDiff A hb S t i (project e p B (t+1) x) := by
  simp only [project,Nuclear.average_apply,acting_apply,modelDiff_perm,map_smul,map_sum]

lemma project_diff (S : Stage p B) (t : ℕ) (i : Option B) (x : Sheet p A B (t+1)) :
    project e p B t (diff A hb S t i x) = diff A hb S t i (project e p B (t+1) x) := by
  simp only [project,Nuclear.average_apply,acting_apply,diff_perm,map_smul,map_sum]

theorem project_trace {T : Maps p A B t t} (ht : IsNuclear T) :
    nuclearTrace ((project e p B t).comp T) =
      (Fintype.card (Rows d k) : ℂ_[p])⁻¹ *
        ∑ g : Rows d k, char ℂ_[p] g * nuclearTrace ((permute A p B t (perm e g)).comp T) := by
  rw [project,Nuclear.average_trace _ ht]
  refine congrArg (_ * ·) (sum_congr rfl fun g _ => ?_)
  have he : (acting e p B t g).comp T = char ℂ_[p] g • (permute A p B t (perm e g)).comp T := rfl
  rw [he,nuclearTrace_smul]

variable [LinearOrder (Option B)]

lemma project_transfer [NeZero n] (h : Move S D n π) (hi : I.card = t) (x : Sheet p A B t) :
    project e p B t (transfer A hp hb S D n π t I x) =
      transfer A hp hb S D n π t I (project e p B t x) := by
  simp only [project,Nuclear.average_apply,acting_apply,transfer_perm A hp hb h hi,map_smul,map_sum]

theorem Steps.chain (a : Steps S D n π) : Chain A hp hb S D n π := by
  induction a with
  | unit h => exact tick_chain A hp hb h
  | @join S D H π τ n m f g ih iu =>
    let _ : NeZero n := ⟨f.pos.ne'⟩
    let _ : NeZero m := ⟨g.pos.ne'⟩
    exact Chain.comp f.move g.move ih iu

def cube [NeZero n] (a : Steps S S n π) : Data p (Option B) (Tiles A B) where
  π := π
  D := diff A hb S
  T := transfer A hp hb S S n π
  proj := project e p B
  nuclear _ _ hi := transfer_nuc A hp hb a.move hi
  square := diff_comm A hb S
  chain := a.chain hp hb
  idem _ := project_idem e
  proj_op _ _ hi := project_transfer e hp hb a.move hi
  proj_d := project_diff e hb S

theorem iterate_cube [NeZero n] (a : Steps S S n π) (hi : I.card = t)
    (j : ℕ) (hj : 0 < j) :
    (cube e hp hb a).iterate t I j = transfer A hp hb S S (n*j) (π^j) t I := by
  have he (l : ℕ) : (cube e hp hb a).iterate t I l = traverse A hp hb S n π t I l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [Nuclear.Cube.Data.iterate,ih]
      rfl
  rw [he,transfer_repeat A hp hb a.move hi j hj]

end GpFruit.Stage
end

open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Digits Silent.Tate
open Word.Slots (Rows perm char)
open Nuclear.Cube (Data)

variable {p t n m k d r : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A]
variable {S : Stage p B} {π : Perm (Option B)} {I : Finset (Option B)}
variable (e : A ≃ Fin d ⊕ Fin k) (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B)

def mean (p : ℕ) [Fact p.Prime] : (Perm A → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] where
  toFun F := (∑ g : Rows d k, char ℂ_[p] g * F (perm e g)) / (Fintype.card (Rows d k) : ℂ_[p])
  map_add' F G := by simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' a F := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc,Finset.mul_sum]
    exact congrArg (· / (Fintype.card (Rows d k) : ℂ_[p])) (sum_congr rfl fun g _ => mul_left_comm _ _ _)

theorem branch_equation [NeZero n] (h : Move S S n π) (hi : I.card = t)
    (a : Darts (p^n) I) (σ : Perm A) :
    (permute A p B t σ).comp (branch A hp hb h hi a) =
      (trim p A B t).comp (common σ π (power_contract p n).le (degrees_bound a.val)
        (fun _ => (selected hp hb h (available hi) hi a).base)) := by
  let f := Drift.cartier p π (p^n) (Grid.digits a.val)
  let L := (selected hp hb h (available hi) hi a).base
  have hl : f.affine L := selected_var hp hb h _ hi a
  change (permute A p B t σ).comp ((trim p A B t).comp (f.allRows A L)) = _
  rw [← ContinuousLinearMap.comp_assoc,descend_permute,permute,ContinuousLinearMap.comp_assoc,
    Drift.common_as A σ hl]
  rfl

theorem mean_branch [NeZero n] (h : Move S S n π) (hi : I.card = t)
    (a : Darts (p^n) I) :
    nuclearTrace ((project e p B t).comp (branch A hp hb h hi a)) =
      mean e p (fun σ => nuclearTrace ((trim p A B t).comp
        (common σ π (power_contract p n).le (degrees_bound a.val)
          (fun _ => (selected hp hb h (available hi) hi a).base)))) := by
  rw [project_trace e (branch_nuc A hp hb h hi a)]
  simp only [branch_equation,mean,LinearMap.coe_mk,AddHom.coe_mk,div_eq_mul_inv,mul_comm]

def Restored (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] (e : A ≃ Fin d ⊕ Fin k) : Prop :=
  ∀ (π : Perm (Option B)) (q : ℂ_[p]) (a : Option B → ℂ_[p])
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1) (U : Operator p (Option B) (Option B))
    (V : Operator p Unit (Option B)), Semilinear U π q a → Semilinear V π q a →
    (∀ x, columnBoundary p B (V x) = U (columnBoundary p B x)) →
    mean e p (fun σ => superTrace σ π hq.le ha U ((relation none).pad V)) =
      mean e p (fun σ => nuclearTrace ((Fiber.Shell.P p A none).comp
        (common σ π hq.le ha (fun _ => U))))

lemma trim_comp_succ (L : Maps p A B (t+1) (t+1)) :
    (trim p A B (t+1)).comp L = L := rfl

set_option maxHeartbeats 2000000 in
theorem paired_return [NeZero n] (hr : Restored p B e) (h : Move S S n π)
    (hi : I.card = t) (a : Darts (p^n) I) :
    mean e p (fun σ => paired hp σ S n π t a.val) =
      nuclearTrace ((project e p B t).comp (branch A hp hb h hi a)) := by
  rw [mean_branch]
  cases t with
  | zero =>
    let V := selected hp hb h (available hi) hi a
    have h₀ (σ : Perm A) : paired hp σ S n π 0 a.val =
        superTrace σ π (power_contract p n).le (degrees_bound a.val) V.base ((relation none).pad V.upper) :=
      zero_return hb hp σ h _ V
    simp only [h₀]
    exact hr π _ _ (power_contract p n) (degrees_bound a.val) V.base V.upper
      V.base_var V.upper_var V.chain
  | succ t =>
    apply congrArg (mean e p)
    funext σ
    rw [trim_comp_succ]
    exact positive_return hb hp σ h _ (selected hp hb h _ hi a)

lemma trace_blend {q : ℕ} {J : Type} [Fintype J] [LinearOrder J] (β : J → ℂ_[p])
    (π : Perm J) (I : Finset J) (L : Maps p A B t t)
    (F : Darts q I → Maps p A B t t) (hf : ∀ a, IsNuclear (F a)) :
    nuclearTrace (L.comp (blend β π I F)) =
      blend β π I (fun a => nuclearTrace (L.comp (F a))) := by
  have he : L.comp (blend β π I F) =
      ∑ a : Darts q I, ink β π I (Grid.digits a.val) • L.comp (F a) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [blend,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,map_smul,map_sum]
  rw [he,Nuclear.trace_sum _ _ (fun a => IsNuclear.smul _ ((hf a).comp_left L))]
  simp only [nuclearTrace_smul,blend,smul_eq_mul]

variable [LinearOrder (Option B)]

lemma mean_blend {q : ℕ} {J : Type} [Fintype J] [LinearOrder J] (β : J → ℂ_[p]) (π : Perm J) (I : Finset J)
    (F : Darts q I → Perm A → ℂ_[p]) :
    mean e p (fun σ => blend β π I (fun a => F a σ)) =
      blend β π I (fun a => mean e p (F a)) := by
  let w (a : Darts q I) := ink β π I (Grid.digits a.val)
  have he : (fun σ => blend β π I (fun a => F a σ)) = ∑ a, w a • F a := by
    funext σ
    simp only [blend,Finset.sum_apply,Pi.smul_apply,w]
  rw [he,map_sum]
  exact sum_congr rfl fun a _ => map_smul (mean e p) _ _

theorem mean_return [NeZero n] (hr : Restored p B e) (h : Move S S n π) (hi : I.card = t) :
    mean e p (fun σ => blend S.scalar π I (fun a : Darts (p^n) I => paired hp σ S n π t a.val)) =
      nuclearTrace ((project e p B t).comp (transfer A hp hb S S n π t I)) := by
  rw [transfer_eq A hp hb h hi,trace_blend S.scalar π I _ _ (branch_nuc A hp hb h hi),
    mean_blend e S.scalar π I (fun a : Darts (p^n) I => fun σ => paired hp σ S n π t a.val)]
  exact congrArg (blend S.scalar π I) (funext (paired_return e hp hb hr h hi))

lemma mean_sum {X : Type} (s : Finset X) (f : X → Perm A → ℂ_[p]) :
    mean e p (fun σ => ∑ x ∈ s, f x σ) = ∑ x ∈ s, mean e p (f x) := by
  rw [← map_sum]
  exact congrArg (mean e p) (funext fun σ => (Finset.sum_apply σ s f).symm)

lemma mean_mul (a : ℂ_[p]) (f : Perm A → ℂ_[p]) :
    mean e p (fun σ => a * f σ) = a * mean e p f :=
  map_smul (mean e p) a f

set_option maxHeartbeats 1400000 in
theorem return_powers [Nonempty A] [NeZero n] (hr : Restored p B e)
    (s : Steps S S n π) (j : ℕ) [NeZero j] :
    mean e p (fun σ => Grid.circle σ (π^j) (n*j) (fun _ => S.coeff) S.β) =
      (cube e hp hb s).alternating j := by
  have ht (σ : Perm A) := circle hp σ (s.move.repeat j)
  simp only [ht,Nuclear.Cube.Data.alternating,Nuclear.Cube.Data.term,Finset.mul_sum]
  rw [mean_sum e _ (fun t σ =>
    ∑ I ∈ univ.filter (fun I : Finset (Option B) => I.card=t ∧ send (π^j) I=I),
      (-1:ℂ_[p])^t * blend S.scalar (π^j) I
        (fun a : Darts (p^(n*j)) I => paired hp σ S (n*j) (π^j) t a.val))]
  refine sum_congr rfl fun t _ => ?_
  rw [mean_sum e _ (fun I σ => (-1:ℂ_[p])^t * blend S.scalar (π^j) I
    (fun a : Darts (p^(n*j)) I => paired hp σ S (n*j) (π^j) t a.val))]
  refine sum_congr ?_ fun I hI => ?_
  · ext I
    simp only [mem_filter]
    rfl
  simp only [mem_filter] at hI
  have hi : I.card = t := hI.2.1
  rw [iterate_cube e hp hb s hi j (NeZero.pos j),
    mean_mul e _ (fun σ => blend S.scalar (π^j) I (fun a : Darts (p^(n*j)) I =>
      paired hp σ S (n*j) (π^j) t a.val)),mean_return e hp hb hr (s.move.repeat j) hi]
  rfl

end GpFruit.Stage
end

open Finset Equiv GammaDwork GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Pivot
open Stage
open Word.Slots (Rows perm char)

variable {p a r d n : ℕ} [Fact p.Prime] [NeZero n]
variable {α β : Fin (a+1) → Bar p} {τ : Perm (Fin (a+1))}

abbrev Positions (r d : ℕ) := Fin d ⊕ Fin (r-d)

lemma positions (hd : d ≤ r) : Fintype.card (Positions r d) = r := by
  unfold Positions
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hd]

lemma order_eq (p r d : ℕ) [Fact p.Prime] :
    (Fintype.card (Rows d (r-d)):ℂ_[p]) = (Marked.multiple r d:ℂ_[p]) := by
  unfold Rows
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_fin,Marked.multiple,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]

lemma mean_place (hi : Function.Injective α) (β : Fin (a+1) → Bar p)
    (r d n : ℕ) [NeZero n] (π : Perm (Option (Fin a))) :
    Stage.mean (Equiv.refl (Positions r d)) p
      (fun σ => Grid.circle σ π n (fun _ => (place hi β 0).coeff) (place hi β 0).β) =
        average n r d π α β := by
  rw [place_site,place_values]
  change ((∑ g : Rows d (r-d), char ℂ_[p] g *
    Grid.circle (perm (Equiv.refl _) g) π n (fun _ => site α) (values β)) /
    (Fintype.card (Rows d (r-d)):ℂ_[p])) = _
  rw [order_eq,Fintype.sum_prod_type]
  rfl

set_option maxHeartbeats 1200000 in
theorem projected_cycle [LinearOrder (Positions r d)] [LinearOrder (Option (Fin a))]
    (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card (Fin a)) (hd : d < r)
    (h : Marked.Based τ α β n) (hr : Restored p (Fin a) (Equiv.refl (Positions r d)))
    (j : ℕ) [NeZero j] :
    (cube (Equiv.refl (Positions r d)) hp hb (place_cycle h)).alternating j =
      Marked.projected (n*j) r d (τ^j) α β := by
  let _ : Nonempty (Positions r d) := ⟨Sum.inr ⟨0,by omega⟩⟩
  have he := return_powers (Equiv.refl (Positions r d)) hp hb hr (place_cycle h) j
  refine he.symm.trans (Eq.trans ?_ (average_eq hp r hd h j))
  convert mean_place h.1 β r d (n*j) ((rotate τ)^j) using 1
  apply congrArg (Stage.mean (Equiv.refl (Positions r d)) p)
  funext σ
  congr! 1 <;> exact Subsingleton.elim _ _

end GpFruit.Pivot
end
