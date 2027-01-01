import Conjectures.EdgePublic.FerroTrueOrbitDensity.PulseModel
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Faces

noncomputable section
namespace FTOD.Patch
open Filter Finset Matrix Equiv NormedSpace
open scoped Matrix.Norms.L2Operator Classical

abbrev Bonds (l : ℕ) := X l × Fin 3
abbrev M (l : ℕ) := SpinOp (X l)

variable {l : ℕ} {D E : Finset (X l)} {Y Z : M l}

def trans (x y : X l) := FSM.T (swap x y)
def edge (e : Bonds l) := FSM.T (tau l e)

def Supported (D : Finset (X l)) (Z : M l) : Prop :=
  ∀ B : M l, (∀ x ∈ D, ∀ y ∈ D, Commute B (trans x y)) → Commute B Z

theorem trans_comm {x y a b : X l} (ha : a ≠ x) (hb : a ≠ y) (hc : b ≠ x) (hd : b ≠ y) :
    Commute (trans x y) (trans a b) := by
  change trans x y * trans a b = _
  simp only [trans,FSM.T_mul,mul_swap_eq_swap_mul (swap x y) a b,
    swap_apply_of_ne_of_ne ha hb,swap_apply_of_ne_of_ne hc hd]

theorem trans_norm (x y : X l) : ‖trans x y‖ ≤ 1 := by
  let p : Pulse.Pair l := (fun j => if h : l+j = l then h.symm ▸ x else 0,
    fun j => if h : l+j = l then h.symm ▸ y else 0)
  have hu := Pulse.gen_norm p 0
  simpa [Pulse.sw,p,trans] using hu

theorem trans_mem {x y : X l} (hx : x ∈ D) (hy : y ∈ D) : Supported D (trans x y) :=
  fun _ h => h x hx y hy

theorem edge_mem {e : Bonds l} (hx : e.1 ∈ D) (hy : FSM.tip e ∈ D) :
    Supported D (edge e) := trans_mem hx hy

namespace Supported

theorem mono (h : Supported D Y) (he : D ⊆ E) : Supported E Y :=
  fun B hB => h B fun x hx y hy => hB x (he hx) y (he hy)

theorem commute (h : Supported D Y) (h' : Supported E Z) (hd : Disjoint D E) :
    Commute Y Z := by
  apply h' Y
  intro a ha b hb
  apply Commute.symm
  apply h
  intro x hx y hy
  have ht := Finset.disjoint_left.mp hd
  exact trans_comm (fun e => ht hx (e.symm ▸ ha)) (fun e => ht hx (e.symm ▸ hb))
    (fun e => ht hy (e.symm ▸ ha)) (fun e => ht hy (e.symm ▸ hb))

theorem zero (D : Finset (X l)) : Supported D 0 := fun _ _ => Commute.zero_right _
theorem one (D : Finset (X l)) : Supported D 1 := fun _ _ => Commute.one_right _
theorem scale (h : Supported D Y) (c : ℝ) : Supported D (c • Y) :=
  fun _ hB => (h _ hB).smul_right c

theorem mul (h : Supported D Y) (k : Supported D Z) : Supported D (Y*Z) :=
  fun _ hB => (h _ hB).mul_right (k _ hB)

theorem add (h : Supported D Y) (k : Supported D Z) : Supported D (Y+Z) :=
  fun _ hB => (h _ hB).add_right (k _ hB)

theorem sub (h : Supported D Y) (k : Supported D Z) : Supported D (Y-Z) :=
  fun _ hB => (h _ hB).sub_right (k _ hB)

theorem exp (h : Supported D Y) : Supported D (NormedSpace.exp Y) :=
  fun _ hB => (h _ hB).exp_right

theorem sum {ι : Type} {s : Finset ι} {F : ι → M l} (h : ∀ i ∈ s, Supported D (F i)) :
    Supported D (∑ i ∈ s, F i) :=
  fun B hB => Commute.sum_right _ _ _ fun i hi => h i hi B hB

theorem far (h : Supported D Y) {e : Bonds l} (ha : e.1 ∉ D) (hb : FSM.tip e ∉ D) :
    Commute (edge e) Y := by
  apply h
  intro x hx y hy
  exact trans_comm (fun e => ha (e ▸ hx)) (fun e => hb (e ▸ hx))
    (fun e => ha (e ▸ hy)) (fun e => hb (e ▸ hy))

end Supported

def touch (D : Finset (X l)) : Finset (Bonds l) :=
  (D ×ˢ univ) ∪ (univ.filter (fun e : Bonds l => FSM.tip e ∈ D))

theorem touch_iff (e : Bonds l) : e ∈ touch D ↔ e.1 ∈ D ∨ FSM.tip e ∈ D := by
  simp [touch]

theorem touch_le (D : Finset (X l)) : (touch D).card ≤ 6 * D.card := by
  have h : (univ.filter (fun e : Bonds l => FSM.tip e ∈ D)).card ≤
      (D ×ˢ (univ : Finset (Fin 3))).card := by
    apply card_le_card_of_injOn edgeStep _ (edgeStep_injective l).injOn
    intro e he
    exact mem_product.mpr ⟨(mem_filter.mp he).2, mem_univ _⟩
  apply (card_union_le _ _).trans
  simp only [card_product,card_univ,Fintype.card_fin] at *
  omega

def grow (D : Finset (X l)) : Finset (X l) :=
  D ∪ (touch D).image Prod.fst ∪ (touch D).image FSM.tip

theorem inside_grow (D : Finset (X l)) : D ⊆ grow D :=
  fun _ hx => mem_union_left _ (mem_union_left _ hx)

theorem grow_le (D : Finset (X l)) : (grow D).card ≤ 13 * D.card := by
  apply (card_union_le _ _).trans
  have h := touch_le D
  have h₁ := card_union_le D ((touch D).image Prod.fst)
  have h₂ := card_image_le (s := touch D) (f := Prod.fst)
  have h₃ := card_image_le (s := touch D) (f := FSM.tip)
  omega

def internal (D : Finset (X l)) : Finset (Bonds l) :=
  univ.filter fun e => e.1 ∈ D ∧ FSM.tip e ∈ D

theorem internal_iff (e : Bonds l) : e ∈ internal D ↔ e.1 ∈ D ∧ FSM.tip e ∈ D := by
  simp [internal]

theorem touch_sub (D : Finset (X l)) : touch D ⊆ internal (grow D) := by
  intro e he
  exact (internal_iff _).mpr ⟨mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he)),
    mem_union_right _ (mem_image_of_mem _ he)⟩

def ham (g : ℝ) (U : Finset (Bonds l)) : M l := g • ∑ e ∈ U, edge e

theorem ham_mem (g : ℝ) (D : Finset (X l)) : Supported D (ham g (internal D)) :=
  (Supported.sum fun e he => edge_mem ((internal_iff e).mp he).1
    ((internal_iff e).mp he).2).scale g

def ad (g : ℝ) (U : Finset (Bonds l)) := Pulse.both (ham g U) (-ham g U)

def hit (Y : M l) (e : Bonds l) := edge e * Y - Y * edge e

theorem ad_eq (g : ℝ) (U : Finset (Bonds l)) (Y : M l) :
    ad g U Y = g • ∑ e ∈ U, hit Y e := by
  change ham g U * Y + Y * -ham g U = _
  rw [mul_neg,← sub_eq_add_neg,ham,smul_mul_assoc,mul_smul_comm,← smul_sub,sum_mul,mul_sum,
    ← sum_sub_distrib]
  rfl

theorem ad_cut (h : Supported D Y) (g : ℝ) (U : Finset (Bonds l)) :
    ad g U Y = g • ∑ e ∈ U ∩ touch D, hit Y e := by
  rw [ad_eq]
  congr 1
  symm
  refine sum_subset inter_subset_left fun e he hd => ?_
  rw [mem_inter,touch_iff] at hd
  simp only [he,true_and,not_or] at hd
  exact sub_eq_zero.mpr (h.far hd.1 hd.2).eq


theorem hit_bound (e : Bonds l) (Y : M l) : ‖hit Y e‖ ≤ 2 * ‖Y‖ := by
  have h : ‖edge e‖ ≤ 1 := trans_norm _ _
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h))).trans_eq
      (two_mul _).symm

theorem hit_mem (h : Supported D Y) {e : Bonds l} (he : e.1 ∈ E)
    (hf : FSM.tip e ∈ E) (hd : D ⊆ E) : Supported E (hit Y e) := by
  have h₁ := edge_mem he hf
  exact (h₁.mul (h.mono hd)).sub ((h.mono hd).mul h₁)

theorem ad_mem (h : Supported D Y) (g : ℝ) (U : Finset (Bonds l)) :
    Supported (grow D) (ad g U Y) := by
  rw [ad_cut h]
  apply Supported.scale
  apply Supported.sum
  intro e he
  obtain ⟨h₁,h₂⟩ := (internal_iff _).mp (touch_sub D (mem_inter.mp he).2)
  exact hit_mem h h₁ h₂ (inside_grow D)

theorem ad_coincide (h : Supported D Y) (g : ℝ) (he : grow D ⊆ E) :
    ad g (internal E) Y = ad g univ Y := by
  have ht : touch D ⊆ internal E := by
    intro e h'
    obtain ⟨h₁,h₂⟩ := (internal_iff _).mp (touch_sub D h')
    exact (internal_iff _).mpr ⟨he h₁,he h₂⟩
  rw [ad_cut h,ad_cut h,show internal E ∩ touch D = touch D from inter_eq_right.mpr ht,univ_inter]

def halo (D : Finset (X l)) (n : ℕ) := grow^[n] D

theorem halo_succ (D : Finset (X l)) (n : ℕ) : halo D (n+1) = grow (halo D n) :=
  Function.iterate_succ_apply' _ _ _

theorem halo_mono (D : Finset (X l)) : Monotone (halo D) :=
  monotone_nat_of_le_succ fun n => by rw [halo_succ];exact inside_grow _

theorem halo_le (D : Finset (X l)) (n : ℕ) : (halo D n).card ≤ 13^n * D.card := by
  induction n with
  | zero => rw [pow_zero,one_mul];exact le_rfl
  | succ n ih =>
    rw [halo_succ,pow_succ',mul_assoc]
    exact (grow_le _).trans (Nat.mul_le_mul_left _ ih)

theorem ad_iter_mem (h : Supported D Y) (g : ℝ) (U : Finset (Bonds l)) (j : ℕ) :
    Supported (halo D j) (((ad g U)^j) Y) := by
  induction j with
  | zero => rw [pow_zero]; exact h
  | succ j ih =>
    rw [halo_succ,pow_succ',mul_apply_eq_comp]
    exact ad_mem ih _ _

theorem ad_iter_coincide (h : Supported D Y) (g : ℝ) (j : ℕ) (he : halo D j ⊆ E) :
    ((ad g (internal E))^j) Y = ((ad g univ)^j) Y := by
  induction j with
  | zero => rw [pow_zero,pow_zero]
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,
      ih ((halo_mono _ (Nat.le_succ _)).trans he)]
    exact ad_coincide (ad_iter_mem h _ _ j) g (by rwa [← halo_succ])

end FTOD.Patch
