import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.MatrixTools
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.QuantumEntropy
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.SpinOps

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section TwistVar

def IsMat2Unitary (u : Mat2) : Prop :=
  mat2Mul (mat2Dag u) u = mat2One

lemma isMat2Unitary_one : IsMat2Unitary mat2One := by
  unfold IsMat2Unitary
  have hd : mat2Dag mat2One = mat2One := by
    funext b1 b2; cases b1 <;> cases b2 <;> simp [mat2Dag, mat2One]
  rw [hd, mat2Mul_one_left]

lemma isMat2Unitary_dag {u : Mat2} (hu : IsMat2Unitary u)
    (huR : mat2Mul u (mat2Dag u) = mat2One) : IsMat2Unitary (mat2Dag u) := by
  unfold IsMat2Unitary; rw [mat2Dag_dag]; exact huR

lemma isMat2Unitary_mul {u v : Mat2} (hu : IsMat2Unitary u) (hv : IsMat2Unitary v) :
    IsMat2Unitary (mat2Mul u v) := by
  unfold IsMat2Unitary at hu hv ⊢
  rw [mat2Dag_mul, mat2Mul_assoc, ← mat2Mul_assoc (mat2Dag u) u v, hu, mat2Mul_one_left, hv]

lemma isMat2Unitary_rot2 (v : Fin 3 → ℝ) : IsMat2Unitary (rot2 v) :=
  rot2_unitary v

lemma mat2Unitary_entry_norm_le {u : Mat2} (hu : IsMat2Unitary u) (b : Bool) :
    ‖u b b‖ ≤ 1 := by
  have h := congr_fun (congr_fun hu b) b
  simp only [mat2Mul, mat2Dag, mat2One, ↓reduceIte] at h
  have hre := congr_arg Complex.re h
  have hconj : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.add_re, hconj, hconj, Complex.one_re] at hre
  cases b
  · nlinarith [sq_nonneg ‖u true false‖, norm_nonneg (u false false)]
  · nlinarith [sq_nonneg ‖u false true‖, norm_nonneg (u true true)]

lemma mat2Unitary_trace_norm_le {u : Mat2} (hu : IsMat2Unitary u) :
    ‖mat2Trace u‖ ≤ 2 := by
  unfold mat2Trace
  have h1 := mat2Unitary_entry_norm_le hu true
  have h2 := mat2Unitary_entry_norm_le hu false
  calc ‖u true true + u false false‖
      ≤ ‖u true true‖ + ‖u false false‖ := norm_add_le _ _
    _ ≤ 2 := by linarith

def mat2ProdList : List Mat2 → Mat2
  | [] => mat2One
  | u :: us => mat2Mul u (mat2ProdList us)

lemma isMat2Unitary_prodList (L : List Mat2) (hL : ∀ u ∈ L, IsMat2Unitary u) :
    IsMat2Unitary (mat2ProdList L) := by
  induction L with
  | nil => exact isMat2Unitary_one
  | cons u us ih =>
    exact isMat2Unitary_mul (hL u (List.mem_cons_self ..))
      (ih fun v hv => hL v (List.mem_cons_of_mem u hv))

lemma mat2ProdList_chain_sum : ∀ (k : ℕ) (f : ℕ → Mat2) (b0 b1 : Bool) (hk : k ≥ 1),
    (∑ g : Fin k → Bool, if g ⟨0, by omega⟩ = b0 then
        (∏ j : Fin (k - 1), f j.val (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩)) *
          f (k - 1) (g ⟨k - 1, by omega⟩) b1
      else 0) =
    mat2ProdList ((List.range k).map f) b0 b1 := by
  intro k
  induction k with
  | zero => intro _ _ _ hk; omega
  | succ k ih =>
    intro f b0 b1 _
    cases k with
    | zero =>
      change (∑ g : Fin 1 → Bool, if g 0 = b0 then
          (∏ j : Fin 0, f j.val (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩)) *
            f 0 (g 0) b1 else 0) = mat2Mul (f 0) mat2One b0 b1
      rw [mat2Mul_one_right]
      let g0 : Fin 1 → Bool := fun _ => b0
      rw [Finset.sum_eq_single g0]
      · simp [g0]
      · intro g _ hne
        have h0 : g 0 ≠ b0 := fun h => hne (funext fun i => by
          have hi : i = 0 := Fin.ext (by omega)
          rw [hi, h])
        rw [if_neg h0]
      · intro h; exact absurd (Finset.mem_univ g0) h
    | succ m =>
      have hk1 : m + 1 ≥ 1 := by omega
      have hlist : (List.range (m + 2)).map f = f 0 :: (List.range (m + 1)).map (fun j => f (j + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      rw [hlist, mat2ProdList]
      let eSplit : (Fin (m + 2) → Bool) ≃ Bool × (Fin (m + 1) → Bool) :=
        { toFun := fun g => (g 0, fun j => g j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun g => by
            funext i
            refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, g⟩ => by ext <;> simp }
      rw [Fintype.sum_equiv eSplit _ (fun p =>
        if p.1 = b0 then
          (f 0 p.1 (p.2 ⟨0, by omega⟩) *
            ∏ j : Fin m, f (j.val + 1) (p.2 ⟨j.val, by omega⟩) (p.2 ⟨j.val + 1, by omega⟩)) *
          f (m + 1) (p.2 ⟨m, by omega⟩) b1
        else 0) (fun g => by
          simp only [eSplit, Equiv.coe_fn_mk]
          change (if g 0 = b0 then
            (∏ j : Fin (m + 1), f j.val (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩)) *
              f (m + 1) (g ⟨m + 1, by omega⟩) b1 else 0) = _
          by_cases h0 : g 0 = b0
          · rw [if_pos h0, if_pos h0]
            congr 1
            rw [Fin.prod_univ_succ]
            rfl
          · rw [if_neg h0, if_neg h0])]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single b0]
      · simp only [↓reduceIte]
        have hsum_split : ∑ g : Fin (m + 1) → Bool,
            (f 0 b0 (g ⟨0, by omega⟩) *
              ∏ j : Fin m, f (j.val + 1) (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩)) *
              f (m + 1) (g ⟨m, by omega⟩) b1 =
            ∑ c : Bool, f 0 b0 c *
              ∑ g : Fin (m + 1) → Bool, if g ⟨0, by omega⟩ = c then
                (∏ j : Fin m, f (j.val + 1) (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩)) *
                  f (m + 1) (g ⟨m, by omega⟩) b1
              else 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_eq_single (g ⟨0, by omega⟩)]
          · rw [if_pos rfl]; ring
          · intro c _ hne
            have hne' : g ⟨0, by omega⟩ ≠ c := hne.symm
            rw [if_neg hne', mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_split]
        have hih : ∀ c : Bool, (∑ g : Fin (m + 1) → Bool, if g ⟨0, by omega⟩ = c then
            (∏ j : Fin m, f (j.val + 1) (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩)) *
              f (m + 1) (g ⟨m, by omega⟩) b1
            else 0) = mat2ProdList ((List.range (m + 1)).map (fun j => f (j + 1))) c b1 :=
          fun c => ih (fun j => f (j + 1)) c b1 hk1
        simp_rw [hih]
        rw [Fintype.sum_bool]
        unfold mat2Mul
        ring
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ b0) h

def permCycleSum {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (σ : Equiv.Perm α)
    (hS : ∀ x ∈ S, σ x ∈ S) (u : α → Mat2) : ℂ :=
  ∑ η : {x // x ∈ S} → Bool,
    ∏ x : {x // x ∈ S}, u x.1 (η x) (η ⟨σ x.1, hS x.1 x.2⟩)

lemma permCycleSum_orbit_bound {l : ℕ} (σ : Equiv.Perm (X l)) (x0 : X l) (k : ℕ)
    (hk : 0 < k) (hfix : (σ ^ k) x0 = x0)
    (hmin : ∀ j, 0 < j → j < k → (σ ^ j) x0 ≠ x0)
    (u : X l → Mat2) (hu : ∀ x, IsMat2Unitary (u x)) :
    let C : Finset (X l) := (Finset.range k).image fun j => (σ ^ j) x0
    ∀ (hC : ∀ x ∈ C, σ x ∈ C),
      ‖permCycleSum C σ hC u‖ ≤ 2 ∧
      permCycleSum C σ hC (fun _ => mat2One) = 2 := by
  intro C hC
  have hinj : ∀ i j : Fin k, (σ ^ i.val) x0 = (σ ^ j.val) x0 → i = j := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have h1 : (σ ^ i.val) ((σ ^ (j.val - i.val)) x0) = (σ ^ i.val) x0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt.le, heq.symm]
      exact hmin (j.val - i.val) (by omega) (by omega) ((σ ^ i.val).injective h1)
    · have h1 : (σ ^ j.val) ((σ ^ (i.val - j.val)) x0) = (σ ^ j.val) x0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hgt.le, heq]
      exact hmin (i.val - j.val) (by omega) (by omega) ((σ ^ j.val).injective h1)
  let eC : Fin k ≃ {x // x ∈ C} :=
    Equiv.ofBijective
      (fun j => ⟨(σ ^ j.val) x0, Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩⟩)
      ⟨fun i j h => hinj i j (congr_arg Subtype.val h),
       fun ⟨y, hy⟩ => by
         rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
         exact ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩⟩
  have heC_succ : ∀ j : Fin k,
      ⟨σ (eC j).1, hC (eC j).1 (eC j).2⟩ =
        eC ⟨if j.val + 1 < k then j.val + 1 else 0, by split_ifs <;> omega⟩ := by
    intro j
    apply Subtype.ext
    change σ ((σ ^ j.val) x0) = (σ ^ (if j.val + 1 < k then j.val + 1 else 0)) x0
    have hstep : σ ((σ ^ j.val) x0) = (σ ^ (j.val + 1)) x0 := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep]
    by_cases hlt : j.val + 1 < k
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hEq : j.val + 1 = k := by omega
      rw [hEq, hfix]; rfl
  have htrace_eq : ∀ w : X l → Mat2,
      permCycleSum C σ hC w = mat2Trace (mat2ProdList ((List.range k).map (fun j => w ((σ ^ j) x0)))) := by
    intro w
    let eFun : ({x // x ∈ C} → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun η j => η (eC j)
        invFun := fun g x => g (eC.symm x)
        left_inv := fun η => funext fun x => by simp
        right_inv := fun g => funext fun j => by simp }
    unfold permCycleSum
    rw [Fintype.sum_equiv eFun _ (fun g =>
        (∏ j : Fin (k - 1), w ((σ ^ j.val) x0) (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩)) *
          w ((σ ^ (k - 1)) x0) (g ⟨k - 1, by omega⟩) (g ⟨0, hk⟩)) (fun η => by
      have hprod_eq : (∏ x : {x // x ∈ C}, w x.1 (η x) (η ⟨σ x.1, hC x.1 x.2⟩)) =
          ∏ j : Fin k, w ((σ ^ j.val) x0) (η (eC j))
            (η (eC ⟨if j.val + 1 < k then j.val + 1 else 0, by split_ifs <;> omega⟩)) :=
        (Fintype.prod_equiv eC
          (fun j : Fin k => w ((σ ^ j.val) x0) (η (eC j))
            (η (eC ⟨if j.val + 1 < k then j.val + 1 else 0, by split_ifs <;> omega⟩)))
          (fun x : {x // x ∈ C} => w x.1 (η x) (η ⟨σ x.1, hC x.1 x.2⟩))
          (fun j => by rw [heC_succ j]; rfl)).symm
      rw [hprod_eq]
      have hsplit : ∀ (m : ℕ) (hm : m + 1 = k) (F : Fin k → ℂ),
          ∏ j : Fin k, F j = (∏ j : Fin m, F ⟨j.val, by omega⟩) * F ⟨m, by omega⟩ := by
        intro m hm F
        subst hm
        rw [Fin.prod_univ_castSucc]
        rfl
      have hkm : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      rw [hsplit (k - 1) hkm]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hlt : j.val + 1 < k := by omega
        simp only [eFun, Equiv.coe_fn_mk, if_pos hlt]
      · have hnot : ¬ (k - 1 + 1 < k) := by omega
        simp only [eFun, Equiv.coe_fn_mk, if_neg hnot])]
    have hsum_b : ∀ F : (Fin k → Bool) → ℂ,
        ∑ g : Fin k → Bool, F g =
        (∑ g : Fin k → Bool, if g ⟨0, hk⟩ = true then F g else 0) +
        (∑ g : Fin k → Bool, if g ⟨0, hk⟩ = false then F g else 0) := fun F => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      cases g ⟨0, hk⟩ <;> simp
    rw [hsum_b]
    unfold mat2Trace
    have hbt := mat2ProdList_chain_sum k (fun j => w ((σ ^ j) x0)) true true hk
    have hbf := mat2ProdList_chain_sum k (fun j => w ((σ ^ j) x0)) false false hk
    rw [← hbt, ← hbf]
    congr 1
    · refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs with h0
      · rw [h0]
      · rfl
    · refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs with h0
      · rw [h0]
      · rfl
  constructor
  · rw [htrace_eq u]
    refine mat2Unitary_trace_norm_le (isMat2Unitary_prodList _ fun M hM => ?_)
    rcases List.mem_map.mp hM with ⟨j, _, rfl⟩
    exact hu _
  · rw [htrace_eq (fun _ => mat2One)]
    have hone : ∀ L : List Mat2, (∀ M ∈ L, M = mat2One) → mat2ProdList L = mat2One := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons M Ms ih =>
        intro h
        rw [mat2ProdList, h M (List.mem_cons_self ..), mat2Mul_one_left,
          ih fun N hN => h N (List.mem_cons_of_mem M hN)]
    rw [hone _ (fun M hM => by rcases List.mem_map.mp hM with ⟨j, _, rfl⟩; rfl)]
    unfold mat2Trace mat2One; norm_num

lemma permCycleSum_union_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (S C R : Finset α) (hdisj : Disjoint C R) (hCS : C ⊆ S) (hRS : R ⊆ S)
    (hcov : ∀ x ∈ S, x ∈ C ∨ x ∈ R)
    (σ : Equiv.Perm α) (hS : ∀ x ∈ S, σ x ∈ S) (hC : ∀ x ∈ C, σ x ∈ C) (hR : ∀ x ∈ R, σ x ∈ R)
    (w : α → Mat2) :
    permCycleSum S σ hS w = permCycleSum C σ hC w * permCycleSum R σ hR w := by
  let eSplit : ({x // x ∈ S} → Bool) ≃ (({x // x ∈ C} → Bool) × ({x // x ∈ R} → Bool)) :=
    { toFun := fun η => (fun x => η ⟨x.1, hCS x.2⟩, fun x => η ⟨x.1, hRS x.2⟩)
      invFun := fun p x => if hx : x.1 ∈ C then p.1 ⟨x.1, hx⟩
        else p.2 ⟨x.1, (hcov x.1 x.2).resolve_left hx⟩
      left_inv := fun η => funext fun x => by by_cases hx : x.1 ∈ C <;> simp [hx]
      right_inv := fun ⟨p1, p2⟩ => by
        ext ⟨x, hx⟩
        · simp [hx]
        · have hnc : x ∉ C := Finset.disjoint_right.mp hdisj hx
          simp [hnc] }
  let eMem : {x // x ∈ S} ≃ {x // x ∈ C} ⊕ {x // x ∈ R} :=
    { toFun := fun x => if hx : x.1 ∈ C then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨x.1, (hcov x.1 x.2).resolve_left hx⟩
      invFun := fun s => match s with
        | Sum.inl x => ⟨x.1, hCS x.2⟩
        | Sum.inr x => ⟨x.1, hRS x.2⟩
      left_inv := fun x => by by_cases hx : x.1 ∈ C <;> simp [hx]
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr x =>
          have hnc : x.1 ∉ C := Finset.disjoint_right.mp hdisj x.2
          simp [hnc] }
  have hprod_split : ∀ η : {x // x ∈ S} → Bool,
      (∏ x : {x // x ∈ S}, w x.1 (η x) (η ⟨σ x.1, hS x.1 x.2⟩)) =
      (∏ x : {x // x ∈ C}, w x.1 ((eSplit η).1 x) ((eSplit η).1 ⟨σ x.1, hC x.1 x.2⟩)) *
      (∏ x : {x // x ∈ R}, w x.1 ((eSplit η).2 x) ((eSplit η).2 ⟨σ x.1, hR x.1 x.2⟩)) := fun η => by
    rw [Fintype.prod_equiv eMem
      (fun x : {x // x ∈ S} => w x.1 (η x) (η ⟨σ x.1, hS x.1 x.2⟩))
      (fun s => match s with
        | Sum.inl x => w x.1 ((eSplit η).1 x) ((eSplit η).1 ⟨σ x.1, hC x.1 x.2⟩)
        | Sum.inr x => w x.1 ((eSplit η).2 x) ((eSplit η).2 ⟨σ x.1, hR x.1 x.2⟩))
      (fun x => by
        dsimp only [eMem, eSplit, Equiv.coe_fn_mk]
        by_cases hx : x.1 ∈ C
        · simp only [dif_pos hx]
        · simp only [dif_neg hx])]
    exact Fintype.prod_sum_type _
  unfold permCycleSum
  rw [Fintype.sum_equiv eSplit
    (fun η : {x // x ∈ S} → Bool => ∏ x : {x // x ∈ S}, w x.1 (η x) (η ⟨σ x.1, hS x.1 x.2⟩))
    (fun p =>
      (∏ x : {x // x ∈ C}, w x.1 (p.1 x) (p.1 ⟨σ x.1, hC x.1 x.2⟩)) *
      (∏ x : {x // x ∈ R}, w x.1 (p.2 x) (p.2 ⟨σ x.1, hR x.1 x.2⟩)))
    hprod_split]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

lemma permCycleSum_bound_aux {l : ℕ} (σ : Equiv.Perm (X l)) (u : X l → Mat2)
    (hu : ∀ x, IsMat2Unitary (u x)) :
    ∀ (n : ℕ) (S : Finset (X l)), S.card = n →
      ∀ (hS : ∀ x ∈ S, σ x ∈ S),
        ‖permCycleSum S σ hS u‖ ≤ (permCycleSum S σ hS (fun _ => mat2One)).re ∧
        0 ≤ (permCycleSum S σ hS (fun _ => mat2One)).re ∧
        (permCycleSum S σ hS (fun _ => mat2One)).im = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x0, hx0⟩
      have hex : ∃ j : ℕ, 0 < j ∧ (σ ^ j) x0 = x0 := by
        have hlt : Fintype.card (X l) < Fintype.card (Fin (Fintype.card (X l) + 1)) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun m : Fin (Fintype.card (X l) + 1) => (σ ^ m.val) x0) hlt
        wlog hlt_ij : i.val < j.val generalizing i j
        · exact this j i hij.symm heq.symm (by omega)
        refine ⟨j.val - i.val, by omega, ?_⟩
        have h1 : (σ ^ i.val) ((σ ^ (j.val - i.val)) x0) = (σ ^ i.val) x0 := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hlt_ij.le, heq.symm]
        exact (σ ^ i.val).injective h1
      set k := Nat.find hex
      have hk_spec := Nat.find_spec hex
      have hk_pos : 0 < k := hk_spec.1
      have hk_fix : (σ ^ k) x0 = x0 := hk_spec.2
      have hk_min : ∀ j, 0 < j → j < k → (σ ^ j) x0 ≠ x0 := fun j hj hjk hfx =>
        Nat.find_min hex hjk ⟨hj, hfx⟩
      set C : Finset (X l) := (Finset.range k).image fun j => (σ ^ j) x0
      have hpow_mem : ∀ j : ℕ, (σ ^ j) x0 ∈ S := by
        intro j
        induction j with
        | zero => simpa using hx0
        | succ j ihj => rw [pow_succ', Equiv.Perm.mul_apply]; exact hS _ ihj
      have hC_sub : C ⊆ S := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact hpow_mem j
      have hC_inv : ∀ x ∈ C, σ x ∈ C := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hjlt : j < k := Finset.mem_range.mp hj
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        by_cases hlast : j + 1 = k
        · rw [hlast, hk_fix]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, by simp⟩
        · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hC_symm : ∀ x ∈ C, σ.symm x ∈ C := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        have hjlt : j < k := Finset.mem_range.mp hj
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : σ.symm ((σ ^ 0) x0) = (σ ^ (k - 1)) x0 := by
            apply σ.injective
            rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
              Nat.sub_add_cancel hk_pos, hk_fix]; simp
          rw [h1]
          exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
        · have h1 : σ.symm ((σ ^ j) x0) = (σ ^ (j - 1)) x0 := by
            apply σ.injective
            rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
              Nat.sub_add_cancel (by omega)]
          rw [h1]
          exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩
      set R := S \ C
      have hR_inv : ∀ x ∈ R, σ x ∈ R := by
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hS x hx.1, fun hσC => hx.2 ?_⟩
        simpa using hC_symm (σ x) hσC
      have hx0_C : x0 ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, by simp⟩
      have hR_lt : R.card < n := by
        rw [← hcard]
        have hsub : R ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have : x0 ∈ R := heq.symm ▸ hx0
          exact (Finset.mem_sdiff.mp this).2 hx0_C
        exact Finset.card_lt_card hsub
      have hfactor : ∀ w : X l → Mat2,
          permCycleSum S σ hS w = permCycleSum C σ hC_inv w * permCycleSum R σ hR_inv w := fun w =>
        permCycleSum_union_disjoint S C R Finset.disjoint_sdiff hC_sub Finset.sdiff_subset
          (fun x hx => by by_cases hc : x ∈ C; exact Or.inl hc; exact Or.inr (Finset.mem_sdiff.mpr ⟨hx, hc⟩))
          σ hS hC_inv hR_inv w
      have hC_bd := permCycleSum_orbit_bound σ x0 k hk_pos hk_fix hk_min u hu hC_inv
      have hR_bd := ih R.card hR_lt R rfl hR_inv
      rw [hfactor u, hfactor (fun _ => mat2One), hC_bd.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [norm_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        exact mul_le_mul hC_bd.1 hR_bd.1 (norm_nonneg _) (by norm_num)
      · rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
        exact mul_nonneg (by norm_num) hR_bd.2.1
      · rw [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, hR_bd.2.2, mul_zero]
    · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      have h1 : ∀ w : X l → Mat2, permCycleSum ∅ σ hS w = 1 := fun w => by
        unfold permCycleSum
        have huniq : Unique ({x : X l // x ∈ (∅ : Finset (X l))} → Bool) :=
          { default := fun x => (Finset.notMem_empty x.1 x.2).elim
            uniq := fun f => funext fun x => (Finset.notMem_empty x.1 x.2).elim }
        rw [Fintype.sum_unique]
        simp
      rw [h1 u, h1 (fun _ => mat2One)]
      simp

lemma siteProd_perm_trace_norm_le {l : ℕ} (σ : Equiv.Perm (X l)) (u : X l → Mat2)
    (hu : ∀ x, IsMat2Unitary (u x)) :
    ‖(siteProd l u * P_perm σ).trace‖ ≤ (P_perm σ).trace.re ∧
    0 ≤ (P_perm σ).trace.re := by
  have htr : ∀ w : X l → Mat2,
      (siteProd l w * P_perm σ).trace =
        permCycleSum Finset.univ σ (fun _ _ => Finset.mem_univ _) w := fun w => by
    unfold Matrix.trace Matrix.diag permCycleSum
    let eU : Cfg l ≃ ({x : X l // x ∈ (Finset.univ : Finset (X l))} → Bool) :=
      { toFun := fun η x => η x.1
        invFun := fun η x => η ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv eU _ _ fun η => ?_
    simp only [Matrix.mul_apply, siteProd, P_perm]
    rw [Finset.sum_eq_single (η ∘ σ)]
    · rw [if_pos rfl, mul_one]
      let eX : X l ≃ {x : X l // x ∈ (Finset.univ : Finset (X l))} :=
        { toFun := fun x => ⟨x, Finset.mem_univ x⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.prod_equiv eX _ _ fun x => rfl
    · intro θ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 := permCycleSum_bound_aux σ u hu (Finset.univ : Finset (X l)).card Finset.univ rfl
    (fun _ _ => Finset.mem_univ _)
  have hP1 : siteProd l (fun _ => mat2One) * P_perm σ = P_perm σ := by
    rw [siteProd_one, Matrix.one_mul]
  rw [← htr u, ← htr (fun _ => mat2One), hP1] at h1
  exact ⟨h1.1, h1.2.1⟩

noncomputable def twistedBond (l : ℕ) (e : E l) (v : Fin 3 → ℝ) : Mat l :=
  ((1 / 2 : ℝ) : ℂ) • (1 - rotU l e.1 v * P_swap l e.1 (tip e) * (rotU l e.1 v)ᴴ)

noncomputable def H_twist (l : ℕ) (A : E l → (Fin 3 → ℝ)) : Mat l :=
  ∑ e : E l, twistedBond l e (A e)

lemma twistedBond_herm (l : ℕ) (e : E l) (v : Fin 3 → ℝ) :
    (twistedBond l e v).IsHermitian := by
  unfold Matrix.IsHermitian twistedBond
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (P_swap_herm l e.1 (tip e)).eq, Matrix.mul_assoc]
  simp

lemma H_twist_herm (l : ℕ) (A : E l → (Fin 3 → ℝ)) : (H_twist l A).IsHermitian := by
  unfold Matrix.IsHermitian H_twist
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ => (twistedBond_herm l e (A e)).eq

lemma twisted_swap_as_siteProd (l : ℕ) (e : E l) (v : Fin 3 → ℝ) :
    ∃ u : X l → Mat2, (∀ x, IsMat2Unitary (u x)) ∧
      rotU l e.1 v * P_swap l e.1 (tip e) * (rotU l e.1 v)ᴴ =
        siteProd l u * P_swap l e.1 (tip e) := by
  have h1 : rotU l e.1 v * P_swap l e.1 (tip e) * (rotU l e.1 v)ᴴ =
      (siteOp l e.1 (rot2 v) * siteOp l (tip e) (mat2Dag (rot2 v))) * P_swap l e.1 (tip e) := by
    rw [Matrix.mul_assoc]
    change siteOp l e.1 (rot2 v) * (P_swap l e.1 (tip e) * (siteOp l e.1 (rot2 v))ᴴ) =
      (siteOp l e.1 (rot2 v) * siteOp l (tip e) (mat2Dag (rot2 v))) * P_swap l e.1 (tip e)
    rw [siteOp_conjTranspose, P_swap, P_perm_mul_siteOp, Equiv.symm_swap, Equiv.swap_apply_left,
      Matrix.mul_assoc]
  have hprod : siteOp l e.1 (rot2 v) * siteOp l (tip e) (mat2Dag (rot2 v)) =
      siteProd l (fun y => mat2Mul (if y = e.1 then rot2 v else mat2One)
        (if y = tip e then mat2Dag (rot2 v) else mat2One)) := by
    rw [siteOp_eq_siteProd, siteOp_eq_siteProd, siteProd_mul]
  refine ⟨fun y => mat2Mul (if y = e.1 then rot2 v else mat2One)
      (if y = tip e then mat2Dag (rot2 v) else mat2One), fun y => ?_, ?_⟩
  · refine isMat2Unitary_mul ?_ ?_
    · split_ifs
      · exact isMat2Unitary_rot2 v
      · exact isMat2Unitary_one
    · split_ifs
      · exact isMat2Unitary_dag (isMat2Unitary_rot2 v) (rot2_unitary_right v)
      · exact isMat2Unitary_one
  · rw [h1, hprod]

lemma twisted_word_trace_le (l : ℕ) (A : E l → (Fin 3 → ℝ)) :
    ∀ (n : ℕ) (es : Fin n → E l),
      ‖((List.finRange n).foldl (fun (acc : Mat l) i => acc *
          (rotU l (es i).1 (A (es i)) * P_swap l (es i).1 (tip (es i)) * (rotU l (es i).1 (A (es i)))ᴴ)) (1 : Mat l)).trace‖ ≤
      (P_perm (net es)).trace.re := by
  have hfold : ∀ (L : List (E l)),
      ∃ u : X l → Mat2, (∀ x, IsMat2Unitary (u x)) ∧
        L.foldl (fun (acc : Mat l) e => acc * (rotU l e.1 (A e) * P_swap l e.1 (tip e) * (rotU l e.1 (A e))ᴴ)) (1 : Mat l) =
          siteProd l u * P_perm (L.foldl (fun (σ : Equiv.Perm (X l)) e => σ.trans (Equiv.swap e.1 (tip e))) (1 : Equiv.Perm (X l))) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => exact ⟨fun _ => mat2One, fun _ => isMat2Unitary_one, by simp [siteProd_one, P_perm_one]⟩
    | append_singleton L e ih =>
      rcases ih with ⟨uL, huL, hL⟩
      rcases twisted_swap_as_siteProd l e (A e) with ⟨ue, hue, he⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hL, he]
      set σL : Equiv.Perm (X l) := L.foldl (fun (σ : Equiv.Perm (X l)) e => σ.trans (Equiv.swap e.1 (tip e))) (1 : Equiv.Perm (X l))
      have hpush : siteProd l uL * P_perm σL * (siteProd l ue * P_swap l e.1 (tip e)) =
          siteProd l (fun z => mat2Mul (uL z) (ue (σL z))) *
            P_perm (σL.trans (Equiv.swap e.1 (tip e))) := by
        calc siteProd l uL * P_perm σL * (siteProd l ue * P_swap l e.1 (tip e))
            = siteProd l uL * (P_perm σL * siteProd l ue) * P_swap l e.1 (tip e) := by
                simp only [Matrix.mul_assoc]
          _ = siteProd l uL * (siteProd l (fun z => ue (σL z)) * P_perm σL) * P_swap l e.1 (tip e) := by
                rw [P_perm_mul_siteProd]
          _ = (siteProd l uL * siteProd l (fun z => ue (σL z))) * (P_perm σL * P_swap l e.1 (tip e)) := by
                simp only [Matrix.mul_assoc]
          _ = siteProd l (fun z => mat2Mul (uL z) (ue (σL z))) *
                P_perm (σL.trans (Equiv.swap e.1 (tip e))) := by
                rw [siteProd_mul, P_swap, P_perm_mul]
      rw [hpush]
      exact ⟨fun z => mat2Mul (uL z) (ue (σL z)),
        fun z => isMat2Unitary_mul (huL z) (hue (σL z)), rfl⟩
  intro n es
  rcases hfold ((List.finRange n).map es) with ⟨u, hu, heq⟩
  rw [List.foldl_map, List.foldl_map] at heq
  rw [heq]
  exact (siteProd_perm_trace_norm_le (net es) u hu).1

lemma pow_sum_eq_sum_foldl {α : Type*} [Semiring α]
    {ι : Type*} [Fintype ι] (F : ι → α) :
    ∀ n : ℕ, (∑ i : ι, F i) ^ n =
      ∑ es : Fin n → ι, (List.finRange n).foldl (fun acc j => acc * F (es j)) (1 : α) := by
  intro n
  induction n with
  | zero => simp [Fintype.card_unique]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let eS : (Fin (n + 1) → ι) ≃ (Fin n → ι) × ι :=
      { toFun := fun es => (fun j => es j.castSucc, es (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun es => by
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        right_inv := fun ⟨es, x⟩ => by ext <;> simp }
    symm
    rw [Fintype.sum_equiv eS _ (fun p =>
        ((List.finRange n).foldl (fun acc j => acc * F (p.1 j)) (1 : α)) * F p.2) (fun es => by
      simp only [eS, Equiv.coe_fn_mk]
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map])]
    rw [Fintype.sum_prod_type]

lemma gibbsZ_H_twist_le (l : ℕ) (A : E l → (Fin 3 → ℝ)) {β : ℝ} (hβ : 0 ≤ β) :
    gibbsZ (H_twist_herm l A) β ≤ gibbsZ (H_R_herm l) β := by
  let K : Mat l := ∑ e : E l, rotU l e.1 (A e) * P_swap l e.1 (tip e) * (rotU l e.1 (A e))ᴴ
  let K0 : Mat l := ∑ e : E l, P_swap l e.1 (tip e)
  have hcardE : (Finset.univ : Finset (E l)).card = 3 * V l := by
    rw [Finset.card_univ]; exact FerroThermalTraceUniformBound.card_ferroE l
  have hsplit_gen : ∀ (F : E l → Mat l),
      (-β : ℂ) • (∑ e : E l, ((1 / 2 : ℝ) : ℂ) • (1 - F e)) =
        (((-(3 / 2 : ℝ) * (V l : ℝ) * β : ℝ) : ℂ) • (1 : Mat l)) +
        (((β / 2 : ℝ) : ℂ) • ∑ e : E l, F e) := fun F => by
    ext η ζ
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.sum_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hsum1 : ∑ e : E l, (((1 / 2 : ℝ) : ℂ) • (1 - F e)) η ζ =
        ((3 * V l : ℂ) * ((1 / 2 : ℝ) : ℂ)) * (1 : Mat l) η ζ -
        ((1 / 2 : ℝ) : ℂ) * ∑ e : E l, F e η ζ := by
      have hterm : ∀ e : E l, (((1 / 2 : ℝ) : ℂ) • (1 - F e)) η ζ =
          ((1 / 2 : ℝ) : ℂ) * (1 : Mat l) η ζ - ((1 / 2 : ℝ) : ℂ) * F e η ζ := fun e => by
        rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, hcardE, nsmul_eq_mul, ← Finset.mul_sum]
      push_cast; ring
    rw [hsum1]; push_cast; ring
  have hZ_series : ∀ (M : Mat l) (hM : M.IsHermitian) (KM : Mat l),
      (-β : ℂ) • M = (((-(3 / 2 : ℝ) * (V l : ℝ) * β : ℝ) : ℂ) • (1 : Mat l)) +
        (((β / 2 : ℝ) : ℂ) • KM) →
      gibbsZ hM β = Real.exp (-(3 / 2 : ℝ) * (V l : ℝ) * β) *
        ∑' n : ℕ, ((β / 2) ^ n / (n.factorial : ℝ)) * (KM ^ n).trace.re := by
    intro M hM KM hEq
    have hcomm : (((-(3 / 2 : ℝ) * (V l : ℝ) * β : ℝ) : ℂ) • (1 : Mat l)) *
        (((β / 2 : ℝ) : ℂ) • KM) =
        (((β / 2 : ℝ) : ℂ) • KM) *
        (((-(3 / 2 : ℝ) * (V l : ℝ) * β : ℝ) : ℂ) • (1 : Mat l)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, smul_smul]
    have hsc : matExp (((-(3 / 2 : ℝ) * (V l : ℝ) * β : ℝ) : ℂ) • (1 : Mat l)) =
        (Real.exp (-(3 / 2 : ℝ) * (V l : ℝ) * β) : ℂ) • (1 : Mat l) := by
      rw [matExp_eq_hermFuncC Matrix.isHermitian_one]
      have heig : ∀ i : Cfg l, (Matrix.isHermitian_one (n := Cfg l) (α := ℂ)).eigenvalues i = 1 := fun i => by
        have h := congr_arg (fun w => inner ℂ ((Matrix.isHermitian_one (n := Cfg l) (α := ℂ)).eigenvectorBasis i) w)
          (toEucCLM_eigenvector (Matrix.isHermitian_one (n := Cfg l) (α := ℂ)) i)
        rw [toEucCLM_one, ContinuousLinearMap.id_apply, inner_smul_right,
          inner_self_eq_norm_sq_to_K, (Matrix.isHermitian_one (n := Cfg l) (α := ℂ)).eigenvectorBasis.orthonormal.1 i] at h
        have h1 : (((1 : ℝ) : ℂ) ^ 2) = 1 := by norm_num
        change (((1 : ℝ) : ℂ) ^ 2) = ((Matrix.isHermitian_one (n := Cfg l) (α := ℂ)).eigenvalues i : ℂ) * (((1 : ℝ) : ℂ) ^ 2) at h
        rw [h1, mul_one] at h
        exact Complex.ofReal_injective h.symm
      conv_rhs => rw [← hermFuncC_one (Matrix.isHermitian_one (n := Cfg l) (α := ℂ)), hermFuncC_smul]
      refine hermFuncC_congr Matrix.isHermitian_one fun i => ?_
      rw [heig i, Complex.ofReal_one, mul_one, mul_one, Complex.ofReal_exp]
    have htr_exp : (matExp (((β / 2 : ℝ) : ℂ) • KM)).trace =
        ∑' n : ℕ, (((β / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * (KM ^ n).trace := by
      unfold Matrix.trace Matrix.diag
      change ∑ η : Cfg l, (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * ((((β / 2 : ℝ) : ℂ) • KM) ^ n) η η) = _
      have hs : ∀ η : Cfg l, Summable (fun n : ℕ =>
          ((n.factorial : ℂ)⁻¹) * ((((β / 2 : ℝ) : ℂ) • KM) ^ n) η η) := fun η => by
        refine (Real.summable_pow_div_factorial (opNorm (((β / 2 : ℝ) : ℂ) • KM))).of_norm_bounded fun n => ?_
        rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul (opNorm (((β / 2 : ℝ) : ℂ) • KM) ^ n)]
        have hstep : ‖((((β / 2 : ℝ) : ℂ) • KM) ^ n) η η‖ ≤ opNorm (((β / 2 : ℝ) : ℂ) • KM) ^ n :=
          (norm_entry_le_opNorm _ η η).trans (opNorm_pow_le _ n)
        exact mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (Nat.cast_nonneg n.factorial))
      rw [← Summable.tsum_finsetSum fun η _ => hs η]
      refine tsum_congr fun n => ?_
      rw [← Finset.mul_sum]
      have hpow : ((((β / 2 : ℝ) : ℂ) • KM) ^ n) = (((β / 2) ^ n : ℝ) : ℂ) • (KM ^ n) := by
        rw [smul_pow, Complex.ofReal_pow]
      rw [hpow]
      simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc]
      congr 1; push_cast; ring
    have htr_re : (matExp (((β / 2 : ℝ) : ℂ) • KM)).trace.re =
        ∑' n : ℕ, ((β / 2) ^ n / (n.factorial : ℝ)) * (KM ^ n).trace.re := by
      rw [htr_exp]
      have hsC : Summable (fun n : ℕ => (((β / 2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * (KM ^ n).trace) := by
        refine ((Real.summable_pow_div_factorial ((β / 2) * opNorm KM)).mul_left
          (Fintype.card (Cfg l) : ℝ)).of_norm_bounded fun n => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have htr_bd : ‖(KM ^ n).trace‖ ≤ (Fintype.card (Cfg l) : ℝ) * opNorm KM ^ n := by
          unfold Matrix.trace Matrix.diag
          calc ‖∑ η : Cfg l, (KM ^ n) η η‖
              ≤ ∑ η : Cfg l, ‖(KM ^ n) η η‖ := norm_sum_le _ _
            _ ≤ ∑ _η : Cfg l, opNorm KM ^ n :=
                Finset.sum_le_sum fun η _ => (norm_entry_le_opNorm _ η η).trans (opNorm_pow_le KM n)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        calc (β / 2) ^ n / (n.factorial : ℝ) * ‖(KM ^ n).trace‖
            ≤ (β / 2) ^ n / (n.factorial : ℝ) * ((Fintype.card (Cfg l) : ℝ) * opNorm KM ^ n) :=
              mul_le_mul_of_nonneg_left htr_bd (by positivity)
          _ = (Fintype.card (Cfg l) : ℝ) * (((β / 2) * opNorm KM) ^ n / (n.factorial : ℝ)) := by
              rw [mul_pow]; ring
      rw [Complex.re_tsum hsC]
      exact tsum_congr fun n => Complex.re_ofReal_mul _ _
    have hG : gibbsZ hM β = (matExp ((-β : ℂ) • M)).trace.re := by
      rw [← gibbsMat_eq_matExp hM β, gibbsMat_trace, Complex.ofReal_re]
    rw [hG, hEq, matExp_add_of_commute hcomm, hsc, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, htr_re]
  rw [hZ_series (H_twist l A) (H_twist_herm l A) K (hsplit_gen _),
      hZ_series (H_R l) (H_R_herm l) K0 (hsplit_gen _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hterm_le : ∀ n : ℕ, ((β / 2) ^ n / (n.factorial : ℝ)) * (K ^ n).trace.re ≤
      ((β / 2) ^ n / (n.factorial : ℝ)) * (K0 ^ n).trace.re := fun n => by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hK : (K ^ n).trace.re ≤ ‖(K ^ n).trace‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    have hK_bd : ‖(K ^ n).trace‖ ≤ (K0 ^ n).trace.re := by
      dsimp only [K, K0]
      rw [pow_sum_eq_sum_foldl, pow_sum_eq_sum_foldl, Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum]
      let fTw : E l → Mat l := fun e => rotU l e.1 (A e) * P_swap l e.1 (tip e) * (rotU l e.1 (A e))ᴴ
      calc ‖∑ es : Fin n → E l, ((List.finRange n).foldl (fun (acc : Mat l) j => acc * fTw (es j)) (1 : Mat l)).trace‖
          ≤ ∑ es : Fin n → E l, ‖((List.finRange n).foldl (fun (acc : Mat l) j => acc * fTw (es j)) (1 : Mat l)).trace‖ := norm_sum_le _ _
        _ ≤ ∑ es : Fin n → E l, (P_perm (net es)).trace.re :=
            Finset.sum_le_sum fun es _ => twisted_word_trace_le l A n es
        _ = ∑ es : Fin n → E l, ((List.finRange n).foldl (fun (acc : Mat l) j => acc * P_swap l (es j).1 (tip (es j))) (1 : Mat l)).trace.re := by
            refine Finset.sum_congr rfl fun es _ => ?_
            have hfold0 : ∀ (L : List (E l)),
                L.foldl (fun (acc : Mat l) e => acc * P_swap l e.1 (tip e)) (1 : Mat l) =
                P_perm (L.foldl (fun (σ : Equiv.Perm (X l)) e => σ.trans (Equiv.swap e.1 (tip e))) (1 : Equiv.Perm (X l))) := by
              intro L
              induction L using List.reverseRecOn with
              | nil => simp [P_perm_one]
              | append_singleton L e ih =>
                rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
                  List.foldl_append, List.foldl_cons, List.foldl_nil, ih, P_swap, P_perm_mul]
            have h0 := hfold0 ((List.finRange n).map es)
            rw [List.foldl_map, List.foldl_map] at h0
            rw [h0]; rfl
    exact hK.trans hK_bd
  have hs1 : Summable (fun n : ℕ => ((β / 2) ^ n / (n.factorial : ℝ)) * (K ^ n).trace.re) := by
    refine ((Real.summable_pow_div_factorial ((β / 2) * opNorm K)).mul_left
      (Fintype.card (Cfg l) : ℝ)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hbd : |(K ^ n).trace.re| ≤ (Fintype.card (Cfg l) : ℝ) * opNorm K ^ n := by
      refine (Complex.abs_re_le_norm _).trans ?_
      unfold Matrix.trace Matrix.diag
      calc ‖∑ η : Cfg l, (K ^ n) η η‖
          ≤ ∑ η : Cfg l, ‖(K ^ n) η η‖ := norm_sum_le _ _
        _ ≤ ∑ _η : Cfg l, opNorm K ^ n :=
            Finset.sum_le_sum fun η _ => (norm_entry_le_opNorm _ η η).trans (opNorm_pow_le K n)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (β / 2) ^ n / (n.factorial : ℝ) * |(K ^ n).trace.re|
        ≤ (β / 2) ^ n / (n.factorial : ℝ) * ((Fintype.card (Cfg l) : ℝ) * opNorm K ^ n) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (Fintype.card (Cfg l) : ℝ) * (((β / 2) * opNorm K) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow]; ring
  have hs2 : Summable (fun n : ℕ => ((β / 2) ^ n / (n.factorial : ℝ)) * (K0 ^ n).trace.re) := by
    refine ((Real.summable_pow_div_factorial ((β / 2) * opNorm K0)).mul_left
      (Fintype.card (Cfg l) : ℝ)).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hbd : |(K0 ^ n).trace.re| ≤ (Fintype.card (Cfg l) : ℝ) * opNorm K0 ^ n := by
      refine (Complex.abs_re_le_norm _).trans ?_
      unfold Matrix.trace Matrix.diag
      calc ‖∑ η : Cfg l, (K0 ^ n) η η‖
          ≤ ∑ η : Cfg l, ‖(K0 ^ n) η η‖ := norm_sum_le _ _
        _ ≤ ∑ _η : Cfg l, opNorm K0 ^ n :=
            Finset.sum_le_sum fun η _ => (norm_entry_le_opNorm _ η η).trans (opNorm_pow_le K0 n)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (β / 2) ^ n / (n.factorial : ℝ) * |(K0 ^ n).trace.re|
        ≤ (β / 2) ^ n / (n.factorial : ℝ) * ((Fintype.card (Cfg l) : ℝ) * opNorm K0 ^ n) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (Fintype.card (Cfg l) : ℝ) * (((β / 2) * opNorm K0) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow]; ring
  exact Summable.tsum_le_tsum hterm_le hs1 hs2

lemma relEnt_ge_twist_energy (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    (A : E l → (Fin 3 → ℝ)) {β : ℝ} (hβ : 0 < β) :
    β * (qExpR τ (H_R l) - qExpR τ (H_twist l A)) ≤
      relEntGibbs hτ.hermitian (H_R_herm l) β := by
  have h0 := relEntGibbs_nonneg hτ (H_twist_herm l A) β
  have hZ := gibbsZ_H_twist_le l A hβ.le
  have hlog : Real.log (gibbsZ (H_twist_herm l A) β) ≤ Real.log (gibbsZ (H_R_herm l) β) :=
    Real.log_le_log (gibbsZ_pos (H_twist_herm l A) β) hZ
  unfold relEntGibbs at h0 ⊢
  linarith

noncomputable def q_site (l : ℕ) (τ : Mat l) (x : X l) (n : Fin 3 → ℝ) : ℝ :=
  qExpR τ (1 - sigmaDot l x n)

lemma q_site_nonneg (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) (x : X l)
    {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) :
    0 ≤ q_site l τ x n :=
  qExpR_nonneg_of_posSemidef hτ.psd (one_sub_sigmaDot_psd l x hn)

lemma q_site_le_two (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) (x : X l)
    {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) :
    q_site l τ x n ≤ 2 := by
  unfold q_site qExpR
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hτ.tr_one, Complex.sub_re, Complex.one_re]
  have habs := abs_qExpR_le_opNorm hτ (sigmaDot l x n)
  have hop := sigmaDot_opNorm_le l x n
  rw [hn, Real.sqrt_one] at hop
  change 1 - qExpR τ (sigmaDot l x n) ≤ 2
  linarith [neg_abs_le (qExpR τ (sigmaDot l x n))]

lemma factorize_sigma_left (l : ℕ) {τ : Mat l} (hτ : IsDensity τ) (x : X l)
    {n : Fin 3 → ℝ} (hn : ∑ a : Fin 3, n a ^ 2 = 1) (a : Fin 3)
    (B : Mat l) (hBcomm : B * sigmaDot l x n = sigmaDot l x n * B) :
    ‖qExp τ (sigma l x a * B) - (n a : ℂ) * qExp τ B‖ ≤
      2 * Real.sqrt 2 * opNorm B * Real.sqrt (q_site l τ x n) := by
  let w : Fin 3 → ℝ := fun c => (if c = a then 1 else 0) - n a * n c
  have hwn : ∑ c : Fin 3, w c * n c = 0 := by
    dsimp only [w]
    simp only [sub_mul, Finset.sum_sub_distrib, Fin.sum_univ_three] at hn ⊢
    fin_cases a
    · simp; linear_combination -n 0 * hn
    · simp; linear_combination -n 1 * hn
    · simp; linear_combination -n 2 * hn
  have hw_sq : ∑ c : Fin 3, w c ^ 2 ≤ 1 := by
    have h : ∑ c : Fin 3, w c ^ 2 = 1 - n a ^ 2 := by
      dsimp only [w]
      simp only [Fin.sum_univ_three] at hn ⊢
      fin_cases a <;> simp <;> nlinarith
    rw [h]; nlinarith [sq_nonneg (n a)]
  have hdecomp : sigma l x a - (n a : ℂ) • 1 =
      -(n a : ℂ) • (1 - sigmaDot l x n) + sigmaDot l x w := by
    unfold sigmaDot
    ext η ζ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.sum_apply, smul_eq_mul, Fin.sum_univ_three, w]
    fin_cases a <;> simp <;> ring
  set Pm : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 - sigmaDot l x n)
  set Pp : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 + sigmaDot l x n)
  have hPm_herm : Pm.IsHermitian := by
    unfold Matrix.IsHermitian Pm
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (sigmaDot_herm l x n).eq]; simp
  have hPp_herm : Pp.IsHermitian := by
    unfold Matrix.IsHermitian Pp
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      (sigmaDot_herm l x n).eq]; simp
  have hPm_sq : Pm * Pm = Pm := by
    unfold Pm
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPp_sq : Pp * Pp = Pp := by
    unfold Pp
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
  have hPp_Pm : Pp * Pm = 0 := by
    unfold Pp Pm
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hanti : sigmaDot l x w * sigmaDot l x n + sigmaDot l x n * sigmaDot l x w = 0 := by
    rw [sigmaDot_mul, sigmaDot_mul, hwn]
    have hnw : ∑ c : Fin 3, n c * w c = 0 := by
      rw [← hwn]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hnw, Complex.ofReal_zero, zero_smul, zero_add, zero_add, ← smul_add]
    have hcr : sigmaDot l x (fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * w i * n j) +
        sigmaDot l x (fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n i * w j) = 0 := by
      rw [← sigmaDot_add]
      have h0 : (fun c : Fin 3 =>
          (∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * w i * n j) +
          ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n i * w j) = 0 := by
        funext c; fin_cases c <;> simp [Fin.sum_univ_three, leviCivita] <;> ring
      rw [h0]; unfold sigmaDot; simp
    rw [hcr, smul_zero]
  have hW_split : sigmaDot l x w = Pm * sigmaDot l x w + Pp * sigmaDot l x w * Pm := by
    have hPp_W_Pp : Pp * sigmaDot l x w * Pp = 0 := by
      have hsw : sigmaDot l x w * Pp = Pm * sigmaDot l x w := by
        unfold Pp Pm
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul,
          Matrix.mul_one, Matrix.one_mul]
        refine congrArg (((1 / 2 : ℝ) : ℂ) • ·) ?_
        ext η ζ
        have h0 := congr_fun (congr_fun hanti η) ζ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h0 ⊢
        linear_combination h0
      rw [Matrix.mul_assoc, hsw, ← Matrix.mul_assoc, hPp_Pm, Matrix.zero_mul]
    have hsum1 : Pp + Pm = 1 := by
      unfold Pp Pm
      ext η ζ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast; ring
    calc sigmaDot l x w
        = (Pm + Pp) * sigmaDot l x w := by rw [add_comm Pm Pp, hsum1, Matrix.one_mul]
      _ = Pm * sigmaDot l x w + Pp * sigmaDot l x w * (Pp + Pm) := by
            rw [Matrix.add_mul, hsum1, Matrix.mul_one]
      _ = Pm * sigmaDot l x w + Pp * sigmaDot l x w * Pm := by
            rw [Matrix.mul_add, hPp_W_Pp, zero_add]
  have hPm_comm : Pm * B = B * Pm := by
    unfold Pm
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hBcomm]
  have hqPm : qExpR τ Pm = q_site l τ x n / 2 := by
    unfold Pm q_site qExpR
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
  have hqnn : 0 ≤ q_site l τ x n := q_site_nonneg l hτ x hn
  have hW_op : opNorm (sigmaDot l x w) ≤ 1 :=
    (sigmaDot_opNorm_le l x w).trans (Real.sqrt_le_one.mpr hw_sq)
  have hPp_op : opNorm Pp ≤ 1 := by
    have hPp_psd : Pp.PosSemidef := by
      rw [show Pp = Ppᴴ * Pp by rw [hPp_herm.eq, hPp_sq]]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have h1Pp : (1 - Pp).PosSemidef := by
      have heq : 1 - Pp = Pm := by
        unfold Pp Pm
        ext η ζ
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        push_cast; ring
      rw [heq, show Pm = Pmᴴ * Pm by rw [hPm_herm.eq, hPm_sq]]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact opNorm_posSemidef_le_of_le_one hPp_psd h1Pp
  have hterm_CS : ∀ (M : Mat l), ‖qExp τ (Pm * M)‖ ≤ opNorm M * Real.sqrt (q_site l τ x n / 2) := fun M => by
    have hcs := qExp_cauchy_schwarz_sqrt hτ.psd Pm M
    rw [hPm_herm.eq, hPm_sq, hqPm] at hcs
    have hM2 : qExpR τ (Mᴴ * M) ≤ opNorm M ^ 2 := by
      have h1 := (abs_qExpR_le_opNorm hτ (Mᴴ * M)).trans
        ((opNorm_mul_le Mᴴ M).trans (by rw [opNorm_conjTranspose, ← sq]))
      exact (le_abs_self _).trans h1
    have hsqM : Real.sqrt (qExpR τ (Mᴴ * M)) ≤ opNorm M := by
      have := Real.sqrt_le_sqrt hM2
      rwa [Real.sqrt_sq (opNorm_nonneg M)] at this
    calc ‖qExp τ (Pm * M)‖
        ≤ Real.sqrt (q_site l τ x n / 2) * Real.sqrt (qExpR τ (Mᴴ * M)) := hcs
      _ ≤ Real.sqrt (q_site l τ x n / 2) * opNorm M :=
          mul_le_mul_of_nonneg_left hsqM (Real.sqrt_nonneg _)
      _ = opNorm M * Real.sqrt (q_site l τ x n / 2) := mul_comm _ _
  have hterm_CS_R : ∀ (M : Mat l), ‖qExp τ (M * Pm)‖ ≤ opNorm M * Real.sqrt (q_site l τ x n / 2) := fun M => by
    have hcs := qExp_cauchy_schwarz_sqrt hτ.psd M Pm
    rw [hPm_herm.eq, hPm_sq, hqPm] at hcs
    have hM2 : qExpR τ (M * Mᴴ) ≤ opNorm M ^ 2 := by
      have h1 := (abs_qExpR_le_opNorm hτ (M * Mᴴ)).trans
        ((opNorm_mul_le M Mᴴ).trans (by rw [opNorm_conjTranspose, ← sq]))
      exact (le_abs_self _).trans h1
    have hsqM : Real.sqrt (qExpR τ (M * Mᴴ)) ≤ opNorm M := by
      have := Real.sqrt_le_sqrt hM2
      rwa [Real.sqrt_sq (opNorm_nonneg M)] at this
    exact hcs.trans (mul_le_mul_of_nonneg_right hsqM (Real.sqrt_nonneg _))
  have hlhs_eq : qExp τ (sigma l x a * B) - (n a : ℂ) * qExp τ B =
      (-2 * (n a : ℂ)) * qExp τ (Pm * B) +
      qExp τ (Pm * (sigmaDot l x w * B)) +
      qExp τ ((Pp * sigmaDot l x w * B) * Pm) := by
    have h2Pm : 1 - sigmaDot l x n = (2 : ℂ) • Pm := by
      unfold Pm; ext η ζ; simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hmat : sigma l x a * B - (n a : ℂ) • B =
        (-2 * (n a : ℂ)) • (Pm * B) + Pm * (sigmaDot l x w * B) + (Pp * sigmaDot l x w * B) * Pm := by
      have hterm1 : (-(n a : ℂ) • (1 - sigmaDot l x n)) * B = (-2 * (n a : ℂ)) • (Pm * B) := by
        rw [h2Pm, smul_smul, Matrix.smul_mul]
        ext η ζ; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
      have hterm2 : sigmaDot l x w * B = Pm * (sigmaDot l x w * B) + (Pp * sigmaDot l x w * B) * Pm := by
        calc sigmaDot l x w * B
            = (Pm * sigmaDot l x w + Pp * sigmaDot l x w * Pm) * B := congrArg (· * B) hW_split
          _ = Pm * (sigmaDot l x w * B) + (Pp * sigmaDot l x w) * (Pm * B) := by
                rw [Matrix.add_mul]; simp only [mul_assoc]
          _ = Pm * (sigmaDot l x w * B) + (Pp * sigmaDot l x w * B) * Pm := by
                rw [hPm_comm]; simp only [mul_assoc]
      calc sigma l x a * B - (n a : ℂ) • B
          = (sigma l x a - (n a : ℂ) • 1) * B := by
              rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = (-(n a : ℂ) • (1 - sigmaDot l x n) + sigmaDot l x w) * B := by rw [hdecomp]
        _ = (-(n a : ℂ) • (1 - sigmaDot l x n)) * B + sigmaDot l x w * B := Matrix.add_mul _ _ _
        _ = (-2 * (n a : ℂ)) • (Pm * B) + Pm * (sigmaDot l x w * B) + (Pp * sigmaDot l x w * B) * Pm := by
              conv_lhs => rw [hterm1, hterm2]
              ext η ζ; simp only [Matrix.add_apply]; ring
    unfold qExp
    have htr := congr_arg (fun M : Mat l => (τ * M).trace) hmat
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr
    exact htr
  rw [hlhs_eq]
  have hna : |n a| ≤ 1 := by
    have hsq : n a ^ 2 ≤ 1 := by
      rw [← hn]
      exact Finset.single_le_sum (f := fun c : Fin 3 => n c ^ 2) (fun c _ => sq_nonneg (n c)) (Finset.mem_univ a)
    nlinarith [sq_abs (n a), abs_nonneg (n a)]
  have h1 : ‖(-2 * (n a : ℂ)) * qExp τ (Pm * B)‖ ≤ 2 * opNorm B * Real.sqrt (q_site l τ x n / 2) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    calc 2 * |n a| * ‖qExp τ (Pm * B)‖
        ≤ 2 * 1 * (opNorm B * Real.sqrt (q_site l τ x n / 2)) :=
          mul_le_mul (by linarith) (hterm_CS B) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h2 : ‖qExp τ (Pm * (sigmaDot l x w * B))‖ ≤ opNorm B * Real.sqrt (q_site l τ x n / 2) := by
    refine (hterm_CS (sigmaDot l x w * B)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc opNorm (sigmaDot l x w * B)
        ≤ opNorm (sigmaDot l x w) * opNorm B := opNorm_mul_le _ _
      _ ≤ 1 * opNorm B := mul_le_mul_of_nonneg_right hW_op (opNorm_nonneg B)
      _ = opNorm B := one_mul _
  have h3 : ‖qExp τ ((Pp * sigmaDot l x w * B) * Pm)‖ ≤ opNorm B * Real.sqrt (q_site l τ x n / 2) := by
    refine (hterm_CS_R (Pp * sigmaDot l x w * B)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    calc opNorm (Pp * sigmaDot l x w * B)
        ≤ opNorm (Pp * sigmaDot l x w) * opNorm B := opNorm_mul_le _ _
      _ ≤ (opNorm Pp * opNorm (sigmaDot l x w)) * opNorm B :=
          mul_le_mul_of_nonneg_right (opNorm_mul_le _ _) (opNorm_nonneg B)
      _ ≤ (1 * 1) * opNorm B :=
          mul_le_mul_of_nonneg_right (mul_le_mul hPp_op hW_op (opNorm_nonneg _) zero_le_one) (opNorm_nonneg B)
      _ = opNorm B := by ring
  have hsqrt2 : 4 * Real.sqrt (q_site l τ x n / 2) = 2 * Real.sqrt 2 * Real.sqrt (q_site l τ x n) := by
    rw [Real.sqrt_div hqnn]
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2pos.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hna2 := norm_add_le ((-2 * (n a : ℂ)) * qExp τ (Pm * B)) (qExp τ (Pm * (sigmaDot l x w * B)))
  calc ‖(-2 * (n a : ℂ)) * qExp τ (Pm * B) + qExp τ (Pm * (sigmaDot l x w * B)) +
          qExp τ ((Pp * sigmaDot l x w * B) * Pm)‖
      ≤ ‖(-2 * (n a : ℂ)) * qExp τ (Pm * B) + qExp τ (Pm * (sigmaDot l x w * B))‖ +
        ‖qExp τ ((Pp * sigmaDot l x w * B) * Pm)‖ := norm_add_le _ _
    _ ≤ ‖(-2 * (n a : ℂ)) * qExp τ (Pm * B)‖ + ‖qExp τ (Pm * (sigmaDot l x w * B))‖ +
        ‖qExp τ ((Pp * sigmaDot l x w * B) * Pm)‖ := by linarith
    _ ≤ opNorm B * (4 * Real.sqrt (q_site l τ x n / 2)) := by linarith
    _ = 2 * Real.sqrt 2 * opNorm B * Real.sqrt (q_site l τ x n) := by rw [hsqrt2]; ring

lemma perp_sigmaDot_two_site_bound (l : ℕ) {τ : Mat l} (hτ : IsDensity τ)
    {x y : X l} (hxy : x ≠ y) {n w : Fin 3 → ℝ}
    (hn : ∑ a : Fin 3, n a ^ 2 = 1) (hw : ∑ a : Fin 3, w a ^ 2 = 1)
    (hwn : ∑ a : Fin 3, w a * n a = 0) :
    |qExpR τ (sigmaDot l x w * sigmaDot l y w)| ≤ Real.sqrt (2 * q_site l τ x n) := by
  set Pm : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 - sigmaDot l x n)
  set Pp : Mat l := ((1 / 2 : ℝ) : ℂ) • (1 + sigmaDot l x n)
  have hPm_herm : Pm.IsHermitian := by
    unfold Matrix.IsHermitian Pm
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (sigmaDot_herm l x n).eq]; simp
  have hPm_sq : Pm * Pm = Pm := by
    unfold Pm
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; push_cast; ring
  have hPp_Pm : Pp * Pm = 0 := by
    unfold Pp Pm
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
    ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]; ring
  have hanti : sigmaDot l x w * sigmaDot l x n + sigmaDot l x n * sigmaDot l x w = 0 := by
    rw [sigmaDot_mul, sigmaDot_mul, hwn]
    have hnw : ∑ c : Fin 3, n c * w c = 0 := by
      rw [← hwn]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hnw, Complex.ofReal_zero, zero_smul, zero_add, zero_add, ← smul_add]
    have hcr : sigmaDot l x (fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * w i * n j) +
        sigmaDot l x (fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n i * w j) = 0 := by
      rw [← sigmaDot_add]
      have h0 : (fun c : Fin 3 =>
          (∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * w i * n j) +
          ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n i * w j) = 0 := by
        funext c; fin_cases c <;> simp [Fin.sum_univ_three, leviCivita] <;> ring
      rw [h0]; unfold sigmaDot; simp
    rw [hcr, smul_zero]
  have hW_split : sigmaDot l x w = Pm * sigmaDot l x w + Pp * sigmaDot l x w * Pm := by
    have hsw : sigmaDot l x w * Pp = Pm * sigmaDot l x w := by
      unfold Pp Pm
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul]
      refine congrArg (((1 / 2 : ℝ) : ℂ) • ·) ?_
      ext η ζ
      have h0 := congr_fun (congr_fun hanti η) ζ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at h0 ⊢
      linear_combination h0
    have hsum1 : Pp + Pm = 1 := by
      unfold Pp Pm
      ext η ζ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      push_cast; ring
    calc sigmaDot l x w
        = (Pm + Pp) * sigmaDot l x w := by rw [add_comm Pm Pp, hsum1, Matrix.one_mul]
      _ = Pm * sigmaDot l x w + Pp * sigmaDot l x w * (Pp + Pm) := by
            rw [Matrix.add_mul, hsum1, Matrix.mul_one]
      _ = Pm * sigmaDot l x w + Pp * sigmaDot l x w * Pm := by
            rw [Matrix.mul_add, Matrix.mul_assoc Pp _ Pp, hsw, ← Matrix.mul_assoc, hPp_Pm,
              Matrix.zero_mul, zero_add]
  have hcomm_xy : ∀ u v : Fin 3 → ℝ, sigmaDot l x u * sigmaDot l y v = sigmaDot l y v * sigmaDot l x u := by
    intro u v
    rw [sigmaDot_eq_siteOp, sigmaDot_eq_siteOp]
    exact siteOp_comm_ne l hxy _ _
  have hPm_comm : Pm * sigmaDot l y w = sigmaDot l y w * Pm := by
    unfold Pm
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hcomm_xy]
  have hqPm : qExpR τ Pm = q_site l τ x n / 2 := by
    unfold Pm q_site qExpR
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
  have hW_op : ∀ z : X l, opNorm (sigmaDot l z w) ≤ 1 := fun z => by
    have := sigmaDot_opNorm_le l z w; rw [hw, Real.sqrt_one] at this; exact this
  have hPp_op : opNorm Pp ≤ 1 := by
    have hPp_herm : Pp.IsHermitian := by
      unfold Matrix.IsHermitian Pp
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        (sigmaDot_herm l x n).eq]; simp
    have hPp_sq : Pp * Pp = Pp := by
      unfold Pp
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.one_mul, Matrix.mul_one, sigmaDot_sq, hn, Complex.ofReal_one, one_smul]
      ext η ζ; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; push_cast; ring
    have hPp_psd : Pp.PosSemidef := by
      rw [show Pp = Ppᴴ * Pp by rw [hPp_herm.eq, hPp_sq]]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have h1Pp : (1 - Pp).PosSemidef := by
      have heq : 1 - Pp = Pm := by
        unfold Pp Pm
        ext η ζ
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        push_cast; ring
      rw [heq, show Pm = Pmᴴ * Pm by rw [hPm_herm.eq, hPm_sq]]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    exact opNorm_posSemidef_le_of_le_one hPp_psd h1Pp
  have hsplit_exp : qExp τ (sigmaDot l x w * sigmaDot l y w) =
      qExp τ (Pm * (sigmaDot l x w * sigmaDot l y w)) +
      qExp τ ((Pp * sigmaDot l x w * sigmaDot l y w) * Pm) := by
    have hmat : sigmaDot l x w * sigmaDot l y w =
        Pm * (sigmaDot l x w * sigmaDot l y w) + (Pp * sigmaDot l x w * sigmaDot l y w) * Pm := by
      calc sigmaDot l x w * sigmaDot l y w
          = (Pm * sigmaDot l x w + Pp * sigmaDot l x w * Pm) * sigmaDot l y w :=
              congrArg (· * sigmaDot l y w) hW_split
        _ = Pm * (sigmaDot l x w * sigmaDot l y w) + (Pp * sigmaDot l x w) * (Pm * sigmaDot l y w) := by
              rw [Matrix.add_mul]; simp only [mul_assoc]
        _ = Pm * (sigmaDot l x w * sigmaDot l y w) + (Pp * sigmaDot l x w * sigmaDot l y w) * Pm := by
              rw [hPm_comm]; simp only [mul_assoc]
    unfold qExp
    conv_lhs => rw [hmat, Matrix.mul_add, Matrix.trace_add]
  have h1 : ‖qExp τ (Pm * (sigmaDot l x w * sigmaDot l y w))‖ ≤ Real.sqrt (q_site l τ x n / 2) := by
    have hcs := qExp_cauchy_schwarz_sqrt hτ.psd Pm (sigmaDot l x w * sigmaDot l y w)
    rw [hPm_herm.eq, hPm_sq, hqPm] at hcs
    have hM_op : opNorm (sigmaDot l x w * sigmaDot l y w) ≤ 1 :=
      (opNorm_mul_le _ _).trans (by nlinarith [hW_op x, hW_op y, opNorm_nonneg (sigmaDot l y w)])
    have hM2 : qExpR τ ((sigmaDot l x w * sigmaDot l y w)ᴴ * (sigmaDot l x w * sigmaDot l y w)) ≤ 1 :=
      ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans
        ((opNorm_mul_le _ _).trans (by
          rw [opNorm_conjTranspose]
          nlinarith only [hM_op, opNorm_nonneg (sigmaDot l x w * sigmaDot l y w)]))
    exact hcs.trans (by
      have := Real.sqrt_le_one.mpr hM2
      nlinarith only [this, Real.sqrt_nonneg (q_site l τ x n / 2)])
  have h2 : ‖qExp τ ((Pp * sigmaDot l x w * sigmaDot l y w) * Pm)‖ ≤ Real.sqrt (q_site l τ x n / 2) := by
    have hcs := qExp_cauchy_schwarz_sqrt hτ.psd (Pp * sigmaDot l x w * sigmaDot l y w) Pm
    rw [hPm_herm.eq, hPm_sq, hqPm] at hcs
    have hM_op : opNorm (Pp * sigmaDot l x w * sigmaDot l y w) ≤ 1 := by
      have h1 : opNorm (Pp * sigmaDot l x w) ≤ 1 :=
        (opNorm_mul_le _ _).trans (by nlinarith only [hPp_op, hW_op x, opNorm_nonneg Pp, opNorm_nonneg (sigmaDot l x w)])
      exact (opNorm_mul_le _ _).trans (by nlinarith only [h1, hW_op y, opNorm_nonneg (Pp * sigmaDot l x w), opNorm_nonneg (sigmaDot l y w)])
    have hM2 : qExpR τ ((Pp * sigmaDot l x w * sigmaDot l y w) * (Pp * sigmaDot l x w * sigmaDot l y w)ᴴ) ≤ 1 :=
      ((le_abs_self _).trans (abs_qExpR_le_opNorm hτ _)).trans
        ((opNorm_mul_le _ _).trans (by
          rw [opNorm_conjTranspose]
          nlinarith only [hM_op, opNorm_nonneg (Pp * sigmaDot l x w * sigmaDot l y w)]))
    exact hcs.trans (by
      have := Real.sqrt_le_one.mpr hM2
      nlinarith only [this, Real.sqrt_nonneg (q_site l τ x n / 2)])
  have h2sqrt : 2 * Real.sqrt (q_site l τ x n / 2) = Real.sqrt (2 * q_site l τ x n) := by
    have hqnn := q_site_nonneg l hτ x hn
    rw [Real.sqrt_div hqnn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2pos.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  calc |qExpR τ (sigmaDot l x w * sigmaDot l y w)|
      ≤ ‖qExp τ (sigmaDot l x w * sigmaDot l y w)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖qExp τ (Pm * (sigmaDot l x w * sigmaDot l y w))‖ +
        ‖qExp τ ((Pp * sigmaDot l x w * sigmaDot l y w) * Pm)‖ := by rw [hsplit_exp]; exact norm_add_le _ _
    _ ≤ 2 * Real.sqrt (q_site l τ x n / 2) := by linarith
    _ = Real.sqrt (2 * q_site l τ x n) := h2sqrt

lemma twistedBond_sub_h_bond_eq (l : ℕ) (e : E l) (v : Fin 3 → ℝ)
    (hr : Real.sqrt (∑ a : Fin 3, v a ^ 2) ≠ 0) :
    let r := Real.sqrt (∑ a : Fin 3, v a ^ 2)
    twistedBond l e v - h_bond l e.1 (tip e) =
      (((1 - Real.cos r) / 4 : ℝ) : ℂ) •
        (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
          ((r ^ 2 : ℝ)⁻¹ : ℂ) • (sigmaDot l e.1 v * sigmaDot l (tip e) v)) -
      ((Real.sin r / r : ℝ) : ℂ) • ∑ a : Fin 3, (v a : ℂ) • J_bond l e.1 (tip e) a := by
  intro r
  have hne : e.1 ≠ tip e := site_ne_tip e
  have hrot_sigma : ∀ a : Fin 3,
      rotU l e.1 v * sigma l e.1 a * (rotU l e.1 v)ᴴ =
      sigmaDot l e.1 (rodrigues v (fun c => if c = a then 1 else 0)) := fun a => by
    have ha : sigma l e.1 a = sigmaDot l e.1 (fun c => if c = a then 1 else 0) := by
      unfold sigmaDot
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [ha, rotU_conj_sigmaDot]
  have hrot_comm_tip : ∀ a : Fin 3,
      (rotU l e.1 v)ᴴ * sigma l (tip e) a = sigma l (tip e) a * (rotU l e.1 v)ᴴ := fun a => by
    unfold rotU sigma
    rw [siteOp_conjTranspose]
    exact siteOp_comm_ne l hne _ _
  have hconj_swap : rotU l e.1 v * P_swap l e.1 (tip e) * (rotU l e.1 v)ᴴ =
      ((1 / 2 : ℝ) : ℂ) • (1 + ∑ a : Fin 3,
        sigmaDot l e.1 (rodrigues v (fun c => if c = a then 1 else 0)) * sigma l (tip e) a) := by
    rw [P_swap_eq_heisenberg l hne, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, rotU_unitary_right, Finset.mul_sum, Finset.sum_mul]
    refine congrArg (fun M : Mat l => ((1 / 2 : ℝ) : ℂ) • ((1 : Mat l) + M)) ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (rotU l e.1 v * sigma l e.1 a), ← hrot_comm_tip a,
      ← Matrix.mul_assoc, hrot_sigma a]
  have hrod_eval : ∀ a c : Fin 3,
      rodrigues v (fun d => if d = a then 1 else 0) c =
      Real.cos r * (if c = a then 1 else 0) +
      ((1 - Real.cos r) / r ^ 2 * v a) * v c -
      (Real.sin r / r) * ∑ b : Fin 3, leviCivita b a c * v b := fun a c => by
    unfold rodrigues
    dsimp only
    rw [if_neg hr]
    have hvw : ∑ d : Fin 3, v d * (if d = a then 1 else 0) = v a := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro d _ hda; simp [hda]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hcr : ∑ b : Fin 3, ∑ d : Fin 3, leviCivita b d c * v b * (if d = a then 1 else 0) =
        ∑ b : Fin 3, leviCivita b a c * v b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro d _ hda; simp [hda]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hvw, hcr]
  have hdiff : twistedBond l e v - h_bond l e.1 (tip e) =
      ((1 / 4 : ℝ) : ℂ) • (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a -
        ∑ a : Fin 3, sigmaDot l e.1 (rodrigues v (fun d => if d = a then 1 else 0)) * sigma l (tip e) a) := by
    unfold twistedBond h_bond
    rw [hconj_swap, P_swap_eq_heisenberg l hne]
    ext η ζ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  rw [hdiff]
  have hJ_expand : ∑ b : Fin 3, (v b : ℂ) • J_bond l e.1 (tip e) b =
      -((1 / 4 : ℝ) : ℂ) • ∑ a : Fin 3, ∑ c : Fin 3,
        (((∑ b : Fin 3, leviCivita b a c * v b : ℝ) : ℂ) • (sigma l e.1 c * sigma l (tip e) a)) := by
    ext η ζ
    unfold J_bond spinOp
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    have hL : ∑ b : Fin 3, ((v b : ℂ) • ∑ c : Fin 3, ∑ a : Fin 3, (leviCivita b c a : ℂ) •
          (((1 / 2 : ℝ) : ℂ) • sigma l e.1 c * ((1 / 2 : ℝ) : ℂ) • sigma l (tip e) a)) η ζ =
        ∑ b : Fin 3, ∑ c : Fin 3, ∑ a : Fin 3,
          ((1 / 4 : ℝ) : ℂ) * (v b : ℂ) * (leviCivita b c a : ℂ) * (sigma l e.1 c * sigma l (tip e) a) η ζ := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hR : ∑ a : Fin 3, (∑ c : Fin 3, (((∑ b : Fin 3, leviCivita b a c * v b : ℝ) : ℂ) •
          (sigma l e.1 c * sigma l (tip e) a))) η ζ =
        ∑ a : Fin 3, ∑ c : Fin 3, ∑ b : Fin 3,
          (-(leviCivita b c a : ℂ)) * (v b : ℂ) * (sigma l e.1 c * sigma l (tip e) a) η ζ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [leviCivita_swap23 b a c, Complex.ofReal_mul, Complex.ofReal_neg]; ring
    rw [hL, hR]
    simp only [Fin.sum_univ_three]
    ring
  have hrod_sum : ∑ a : Fin 3, sigmaDot l e.1 (rodrigues v (fun d => if d = a then 1 else 0)) * sigma l (tip e) a =
      (Real.cos r : ℂ) • (∑ a : Fin 3, sigma l e.1 a * sigma l (tip e) a) +
      (((1 - Real.cos r) / r ^ 2 : ℝ) : ℂ) • (sigmaDot l e.1 v * sigmaDot l (tip e) v) +
      ((4 * (Real.sin r / r) : ℝ) : ℂ) • ∑ b : Fin 3, (v b : ℂ) • J_bond l e.1 (tip e) b := by
    rw [hJ_expand]
    ext η ζ
    have hLHS : (∑ a : Fin 3, sigmaDot l e.1 (rodrigues v (fun d => if d = a then 1 else 0)) * sigma l (tip e) a) η ζ =
        ∑ a : Fin 3, ∑ c : Fin 3,
          (rodrigues v (fun d => if d = a then 1 else 0) c : ℂ) * (sigma l e.1 c * sigma l (tip e) a) η ζ := by
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold sigmaDot
      rw [Finset.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    have hSV : (sigmaDot l e.1 v * sigmaDot l (tip e) v) η ζ =
        ∑ a : Fin 3, ∑ c : Fin 3, (v a : ℂ) * (v c : ℂ) * (sigma l e.1 c * sigma l (tip e) a) η ζ := by
      unfold sigmaDot
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Matrix.sum_apply]
      trans ∑ c : Fin 3, ∑ a : Fin 3, (v a : ℂ) * (v c : ℂ) * (sigma l e.1 c * sigma l (tip e) a) η ζ
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]; ring
      · exact Finset.sum_comm
    rw [hLHS, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hSV]
    have hJ2 : (∑ a : Fin 3, (∑ c : Fin 3, (((∑ b : Fin 3, leviCivita b a c * v b : ℝ) : ℂ) •
          (sigma l e.1 c * sigma l (tip e) a))) η ζ) =
        ∑ a : Fin 3, ∑ c : Fin 3,
          ((∑ b : Fin 3, leviCivita b a c * v b : ℝ) : ℂ) * (sigma l e.1 c * sigma l (tip e) a) η ζ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
    rw [hJ2]
    have hRHS_re : (Real.cos r : ℂ) * ∑ a : Fin 3, (sigma l e.1 a * sigma l (tip e) a) η ζ =
        ∑ a : Fin 3, ∑ c : Fin 3,
          ((Real.cos r * (if c = a then (1 : ℝ) else 0) : ℝ) : ℂ) * (sigma l e.1 c * sigma l (tip e) a) η ζ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hRHS_re]
    simp_rw [hrod_eval]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    push_cast; ring
  rw [hrod_sum]
  ext η ζ
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  have hr2 : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr)
  field_simp [hr2]
  ring

lemma trig_one_sub_cos_le {r : ℝ} (hr : 0 ≤ r) : 1 - Real.cos r ≤ r ^ 2 / 2 := by
  have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht => Real.sin_le ht
  have hf : MonotoneOn (fun t : ℝ => t ^ 2 / 2 - (1 - Real.cos t)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_pow 2).div_const 2 |>.sub (continuous_const.sub Real.continuous_cos)).continuousOn
    · exact (((differentiable_pow 2).div_const 2).sub (differentiable_const _ |>.sub Real.differentiable_cos)).differentiableOn
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt (fun t : ℝ => t ^ 2 / 2 - (1 - Real.cos t)) (x - Real.sin x) x := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
          convert this using 1; ring
        have h2 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (0 - (-Real.sin x)) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]
      linarith [hsin x hx0]
  have h0 := hf (Set.mem_Ici.mpr (le_refl 0)) hr hr
  simp at h0
  linarith

lemma trig_sub_sin_le {r : ℝ} (hr : 0 ≤ r) : r - Real.sin r ≤ r ^ 3 / 6 := by
  have hf : MonotoneOn (fun t : ℝ => t ^ 3 / 6 - (t - Real.sin t)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_pow 3).div_const 6 |>.sub (continuous_id.sub Real.continuous_sin)).continuousOn
    · exact (((differentiable_pow 3).div_const 6).sub (differentiable_id.sub Real.differentiable_sin)).differentiableOn
    · intro x hx
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hd : HasDerivAt (fun t : ℝ => t ^ 3 / 6 - (t - Real.sin t)) (x ^ 2 / 2 - (1 - Real.cos x)) x := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
          have := (hasDerivAt_pow 3 x).div_const (6 : ℝ)
          convert this using 1; ring
        have h2 : HasDerivAt (fun t : ℝ => t - Real.sin t) (1 - Real.cos x) x :=
          (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
        exact h1.sub h2
      rw [hd.deriv]
      linarith [trig_one_sub_cos_le hx0]
  have h0 := hf (Set.mem_Ici.mpr (le_refl 0)) hr hr
  simp at h0
  linarith

lemma opNorm_sum_J_bond_le (l : ℕ) {x y : X l} (hxy : x ≠ y) (v : Fin 3 → ℝ) :
    opNorm (∑ a : Fin 3, (v a : ℂ) • J_bond l x y a) ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ a : Fin 3, v a ^ 2) := by
  have hrew : ∑ a : Fin 3, (v a : ℂ) • J_bond l x y a =
      ((Complex.I / 4 : ℂ)) • ((sigmaDot l x v - sigmaDot l y v) * P_swap l x y) := by
    have h1 : ∀ a : Fin 3, (v a : ℂ) • J_bond l x y a =
        ((Complex.I / 4 : ℂ)) • (((v a : ℂ) • sigma l x a - (v a : ℂ) • sigma l y a) * P_swap l x y) := fun a => by
      rw [J_bond_eq_swap l hxy a]
      unfold spinOp
      ext η ζ
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul]
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      push_cast; ring
    calc ∑ a : Fin 3, (v a : ℂ) • J_bond l x y a
        = ∑ a : Fin 3, ((Complex.I / 4 : ℂ)) • (((v a : ℂ) • sigma l x a - (v a : ℂ) • sigma l y a) * P_swap l x y) :=
            Finset.sum_congr rfl fun a _ => h1 a
      _ = ((Complex.I / 4 : ℂ)) • ∑ a : Fin 3, (((v a : ℂ) • sigma l x a - (v a : ℂ) • sigma l y a) * P_swap l x y) :=
            (Finset.smul_sum).symm
      _ = ((Complex.I / 4 : ℂ)) • ((∑ a : Fin 3, ((v a : ℂ) • sigma l x a - (v a : ℂ) • sigma l y a)) * P_swap l x y) := by
            rw [← Finset.sum_mul]
      _ = ((Complex.I / 4 : ℂ)) • ((sigmaDot l x v - sigmaDot l y v) * P_swap l x y) := by
            rw [Finset.sum_sub_distrib]; rfl
  rw [hrew, opNorm_smul]
  have hI4 : ‖(Complex.I / 4 : ℂ)‖ = 1 / 4 := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  have hP : opNorm (P_swap l x y) ≤ 1 := by
    rw [P_swap, show (P_perm (Equiv.swap x y) : Mat l) = P_perm (Equiv.swap x y) * 1 by rw [Matrix.mul_one],
      opNorm_unitary_mul_left _ _ (P_perm_unitary (Equiv.swap x y))]
    exact opNorm_one_le
  have hsub : opNorm (sigmaDot l x v - sigmaDot l y v) ≤ 2 * Real.sqrt (∑ a : Fin 3, v a ^ 2) := by
    have h1 := opNorm_sub_le (sigmaDot l x v) (sigmaDot l y v)
    linarith [sigmaDot_opNorm_le l x v, sigmaDot_opNorm_le l y v]
  rw [hI4]
  calc (1 / 4 : ℝ) * opNorm ((sigmaDot l x v - sigmaDot l y v) * P_swap l x y)
      ≤ (1 / 4 : ℝ) * (opNorm (sigmaDot l x v - sigmaDot l y v) * opNorm (P_swap l x y)) :=
        mul_le_mul_of_nonneg_left (opNorm_mul_le _ _) (by norm_num)
    _ ≤ (1 / 4 : ℝ) * ((2 * Real.sqrt (∑ a : Fin 3, v a ^ 2)) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hsub hP (opNorm_nonneg _) (by positivity)) (by norm_num)
    _ = (1 / 2 : ℝ) * Real.sqrt (∑ a : Fin 3, v a ^ 2) := by ring

lemma onb_frame_sum_outer {n u : Fin 3 → ℝ}
    (hn : ∑ a : Fin 3, n a ^ 2 = 1) (hu : ∑ a : Fin 3, u a ^ 2 = 1)
    (hnu : ∑ a : Fin 3, u a * n a = 0) :
    let w : Fin 3 → ℝ := fun c => ∑ i : Fin 3, ∑ j : Fin 3, leviCivita i j c * n i * u j
    (∑ a : Fin 3, w a ^ 2 = 1) ∧
    (∑ a : Fin 3, w a * n a = 0) ∧
    (∀ a b : Fin 3, n a * n b + u a * u b + w a * w b = if a = b then 1 else 0) := by
  intro w
  have hw0 : w 0 = n 1 * u 2 - n 2 * u 1 := by simp [w, Fin.sum_univ_three, leviCivita]; ring
  have hw1 : w 1 = n 2 * u 0 - n 0 * u 2 := by simp [w, Fin.sum_univ_three, leviCivita]; ring
  have hw2_c : w 2 = n 0 * u 1 - n 1 * u 0 := by simp [w, Fin.sum_univ_three, leviCivita]; ring
  have hw2 : ∑ a : Fin 3, w a ^ 2 = 1 := by
    simp only [Fin.sum_univ_three] at hn hu hnu ⊢
    rw [hw0, hw1, hw2_c]
    nlinarith only [hn, hu, hnu]
  have hwn : ∑ a : Fin 3, w a * n a = 0 := by
    simp only [Fin.sum_univ_three]; rw [hw0, hw1, hw2_c]; ring
  have hwu : ∑ a : Fin 3, w a * u a = 0 := by
    simp only [Fin.sum_univ_three]; rw [hw0, hw1, hw2_c]; ring
  refine ⟨hw2, hwn, ?_⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    match i with
    | 0 => n j
    | 1 => u j
    | 2 => w j
  have hMMt : M * Mᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M, Matrix.of_apply,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp only [Fin.sum_univ_three] at hn hu hnu hw2 hwn hwu ⊢ <;>
      dsimp <;> linarith
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det hMMt
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    norm_num at h1
  have hinv : Mᵀ = M⁻¹ := by
    rw [← Matrix.mul_one M⁻¹, ← hMMt, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  have hMtM : Mᵀ * M = 1 := by
    rw [hinv, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)]
  intro a b
  have hab := congr_fun (congr_fun hMtM a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, M, Matrix.of_apply,
    Fin.sum_univ_three] at hab
  exact hab


end TwistVar

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
