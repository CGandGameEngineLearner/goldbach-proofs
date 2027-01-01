import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackEnergy

noncomputable section
namespace FTOD.Pack
open Set
open scoped Classical Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Right derivatives suffice, including at the finitely many switching times. -/
structure Evolution (T : ℝ) (A F B : ℝ → Mat n) : Prop where
  fc : ContinuousOn F (Icc 0 T)
  bc : ContinuousOn B (Icc 0 T)
  fd : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (A t * F t) (Ici t) t
  bd : ∀ t ∈ Ico 0 T, HasDerivWithinAt B (-(B t * A t)) (Ici t) t
  inv : ∀ t ∈ Icc 0 T, F t * B t = 1

namespace Evolution
variable {T : ℝ} {A L F P B V : ℝ → Mat n}

theorem inv' (e : Evolution T A F B) (t : ℝ) (ht : t ∈ Icc 0 T) : B t * F t = 1 :=
  mul_eq_one_comm.mp (e.inv _ ht)

theorem relative (e : Evolution T A F B) (v : Evolution T L V P) :
    Evolution T (fun t => P t * (A t - L t) * V t) (P * F) (B * V) := by
  refine ⟨v.bc.mul e.fc,e.bc.mul v.fc,?_,?_,?_⟩
  · intro t ht
    have hh := (v.bd t ht).mul (e.fd t ht)
    rw [Pi.mul_apply,← mul_assoc _ (P t),mul_assoc _ (V t),v.inv t (Ico_subset_Icc_self ht)]
    rw [mul_one,mul_sub,sub_mul,← neg_add_eq_sub]
    simpa only [mul_assoc,neg_mul] using hh
  · intro t ht
    have hh := (e.bd t ht).mul (v.fd t ht)
    rw [Pi.mul_apply,← mul_assoc _ _ (V t),← mul_assoc _ _ (A t-L t),
      mul_assoc (B t) (V t),v.inv t (Ico_subset_Icc_self ht),mul_one,mul_sub,sub_mul,
      neg_sub,← neg_add_eq_sub]
    simpa only [mul_assoc,neg_mul,add_comm] using hh
  · intro t ht
    rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,mul_assoc (P t),e.inv t ht,mul_one,v.inv' t ht]

private theorem norm_one_bound : ‖(1 : Mat n)‖ ≤ 1 := by
  cases isEmpty_or_nonempty n with
  | inl h => rw [show (1:Mat n) = 0 from Subsingleton.elim _ _,norm_zero]; exact zero_le_one
  | inr h => rw [norm_one]

private theorem norm_bound {Z Z' : ℝ → Mat n} (ht : 0 ≤ T) (hc : ContinuousOn Z (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt Z (Z' t) (Ici t) t)
    (hz : Z 0 = 1) {K : ℝ} (hK : ∀ t ∈ Ico 0 T, ‖Z' t‖ ≤ K * ‖Z t‖) :
    ‖Z T‖ ≤ Real.exp (K*T) := by
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (show ‖Z 0‖ ≤ 1 by rw [hz]; exact norm_one_bound)
    (fun t h => (hK t h).trans_eq (add_zero _).symm) T (right_mem_Icc.mpr ht)
  rwa [gronwallBound_ε0,sub_zero,one_mul] at hh

theorem growth (e : Evolution T A F B) (ht : 0 ≤ T)
    {K : ℝ} (hK : ∀ t ∈ Ico 0 T, ‖A t‖ ≤ K) :
    ‖F T * B 0‖ ≤ Real.exp (K*T) ∧ ‖F 0 * B T‖ ≤ Real.exp (K*T) := by
  constructor
  · refine norm_bound (Z := fun t => F t * B 0) ht
      (e.fc.mul continuousOn_const) (fun t h => (e.fd t h).mul_const _)
      (e.inv 0 (left_mem_Icc.mpr ht)) ?_
    intro t h
    rw [mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK t h) (norm_nonneg _))
  · refine norm_bound (Z := fun t => F 0 * B t) ht
      (continuousOn_const.mul e.bc) (fun t h => (e.bd t h).const_mul _)
      (e.inv 0 (left_mem_Icc.mpr ht)) ?_
    intro t h
    rw [mul_neg,norm_neg,← mul_assoc]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hK t h)
      (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- The error acts at the terminal end. No estimate of the norm of a product
over all active blocks is needed. -/
theorem splice (e : Evolution T A F B) (v : Evolution T L V P)
    (ht : 0 ≤ T) (hf : F 0 = 1) (hp : P T = 1)
    {K : ℝ} (hk : ∀ t ∈ Ico 0 T, ‖P t * (A t-L t) * V t‖ ≤ K) :
    ∃ M N : Mat n, F T = M * P 0 ∧ P 0 = N * F T ∧
      ‖M‖ ≤ Real.exp (K*T) ∧ ‖N‖ ≤ Real.exp (K*T) := by
  have hb : B 0 = 1 := by simpa only [hf,one_mul] using e.inv 0 (left_mem_Icc.mpr ht)
  have hv : V T = 1 := by simpa only [hp,mul_one] using v.inv T (right_mem_Icc.mpr ht)
  have hh := (e.relative v).growth ht hk
  simp only [Pi.mul_apply,hp,hb,hv,hf,one_mul,mul_one] at hh
  refine ⟨F T*V 0,P 0*B T,?_,?_,hh⟩
  · rw [mul_assoc,v.inv 0 (left_mem_Icc.mpr ht),mul_one]
  · rw [mul_assoc,e.inv' T (right_mem_Icc.mpr ht),mul_one]

theorem product (e : Evolution T A F B) (v : Evolution T L V P)
    (hf : ∀ t ∈ Ico 0 T, Commute (F t) (L t))
    (hp : ∀ t ∈ Ico 0 T, Commute (B t) (L t)) :
    Evolution T (A+L) (F*V) (P*B) := by
  refine ⟨e.fc.mul v.fc,v.bc.mul e.bc,?_,?_,?_⟩
  · intro t ht
    rw [Pi.add_apply,Pi.mul_apply,add_mul,← mul_assoc (L t),(hf t ht).eq.symm,
      mul_assoc (F t),← mul_assoc (A t)]
    exact (e.fd t ht).mul (v.fd t ht)
  · intro t ht
    have hd := (v.bd t ht).mul (e.bd t ht)
    rw [Pi.add_apply,Pi.mul_apply,mul_add,mul_assoc (P t) (B t) (L t),(hp t ht).eq,
      neg_add_rev,mul_assoc]
    simpa only [mul_assoc,mul_neg,neg_mul] using hd
  · intro t ht
    rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,mul_assoc (F t),v.inv t ht,mul_one,e.inv t ht]

theorem trivial (T : ℝ) : Evolution T (fun _ => 0) (fun _ => (1:Mat n)) (fun _ => 1) := by
  refine ⟨continuousOn_const,continuousOn_const,?_,?_,fun _ _ => one_mul _⟩
  · intro t _
    rw [zero_mul]
    exact hasDerivWithinAt_const _ _ _
  · intro t _
    rw [mul_zero,neg_zero]
    exact hasDerivWithinAt_const _ _ _

end Evolution
end FTOD.Pack

end

noncomputable section
namespace FTOD.Pack
open Finset
open scoped Classical Matrix.Norms.L2Operator

variable {J n : Type} [DecidableEq J] [Fintype n] [DecidableEq n]

def linear (L : List J) (P : J → ℝ → Mat n) (t : ℝ) :=
  (L.map (fun i => P i t)).prod

def aggregate (S : Finset J) (A : J → ℝ → Mat n) (t : ℝ) :=
  ∑ i ∈ S, A i t

omit [DecidableEq J] in
theorem linear_cons (L : List J) (x : J) (P : J → ℝ → Mat n) :
    linear (x::L) P = P x * linear L P := by
  funext t
  rw [linear,List.map_cons,List.prod_cons]
  rfl

omit [DecidableEq J] in
theorem linear_reverse (L : List J) (x : J) (P : J → ℝ → Mat n) :
    linear (x::L).reverse P = linear L.reverse P * P x := by
  funext t
  simp [linear]

omit [DecidableEq J] in
theorem linear_commute (L : List J) (P : J → ℝ → Mat n) (t : ℝ) (Y : Mat n)
    (h : ∀ i ∈ L, Commute Y (P i t)) : Commute Y (linear L P t) := by
  refine Commute.list_prod_right _ _ ?_
  intro X hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact h _ hi

/-- V and P are local evolutions starting at the terminal time. Only
same-time commutation on distinct active supports is required. -/
structure Local (S : Finset J) (T : ℝ) (A V P : J → ℝ → Mat n) : Prop where
  path : ∀ i ∈ S, Evolution T (A i) (V i) (P i)
  terminal : ∀ i ∈ S, P i T = 1
  small : ∀ i ∈ S, ∀ t ∈ Set.Ico 0 T, ‖P i t‖ * ‖V i t‖ ≤ Real.exp 1
  pp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t ∈ Set.Ico 0 T, Commute (P i t) (P j t)
  pv : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t ∈ Set.Ico 0 T, Commute (P i t) (V j t)
  pa : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t ∈ Set.Ico 0 T, Commute (P i t) (A j t)
  va : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t ∈ Set.Ico 0 T, Commute (V i t) (A j t)

namespace Local
variable {S : Finset J} {T : ℝ} {A V P : J → ℝ → Mat n}

theorem stack (c : Local S T A V P) {L : List J} (hl : L.Nodup) (hs : ∀ i ∈ L, i ∈ S) :
    Evolution T (aggregate L.toFinset A) (linear L.reverse V) (linear L P) := by
  induction L with
  | nil =>
    unfold aggregate linear
    simp only [List.toFinset_nil,sum_empty,List.reverse_nil,List.map_nil,List.prod_nil]
    exact Evolution.trivial T
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hl
    have hi := hs x List.mem_cons_self
    have hj (i : J) (h : i ∈ L) := hs i (List.mem_cons_of_mem _ h)
    have hn (i : J) (h : i ∈ L) : i ≠ x := fun e => hx (e ▸ h)
    have hh := (ih hL hj).product (c.path x hi)
      (fun t ht => (linear_commute L.reverse V t (A x t) (fun i h =>
        (c.va i (hj i (List.mem_reverse.mp h)) x hi (hn i (List.mem_reverse.mp h)) t ht).symm)).symm)
      (fun t ht => (linear_commute L P t (A x t) (fun i h =>
        (c.pa i (hj i h) x hi (hn i h) t ht).symm)).symm)
    have he : aggregate (x::L).toFinset A = aggregate L.toFinset A + A x := by
      funext t
      rw [aggregate,List.toFinset_cons,sum_insert (by simpa using hx),add_comm]
      rfl
    rw [he,linear_cons,linear_reverse]
    exact hh

omit [DecidableEq J] in
theorem finish (c : Local S T A V P) {L : List J} (hs : ∀ i ∈ L, i ∈ S) :
    linear L P T = 1 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [linear_cons,Pi.mul_apply,c.terminal x (hs _ List.mem_cons_self),one_mul]
    exact ih (fun i h => hs _ (List.mem_cons_of_mem _ h))

/-- For an operator meeting at most the blocks named in D, conjugation is
charged only for those blocks, even when the active volume tends to infinity. -/
theorem support (c : Local S T A V P) {L : List J} (hl : L.Nodup) (hs : ∀ i ∈ L, i ∈ S)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (X : Mat n) (D : Finset J)
    (hd : ∀ i ∈ L, i ∉ D → Commute (P i t) X) :
    ‖linear L P t * X * linear L.reverse V t‖ ≤ Real.exp D.card * ‖X‖ := by
  induction L generalizing D with
  | nil =>
    change ‖(1:Mat n)*X*1‖ ≤ _
    rw [one_mul,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  | cons x L ih =>
    obtain ⟨hx,hL⟩ := List.nodup_cons.mp hl
    have hi := hs x List.mem_cons_self
    have hj (i : J) (h : i ∈ L) := hs i (List.mem_cons_of_mem _ h)
    have hn (i : J) (h : i ∈ L) : x ≠ i := fun e => hx (e.symm ▸ h)
    rw [linear_cons,linear_reverse,Pi.mul_apply,Pi.mul_apply]
    let Y := linear L P t * X * linear L.reverse V t
    rw [show P x t * linear L P t * X * (linear L.reverse V t * V x t) =
      P x t * Y * V x t by simp only [Y,mul_assoc]]
    by_cases he : x ∈ D
    · have hh : ‖Y‖ ≤ Real.exp (D.erase x).card * ‖X‖ := by
        refine ih hL hj (D.erase x) ?_
        intro i h hh
        exact hd i (List.mem_cons_of_mem _ h)
          (fun hh' => hh (mem_erase.mpr ⟨(hn i h).symm,hh'⟩))
      calc
        _ ≤ ‖P x t‖ * ‖Y‖ * ‖V x t‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = (‖P x t‖ * ‖V x t‖) * ‖Y‖ := mul_right_comm _ _ _
        _ ≤ Real.exp 1 * (Real.exp (D.erase x).card * ‖X‖) :=
          mul_le_mul (c.small x hi t ht) hh (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by
          rw [← mul_assoc,← Real.exp_add,add_comm,← Nat.cast_succ,Nat.succ_eq_add_one,card_erase_add_one he]
    · have h1 := linear_commute L P t (P x t)
        (fun i h => c.pp x hi i (hj _ h) (hn i h) t ht)
      have h2 := linear_commute L.reverse V t (P x t) (fun i h =>
        c.pv x hi i (hj _ (List.mem_reverse.mp h)) (hn i (List.mem_reverse.mp h)) t ht)
      have h3 : Commute (P x t) Y := (h1.mul_right (hd _ List.mem_cons_self he)).mul_right h2
      rw [h3.eq,mul_assoc,(c.path x hi).inv' t (Set.Ico_subset_Icc_self ht),mul_one]
      exact ih hL hj D (fun i h => hd i (List.mem_cons_of_mem _ h))

end Local
end FTOD.Pack

end
