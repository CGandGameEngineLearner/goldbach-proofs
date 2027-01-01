import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackLocal
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PatchSupport
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackTransfer

noncomputable section
namespace FTOD.Pack
open Finset Patch
open scoped Classical Matrix.Norms.L2Operator

variable {J : Type} {l : ℕ}

def affected (I : Finset J) (D : J → Finset (X l)) (S : Finset (X l)) :=
  I.filter fun i => ¬ Disjoint (D i) S

theorem affected_card {I : Finset J} {D : J → Finset (X l)}
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j)) (S : Finset (X l)) :
    (affected I D S).card ≤ S.card := by
  have ht : ∀ i ∈ affected I D S, ∃ x ∈ D i, x ∈ S :=
    fun i hi => Finset.not_disjoint_iff.mp (mem_filter.mp hi).2
  choose! f hf hg using ht
  apply card_le_card_of_injOn f
  · exact fun i hi => hg i hi
  · intro i hi j hj he
    by_contra hne
    exact disjoint_left.mp (hd _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 hne)
      (hf i hi) (he.symm ▸ hf j hj)

namespace Local
variable [DecidableEq J] {I : Finset J} {T : ℝ} {A V P : J → ℝ → M l}
  {D : J → Finset (X l)}

theorem supported (c : Local I T A V P)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    (hp : ∀ i ∈ I, Supported (D i) (P i t))
    {L : List J} (hl : L.Nodup) (hs : ∀ i ∈ L, i ∈ I)
    (S : Finset (X l)) (Y : M l) (hy : Supported S Y) :
    ‖linear L P t * Y * linear L.reverse V t‖ ≤ Real.exp (S.card:ℝ) * ‖Y‖ := by
  refine le_trans (c.support hl hs ht Y (affected I D S) ?_)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (Nat.cast_le.mpr (affected_card hd S))) (norm_nonneg _))
  intro i hi hn
  exact (hp i (hs i hi)).commute hy
    (Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hs i hi,h⟩))

theorem supported_list (c : Local I T A V P)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (D j))
    {t : ℝ} (ht : t ∈ Set.Ico 0 T)
    (hp : ∀ i ∈ I, Supported (D i) (P i t))
    (S : Finset (X l)) (Y : M l) (hy : Supported S Y) :
    ‖linear I.toList P t * Y * linear I.toList.reverse V t‖ ≤ Real.exp (S.card:ℝ) * ‖Y‖ :=
  c.supported hd ht hp I.nodup_toList (fun _ hi => mem_toList.mp hi) S Y hy

end Local
end FTOD.Pack

end

noncomputable section
namespace FTOD.Pack
open Finset
open scoped Classical Matrix.Norms.L2Operator

variable {J n Ω : Type} [DecidableEq J] [Fintype n] [DecidableEq n]

namespace Local
variable {S : Finset J} {T : ℝ} {L V P : J → ℝ → Mat n}

theorem splice (c : Local S T L V P) {A : J → ℝ → Mat n} {F B : ℝ → Mat n} {v : ℝ}
    (e : Evolution T (aggregate S A) F B) (ht : 0 ≤ T) (ht' : T ≤ 1) (hf : F 0 = 1)
    (hv : 0 ≤ v)
    (h : ∀ t ∈ Set.Ico 0 T, ∀ i ∈ S,
      ‖linear S.toList P t * (A i t - L i t) * linear S.toList.reverse V t‖ ≤ v) :
    ∃ M N : Mat n, F T = M * linear S.toList P 0 ∧ linear S.toList P 0 = N * F T ∧
      ‖M‖ ≤ Real.exp (S.card * v) ∧ ‖N‖ ≤ Real.exp (S.card * v) := by
  have hh := c.stack S.nodup_toList (fun _ hj => mem_toList.mp hj)
  rw [toList_toFinset] at hh
  have hc (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
      ‖linear S.toList P t * (aggregate S A t - aggregate S L t) *
         linear S.toList.reverse V t‖ ≤ S.card * v := by
    rw [aggregate,aggregate,← sum_sub_distrib,mul_sum,sum_mul]
    exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (h t ht)).trans_eq
      (nsmul_eq_mul _ _))
  obtain ⟨M,N,hm,hn,h1,h2⟩ := e.splice hh ht hf
    (c.finish (fun _ hj => mem_toList.mp hj)) hc
  have hu := Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) hv) ht')
  exact ⟨M,N,hm,hn,h1.trans hu,h2.trans hu⟩

end Local

/-- Individual local trajectories are solved backwards from the end of the
pulse, while the physical trajectory starts at zero time. -/
structure Schedule (S : Finset J) (U : Mat n) (D : J → Mat n) (v : ℝ) where
  T : ℝ
  time : 0 ≤ T
  short : T ≤ 1
  A : J → ℝ → Mat n
  L : J → ℝ → Mat n
  V : J → ℝ → Mat n
  P : J → ℝ → Mat n
  F : ℝ → Mat n
  B : ℝ → Mat n
  boxes : Local S T L V P
  trajectory : Evolution T (aggregate S A) F B
  initial : F 0 = 1
  finish : F T = U
  target : ∀ i ∈ S, P i 0 = 1 + D i
  residual : ∀ t ∈ Set.Ico 0 T, ∀ i ∈ S,
    ‖linear S.toList P t * (A i t - L i t) * linear S.toList.reverse V t‖ ≤ v

namespace Network
variable [Fintype Ω] (b : Network J Ω n)

def Planned : Prop :=
  ∀ S, b.graph.Independent S → ∀ σ, Nonempty
    (Schedule S (b.actual S σ) (fun i => b.D i (σ i)) b.v)

theorem planned_compare (h : b.Planned) (hv : 0 ≤ b.v) (S : Finset J)
    (hs : b.graph.Independent S) (σ : J → Ω) :
    ∃ M N : Mat n, b.actual S σ = M * factors b.D S.toList σ ∧
      factors b.D S.toList σ = N * b.actual S σ ∧
      ‖M‖ ≤ Real.exp (S.card * b.v) ∧ ‖N‖ ≤ Real.exp (S.card * b.v) := by
  obtain ⟨z⟩ := h S hs σ
  have hh := z.boxes.splice z.trajectory z.time z.short z.initial hv z.residual
  have he : linear S.toList z.P 0 = factors b.D S.toList σ := by
    unfold linear factors
    exact congrArg List.prod (List.map_congr_left (fun i hi => z.target i (mem_toList.mp hi)))
  rwa [z.finish,he] at hh

end Network
end FTOD.Pack

end
