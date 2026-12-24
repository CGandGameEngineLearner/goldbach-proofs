import Mathlib
import Conjectures.CaccettaHaggkvist.WeightedHarmonicAndHighGirthOrderBound
import Conjectures.CaccettaHaggkvist.TargetOutdegreeSevenWindow.Layers

/- A two-level cut. Inspired by the strip repair of Mingchang Liu,
   An additive-four bound for directed girth, section 3.
   We only use the existing 17/20 weighted order estimate. A binary
   potential suffices to charge the shortcuts, and only the two outer
   levels of the ball need extra weight. -/
open Finset Shen
open scoped Classical
noncomputable section
namespace TwoLevel
variable {V : Type} {R : V → Finset V} {L j m : ℕ} {x y : V}

def rel (R : V → Finset V) (C : Finset V) (v u : V) : Prop :=
  u ∈ R v ∨ (v ∉ C ∧ u ∈ C ∧ ∃ w ∈ R v, u ∈ R w)

def pot (C : Finset V) (v : V) : ℕ := if v ∈ C then 0 else 1

lemma lift (C : Finset V) (h : Girth.Walk (rel R C) m x y) :
    ∃ k, m ≤ k ∧ 2*k + pot C y ≤ 3*m + pot C x ∧ Walk R k x y := by
  obtain ⟨f,hx,hy,hw⟩ := h
  subst x y
  induction m with
  | zero => exact ⟨0,le_rfl,by omega,Shen.zero _⟩
  | succ m ih =>
    obtain ⟨k,hk,b,w⟩ := ih (fun i hi => hw i (by omega))
    rcases hw m (by omega) with e|⟨a,c,u,d,g⟩
    · exact ⟨k+1,by omega,by unfold pot at *; split_ifs at * <;> omega,w.join (edge e)⟩
    · refine ⟨k+2,by omega,?_,w.join ((edge d).join (edge g))⟩
      have t : pot C (f m) = 1 := by simp [pot,a]
      have t' : pot C (f (m+1)) = 0 := by simp [pot,c]
      omega

def wt (U : Finset V) (t : ℝ) (v : V) := 1 + if v ∈ U then t else 0

lemma lower (U C B : Finset V) (t : ℝ) (ht : 0 ≤ t) (v : V)
    {D : Finset V} (db : D ⊆ B) (dr : ∀ u ∈ D, rel R C v u) :
    (D.card : ℝ) + ((D ∩ U).card : ℝ) * t ≤ Girth.mass (rel R C) B (wt U t) v := by
  have sub : D ⊆ B.filter (rel R C v) := fun u hu => mem_filter.mpr ⟨db hu,dr u hu⟩
  have q : D.filter (fun u => u ∈ U) = D ∩ U := by ext; simp
  have e : ∑ u ∈ D, wt U t u = (D.card : ℝ) + ((D ∩ U).card : ℝ) * t := by
    simp only [wt,sum_add_distrib,← sum_filter,q,sum_const,nsmul_eq_mul,mul_one]
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg sub (by
    intro a _ _
    unfold wt
    split <;> linarith)

lemma repair (C B D Y : Finset V) (t a r : ℝ) (ht : 0 ≤ t)
    (ha : (r-a)*t = r) (yr : (Y.card : ℝ) ≤ a)
    (deg : ∀ v, r ≤ ((R v).card : ℝ))
    (inside : ∀ v ∈ C, R v ⊆ B) (deep : ∀ v ∈ D, R v ⊆ C)
    (sub : C ⊆ B) (thin : ∀ v ∈ B, R v ⊆ B ∪ Y) :
    ∀ v ∈ B, r ≤ Girth.mass (rel R C) B (wt (B \ D) t) v := by
  intro v hv
  have easy (u : V) (su : R u ⊆ B) (ok : ∀ z ∈ R u, rel R C v z) :
      r ≤ Girth.mass (rel R C) B (wt (B \ D) t) v := by
    refine le_trans (deg u) (le_trans ?_ (lower _ C B t ht v su ok))
    exact le_add_of_nonneg_right (by positivity)
  by_cases vc : v ∈ C
  · exact easy v (inside v vc) (fun _ h => Or.inl h)
  by_cases jump : ∃ w ∈ R v, w ∈ D
  · obtain ⟨w,wv,wd⟩ := jump
    exact easy w ((deep w wd).trans sub) (fun u hu => Or.inr ⟨vc,deep w wd hu,w,wv,hu⟩)
  let Z := R v ∩ B
  have zz : Z ⊆ B \ D := by
    intro u hu
    exact mem_sdiff.mpr ⟨(mem_inter.mp hu).2,fun h => jump ⟨u,(mem_inter.mp hu).1,h⟩⟩
  have co : R v ⊆ Z ∪ Y := by
    intro u hu
    exact mem_union.mpr ((mem_union.mp (thin v hv hu)).imp_left (fun ub => mem_inter.mpr ⟨hu,ub⟩))
  have lim : ((R v).card : ℝ) ≤ Z.card + (Y.card : ℝ) := by
    exact_mod_cast (card_le_card co).trans (card_union_le _ _)
  have low : r-a ≤ (Z.card : ℝ) := by linarith [deg v]
  have l := lower (B \ D) C B t ht v (show Z ⊆ B from inter_subset_right)
    (R:=R) (fun u hu => Or.inl (mem_inter.mp hu).1)
  rw [inter_eq_left.mpr zz] at l
  linarith [mul_le_mul_of_nonneg_right low ht,show (0:ℝ) ≤ Z.card by positivity]


variable [Fintype V]

lemma large (h : Nice univ R L) (l : 73 ≤ L) (C B U : Finset V) (bn : B.Nonempty)
    (r : ℝ) (hr : 1 ≤ r)
    (hb : (B.card:ℝ) ≤ 1 + L / (2:ℝ) * r)
    (hu : (U.card:ℝ) ≤ 3*r)
    (out : ∀ v ∈ B, r ≤ Girth.mass (rel R C) B (wt U (L/70)) v) : False := by
  let m := 2*L/3+1
  have ml : 32 ≤ m := by unfold m; omega
  have free : Girth.Free (rel R C) m := by
    intro x n hn nm w
    obtain ⟨k,nk,hk,p⟩ := lift C w
    unfold m at nm
    exact h.2.2.2 x (mem_univ _) k (by omega) (by omega) p
  have ir : ∀ v, ¬ rel R C v v :=
    fun v e => free v 1 (by decide) (by omega) (Girth.edge e)
  have pos : ∀ v ∈ B, 0 < wt U ((L:ℝ)/70) v := by
    intro v _
    unfold wt
    split <;> positivity
  have est := Girth.order ir free (Or.inr (Or.inr (by omega))) bn pos r (by linarith) out
  rw [Girth.table_large ml] at est
  have sumwt : ∑ v ∈ B, wt U ((L:ℝ)/70) v =
      (B.card:ℝ) + ((B ∩ U).card:ℝ) * ((L:ℝ)/70) := by
    have eq : B.filter (fun v => v ∈ U) = B ∩ U := by ext; simp
    simp only [wt,sum_add_distrib,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]
  rw [sumwt] at est
  have ub : ((B ∩ U).card:ℝ) ≤ 3*r := le_trans
    (Nat.cast_le.mpr (card_le_card (show B ∩ U ⊆ U from inter_subset_right))) hu
  have ml' : 2*(L:ℝ) ≤ 3*m := by exact_mod_cast (show 2*L ≤ 3*m by unfold m; omega)
  have l' : (73:ℝ) ≤ L := by exact_mod_cast l
  have rr : 0 ≤ r := by linarith
  linarith [mul_le_mul_of_nonneg_right ml' rr,
    mul_le_mul_of_nonneg_right ub (show 0 ≤ (L:ℝ) by positivity),
    mul_le_mul_of_nonneg_right l' rr]


lemma grow (h : Nice univ R L) (l : 73 ≤ L) (x : V)
    (r a : ℝ) (hr : 1 ≤ r) (ha : a ≤ r) (scale : (r-a)*((L:ℝ)/70) = r)
    (deg : ∀ v, r ≤ ((R v).card : ℝ))
    (j : ℕ) (limit : 2*j ≤ L) :
    1 + (j:ℝ)*a ≤ ((ball univ R x j).card:ℝ) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero =>
      rw [(headBall h (mem_univ x) (by omega)).1]
      simp
    | succ j =>
      let B := ball univ R x j
      let C := B.filter (fun v => R v ⊆ B)
      let D := B.filter (fun v => R v ⊆ C)
      let Y := shell univ R x j
      have bn : B.Nonempty := ⟨x,ballX _ (mem_univ _) _⟩
      have old : 1 + (j:ℝ)*a ≤ (B.card:ℝ) := ih j (by omega) (by omega)
      have step : ((ball univ R x (j+1)).card:ℝ) = (Y.card:ℝ) + B.card := by
        rw [numShell,Nat.cast_add]
      by_contra! bad
      push_cast at bad
      have yr : (Y.card:ℝ) ≤ a := by linarith
      have thin : ∀ v ∈ B, R v ⊆ B ∪ Y := by
        intro v hv u hu
        by_cases ub : u ∈ B
        · exact mem_union_left _ ub
        exact mem_union_right _ (mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.step hu⟩,ub⟩)
      have out := repair C B D Y ((L:ℝ)/70) a r (by positivity) scale yr deg
        (fun _ hv => (mem_filter.mp hv).2) (fun _ hv => (mem_filter.mp hv).2)
        (filter_subset _ _) thin
      have cap : (B.card:ℝ) ≤ 1+((j:ℝ)+1)*a := by
        linarith [show (0:ℝ) ≤ Y.card by positivity]
      have jle : 2*((j:ℝ)+1) ≤ L := by exact_mod_cast limit
      have bound : (B.card:ℝ) ≤ 1+(L:ℝ)/2*r := by
        linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (j:ℝ)+1 by positivity),
          mul_le_mul_of_nonneg_right jle (show 0 ≤ r by linarith)]
      apply large h l C B (B \ D) bn r hr bound _ out
      have dsub : D ⊆ B := filter_subset _ _
      rw [card_sdiff_of_subset dsub,Nat.cast_sub (card_le_card dsub)]
      by_cases small : j < 2
      · have k : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
        linarith [show (0:ℝ) ≤ D.card by positivity,
          mul_le_mul_of_nonneg_left ha (show 0 ≤ (j:ℝ)+1 by positivity),
          mul_le_mul_of_nonneg_right k (show 0 ≤ r by linarith)]
      have up : ball univ R x (j-2) ⊆ D := by
        intro v hv
        refine mem_filter.mpr ⟨ballUp _ _ _ (by omega : j-2 ≤ j) hv,?_⟩
        intro u hu
        have eu := (mem_filter.mp hv).2.step hu
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eu.inc (by omega)⟩,?_⟩
        intro w hw
        exact mem_filter.mpr ⟨mem_univ _,(eu.step hw).inc (by omega)⟩
      have below : 1 + ((j-2:ℕ):ℝ)*a ≤ D.card :=
        (ih (j-2) (by omega) (by omega)).trans (Nat.cast_le.mpr (card_le_card up))
      rw [Nat.cast_sub (by omega : 2 ≤ j),Nat.cast_ofNat] at below
      linarith


lemma size [Nonempty V] (h : Nice univ R L) (l : 73 ≤ L) (r : ℝ)
    (hr : 1 ≤ r) (deg : ∀ v, r ≤ ((R v).card : ℝ)) :
    1 + ((L:ℝ)-71)*r ≤ Fintype.card V := by
  let a := r - 70*r/(L:ℝ)
  have lp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have rp : 0 < r := by linarith
  have ha : a ≤ r := sub_le_self _ (by positivity)
  have scale : (r-a)*((L:ℝ)/70) = r := by
    unfold a
    field_simp
    ring
  let k := L / 2
  have kk : 2*k ≤ L := by dsimp [k]; omega
  have low := sum_le_sum (s := univ) (fun v _ => grow h l v r a hr ha scale deg k kk)
  rw [sum_const,nsmul_eq_mul,card_univ] at low
  have top := sum_le_sum (s := (univ : Finset V)) (fun v hv =>
    cross (p:=k) (q:=k) h hv (by omega))
  rw [sum_add_distrib,← sums,sum_const,Nat.nsmul_eq_mul,card_univ] at top
  have high : (∑ v : V, ((ball univ R v k).card:ℝ)) +
      (∑ v : V, ((ball univ R v k).card:ℝ)) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) + 1) := by exact_mod_cast top
  have tt : 2 * (1+(k:ℝ)*a) ≤ (Fintype.card V:ℝ) + 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card V by exact_mod_cast Fintype.card_pos)
    linarith
  have eq : (L:ℝ) ≤ 2*k + 1 := by exact_mod_cast (show L ≤ 2*k + 1 by unfold k;omega)
  have an : 0 ≤ a := by
    unfold a
    rw [sub_nonneg,div_le_iff₀ lp]
    have lim : (73:ℝ) ≤ L := by exact_mod_cast l
    nlinarith
  linarith [mul_le_mul_of_nonneg_right eq an]

end TwoLevel
end



theorem Conjectures.CaccettaHaggkvist.ShenAdditiveConstantGirth : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    ∀ A r, Prem A r → ∃ m, 2 ≤ m ∧ m * r ≤ Fintype.card V + 73 * r ∧ Cycle A m) := by
  classical
  intro V inst nonemptyV
  dsimp only
  rintro A r ⟨hr,nl,out⟩
  let R := fun v => univ.filter (A v)
  let L := Fintype.card V / r + 73
  have deg : ∀ v, r ≤ (R v).card := out
  have short : ∃ d, 0 < d ∧ d ≤ L ∧ ∃ x, Walk R d x x := by
    by_contra no
    have good : Nice univ R L := by
      refine ⟨univ_nonempty,fun x _ => card_pos.mp (hr.trans_le (deg x)),
        fun _ _ => subset_univ _,?_⟩
      intro x _ d hd dl w
      exact no ⟨d,hd,dl,x,w⟩
    have low := TwoLevel.size good (Nat.le_add_left 73 _) r (by exact_mod_cast hr)
      (fun v => by exact_mod_cast deg v)
    have up : Fintype.card V < (Fintype.card V / r + 1) * r := by
      rw [← Nat.div_lt_iff_lt_mul hr]
      omega
    have up' : (Fintype.card V:ℝ) < ((Fintype.card V / r : ℕ) + (1:ℝ)) * r := by
      exact_mod_cast up
    unfold L at low
    push_cast at low
    linarith [show (0:ℝ) ≤ r by positivity]
  obtain ⟨m,hm,ml,f,hf,hw⟩ := shorten R short (fun x hx => nl x (mem_filter.mp hx).2)
  refine ⟨m,hm,?_,f,hf,fun i => (mem_filter.mp (hw i)).2⟩
  refine (Nat.mul_le_mul_right r ml).trans ?_
  unfold L
  rw [Nat.add_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
