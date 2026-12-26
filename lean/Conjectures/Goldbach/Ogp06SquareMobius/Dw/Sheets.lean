import Conjectures.Goldbach.Ogp06SquareMobius.Dw.Base

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Dw.Sheets.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and generalized from the Goldbach-Proofs contributors'
-- RedTeamAHeckeProgressionMoments, blocks B01–B05.

namespace OGP.Dw
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_one has_read rawCut raw_limit)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High Cycle high_get diff_null direct_zero)

-- NegativeRows
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1)) ≤ p) (D : R40.PAdic.Scale p)
def depth (x : BigKey Ω k) := (-x.pos none).toNat
theorem depth_step {u n p : ℕ} (hp : 2 ≤ p) (a b : ℤ)
    (e : a+(u:ℤ) = (p:ℤ)*b) (x : (-a).toNat ≤ n+1) : (-b).toNat ≤ n := by
  by_contra y
  have l : b ≤ -((n:ℤ)+1) := by omega
  have e1 : (p:ℤ)*b ≤ 2*b :=
    mul_le_mul_of_nonpos_right (by omega) (by omega)
  omega
theorem falls (a : Term Ω k → ℕ) (i j : BigKey Ω k) (n : ℕ)
    (g : (((machine k h).packet D).flow.rule 1 a).hit i j)
    (e : depth i ≤ n+1) : depth j ≤ n :=
  depth_step hp.out.two_le _ _
    ((((machine k h).first D a i j).mp g).2 none) e
theorem big_pushes (k : ℕ) : Pushes ((machine k h).frob D) depth :=
  ((machine k h).packet D).masked_pushes (falls h D) adjusted
theorem elevate {x : Box ℂ_[p] (BigKey Ω k)} {z : ℂ_[p]} (hz : z ≠ 0)
    (b : Hidden depth ((machine k h).frob D x-z • x) 0) :
    ∃ u : Box ℂ_[p] (BigKey Ω k), Hidden depth u 0 ∧ (machine k h).frob D (x+u)=z • (x+u) :=
  (big_pushes h D k).lift ((machine k h).tight D) hz b
end
end

-- Panels
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
def panel (x : BigKey Ω k) (a : Fin (k+1)) : (Small Ω) where
  face v := x.face (inside a v)
  pos v := x.pos (inside a v)
  valid v := x.valid (inside a v)
def bind (f : Bool) (t : ℤ) (x : Fin (k+1) → (Small Ω)) : BigKey Ω k where
  face := fun y => match y with
    | none => f
    | some (a,v) => (x a).face v
  pos := fun y => match y with
    | none => t
    | some (a,v) => (x a).pos v
  valid := by
    rintro (_ | ⟨a,v⟩)
    · exact Or.inl rfl
    exact (x a).valid v
theorem panel_bind (f : Bool) (t : ℤ) (x : Fin (k+1) → (Small Ω)) (a : Fin (k+1)) :
    panel (bind f t x) a=x a := Key.ext rfl rfl
theorem bind_panel (x : BigKey Ω k) : bind (x.face none) (x.pos none) (panel x) = x := by
  apply Key.ext <;> funext i <;> cases i <;> rfl
theorem panel_weight (x : BigKey Ω k) :
    (∑ i, degree (fun _ => 1) (panel x i)) ≤ degree gain x := by
  simp only [degree,level,panel]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro v _
  exact Nat.mul_le_mul_right _ (show 1≤48 by decide)
theorem panel_toll (x : BigKey Ω k) (e : x.face none=true) (K : Type) [Field K] (p : ℕ) :
    toll K p x.face = ∏ i, toll K p (panel x i).face := by
  rw [toll,Fintype.prod_option,Fintype.prod_prod_type,e,ite_eq_left rfl,one_mul]
  rfl
end
end

-- FreeDigit
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
abbrev Extra (Ω : Spec) (k : ℕ) := Blocks Ω k ⊕ (Fin k × Ω.Axis) ⊕ Unit
abbrev Columns (Ω : Spec) (k : ℕ) (T : Type) := Fin (k+1) → Ω.Seed → T
def merge {T : Type} (o : T) (x : Columns Ω k T) : Term Ω k → T
  | .inl (i,j) => x i j
  | .inr _ => o
theorem merge_inj {T : Type} (o : T) : Function.Injective (merge (Ω:=Ω) (k:=k) o) := by
  intro x y h
  funext i j
  exact congrFun h (.inl (i,j))
open Classical in
theorem merge_sum {A : Type} [AddCommMonoid A]
    {T : Type} [Fintype T] (o : T) (f : (Term Ω k → T) → A)
    (h : ∀ x : Term Ω k → T, (∃ j : Extra Ω k, x (.inr j) ≠ o) → f x=0) :
    ∑ x : Term Ω k → T, f x=∑ x : Columns Ω k T, f (merge o x) := by
  classical
  rw [← sum_image (merge_inj o).injOn]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  apply h
  by_contra! m
  refine hx (mem_image.mpr ⟨fun i j => x (.inl (i,j)),mem_univ _,?_⟩)
  funext j
  cases j with
  | inl => rfl
  | inr j => exact (m j).symm
theorem inside_eq (i j : Fin (k+1)) (v : Ω.Axis) (a : Ω.Seed) :
    amp (.inl (i,a)) (inside j v) = if i=j then Ω.home a v else 0 := by
  rw [amp]
  split
  next h =>
    subst j
    apply spread_at
    intro u r e
    simpa [inside] using e
  next h =>
    apply spread_off
    intro b
    simp [inside,Ne.symm h]
theorem free_none (a : Fin (k+1) × Ω.Seed) : amp (.inl a) none=0 := by
  rw [amp]
  exact spread_off _ _ (by simp [inside])
theorem extra_pos (j : Extra Ω k) : 0 < amp (.inr j) none := by
  rcases j with v|(⟨i,w⟩|_)
  · simp [amp,atom]
  · simp [amp,tie,atom,inside]
  simp [amp,atom]
end
end

-- PureMove
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
theorem none_move (a : Columns Ω k ℕ) : move amp (merge 0 a) none=0 := by
  rw [move,Fintype.sum_sum_type]
  simp only [free_none,merge,zero_mul,mul_zero,sum_const_zero,add_zero]
theorem inside_move (a : Columns Ω k ℕ) (i : Fin (k+1)) (v : Ω.Axis) :
    move amp (merge 0 a) (inside i v)=move Ω.home (a i) v := by
  rw [move,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [merge,inside_eq,ite_mul,zero_mul,mul_zero,sum_const_zero,add_zero]
  rw [sum_eq_single i]
  · simp [move]
  · intro j _ e
    simp [e]
  simp
theorem extra_move (a : Term Ω k → ℕ) (u : ∃ j : Extra Ω k, a (.inr j) ≠ 0) :
    0 < move amp a none := by
  obtain ⟨j,hj⟩ := u
  exact lt_of_lt_of_le (Nat.mul_pos (extra_pos j) (Nat.pos_of_ne_zero hj))
    (single_le_sum (f:=fun t => amp t none * a t) (fun _ _ => Nat.zero_le _) (mem_univ _))
theorem piece_merge [Fact p.Prime] (D : Scale p) (a : Columns Ω k ℕ) :
    piece D (merge 0 a)=∏ i, piece D (a i) := by
  rw [piece,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp [merge,digit_zero,piece]
theorem expand_merge (o : Fin d) (h : o.val=0) (a : Columns Ω k (Fin d)) :
    expand (merge o a)=merge 0 (fun i => expand (a i)) := by
  funext j
  cases j
  · rfl
  exact h
end
end

-- ZeroSheet
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
def frontier (x : BigKey Ω k) := x.pos none=0 ∧ x.face none=true
open Classical in
def sheet {K : Type} [CommMonoidWithZero K] (f : (Small Ω) → K) (x : BigKey Ω k) :=
  if frontier x then ∏ i, f (panel x i) else 0
theorem sheet_at {K : Type} [CommMonoidWithZero K] (f : (Small Ω) → K) {x : BigKey Ω k}
    (h : frontier x) : sheet f x = ∏ i, f (panel x i) := by
  rw [sheet,ite_eq_left h]
theorem sheet_off {K : Type} [CommMonoidWithZero K] (f : (Small Ω) → K) {x : BigKey Ω k}
    (h : ¬frontier x) : sheet f x = 0 := by rw [sheet,ite_eq_right h]
abbrev wide (Ω : Spec) (k : ℕ) := allowable (@torus Ω k)
variable {x y : BigKey Ω k} {a : Term Ω k → ℕ} {hp : 0 < p}
theorem hits_sheet (e : 0≤x.pos none)
    (s : (jump (wide Ω k) amp hp a).hit x y) (b : frontier y) :
    frontier x ∧ move amp a none=0 := by
  have h := s.2 none
  rw [b.1,mul_zero] at h
  exact ⟨⟨by omega,(congrFun s.1 none).trans b.2⟩,by omega⟩
theorem hits_inside {a : Columns Ω k ℕ}
    (s : (jump (wide Ω k) amp hp (merge 0 a)).hit x y) (i : Fin (k+1)) :
    (jump (flat Ω) Ω.home hp (a i)).hit (panel x i) (panel y i) := by
  refine ⟨funext fun v => congrFun s.1 (inside i v),fun v => ?_⟩
  have h := s.2 (inside i v)
  rw [inside_move] at h
  exact h
theorem hits_bind {a : Columns Ω k ℕ} (b : frontier x)
    {g : Fin (k+1) → (Small Ω)} (s : ∀ i, (jump (flat Ω) Ω.home hp (a i)).hit (panel x i) (g i)) :
    (jump (wide Ω k) amp hp (merge 0 a)).hit x (bind true 0 g) := by
  constructor
  · funext v
    rcases v with _|⟨i,v⟩
    · exact b.2
    exact congrFun (s i).1 v
  rintro (_|⟨i,v⟩)
  · rw [none_move,b.1]
    change (0:ℤ)+↑(0:ℕ)=↑p*(0:ℤ)
    simp
  change x.pos (inside i v)+↑(move amp (merge 0 a) (inside i v))=(p:ℤ)*(g i).pos v
  rw [inside_move]
  exact (s i).2 v
end
end

-- Embedding
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1)) ≤ p) (D : Scale p)
    (f : Box ℂ_[p] (Small Ω))
theorem sheet_size (x : BigKey Ω k) :
    ‖sheet (((plain h).space D).get f) x‖ ≤ ‖((machine k h).space D).val x‖*‖f‖^(k+1) := by
  by_cases e : frontier x
  · rw [sheet_at _ e,norm_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i (_ : i ∈ (univ : Finset (Fin (k+1)))) =>
      ((plain h).space D).size f (panel x i))).trans
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [Chart.norm_space,prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (base_large D).le (panel_weight x)
  rw [sheet_off _ e,norm_zero]
  positivity
def embed (k : ℕ) := ((machine k h).space D).build
  (sheet (((plain h).space D).get f)) (sheet_size h D f)
theorem embed_get (k : ℕ) :
    ((machine k h).space D).get (embed h D f k) = sheet (((plain h).space D).get f) :=
  Weight.build_get _ _ _
theorem sheet_smul {K : Type} [NormedField K] (g : (Small Ω) → K) (c : K) (x : BigKey Ω k) :
    sheet (fun i => c*g i) x=c^(k+1)*sheet g x := by
  by_cases e : frontier x
  · rw [sheet_at _ e,sheet_at _ e,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [sheet_off _ e,sheet_off _ e,mul_zero]
end
end

-- SheetRead
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable {K : Type} [NontriviallyNormedField K] (hp : 0 < p)
    (f : (Small Ω) → K) {x : BigKey Ω k}
theorem sheet_else (e : 0≤x.pos none) (u : ¬frontier x) (a : Term Ω k → ℕ) :
    pick (wide Ω k) amp hp a (sheet f) x=0 := by
  apply Slot.zero_if
  exact fun _ s => sheet_off f fun b => u (hits_sheet e s b).1
theorem sheet_extra (e : 0≤x.pos none) (a : Term Ω k → ℕ)
    (u : ∃ j : Extra Ω k, a (.inr j) ≠ 0) :
    pick (wide Ω k) amp hp a (sheet f) x=0 := by
  apply Slot.zero_if
  exact fun _ s => sheet_off f fun b => (extra_move a u).ne' (hits_sheet e s b).2
theorem sheet_pick (b : frontier x) (a : Columns Ω k ℕ) :
    pick (wide Ω k) amp hp (merge 0 a) (sheet f) x=
      ∏ i, pick (flat Ω) Ω.home hp (a i) f (panel x i) := by
  classical
  by_cases e : ∀ i, ∃ y, (jump (flat Ω) Ω.home hp (a i)).hit (panel x i) y
  · choose g s using e
    rw [pick,Slot.get _ (hits_bind b s),sheet_at _ (show frontier (bind true 0 g) from ⟨rfl,rfl⟩)]
    apply prod_congr rfl
    intro i _
    rw [panel_bind,pick,Slot.get _ (s i)]
  push Not at e
  obtain ⟨i,c⟩ := e
  have n : ¬∃ y, (jump (wide Ω k) amp hp (merge 0 a)).hit x y :=
    fun ⟨_,s⟩ => c _ (hits_inside s i)
  rw [pick,Slot.off _ n]
  symm
  exact prod_eq_zero (mem_univ i) (Slot.off _ (not_exists.mpr c) _)
end
end

-- SheetCut
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
open Classical
variable [hp : Fact p.Prime] (D : Scale p) (f : (Small Ω) → ℂ_[p]) {x : BigKey Ω k}
theorem cut_front (hd : 0 < d) (b : frontier x) :
    rawCut (ν:=amp) D d (sheet f) x =
      ∏ i, rawCut (ν:=Ω.home) D d f (panel x i) := by
  let o : Fin d := ⟨0,hd⟩
  unfold rawCut
  rw [merge_sum o,Fintype.prod_sum]
  · apply sum_congr rfl
    intro a _
    rw [expand_merge o rfl,piece_merge,sheet_pick _ _ b,prod_mul_distrib]
  intro a h
  obtain ⟨j,hj⟩ := h
  have t : ∃ l : Extra Ω k, expand a (.inr l) ≠ 0 :=
    ⟨j,fun e => hj (Fin.ext e)⟩
  rw [sheet_extra _ _ b.1.ge _ t,mul_zero]
theorem cut_match (hd : 0 < d) (b : 0 ≤ x.pos none) :
    rawCut (ν:=amp) D d (sheet f) x =
      sheet (rawCut (ν:=Ω.home) D d f) x := by
  by_cases e : frontier x
  · rw [sheet_at _ e,cut_front _ _ hd e]
  rw [sheet_off _ e,rawCut]
  exact sum_eq_zero fun a _ => by rw [sheet_else _ _ b e,mul_zero]
theorem sheet_cont {g : ℕ → (Small Ω) → ℂ_[p]} (e : ∀ y, Tendsto (g · y) atTop (𝓝 (f y))) :
    Tendsto (fun d => sheet (g d) x) atTop (𝓝 (sheet f x)) := by
  by_cases b : frontier x
  · simp only [sheet_at _ b]
    exact tendsto_finsetProd _ fun i _ => e _
  simp only [sheet_off _ b]
  exact tendsto_const_nhds
end
end

-- TensorFrob
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1)) ≤ p) (D : Scale p)
    (f : Box ℂ_[p] (Small Ω))
theorem total_match (x : BigKey Ω k) (e : 0 ≤ x.pos none) :
    ((machine k h).space D).get (((machine k h).packet D).total (embed h D f k)) x =
      sheet (((plain h).space D).get (((plain h).packet D).total f)) x := by
  classical
  have y := raw_limit (machine k h) D (embed h D f k) x
  rw [embed_get] at y
  exact tendsto_nhds_unique y
    ((sheet_cont ((plain h).space D |>.get (((plain h).packet D).total f))
      (g:=fun d => rawCut (ν:=Ω.home) D d (((plain h).space D).get f))
      (x:=x) (raw_limit (plain h) D f)).congr'
        ((eventually_gt_atTop 0).mono fun _ hd => (cut_match D _ hd e).symm))
theorem frob_get {V J : Type} [Fintype J] [Fintype V]
    {E : Region V} {ν : J → V → ℕ} (C : Chart p E ν) (u : Box ℂ_[p] (Key E)) (i : Key E) :
    (C.space D).get (C.frob D u) i=toll ℂ_[p] p i.face *
      (C.space D).get ((C.packet D).total u) i := by
  rw [Chart.frob,mul_apply_eq_comp,adjusted.read _ (fun _ => rfl)]
  rfl
theorem frob_match (x : BigKey Ω k) (e : 0 ≤ x.pos none) :
    ((machine k h).space D).get ((machine k h).frob D (embed h D f k)) x =
      sheet (((plain h).space D).get ((plain h).frob D f)) x := by
  rw [frob_get,total_match _ _ _ _ e]
  by_cases b : frontier x
  · rw [sheet_at _ b,sheet_at _ b,panel_toll x b.2,← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => (frob_get _ _ _ _).symm)
  rw [sheet_off _ b,sheet_off _ b,mul_zero]
end
end

-- TensorLift
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1)) ≤ p) (D : Scale p)
    (f : Box ℂ_[p] (Small Ω))
theorem depth_zero (x : BigKey Ω k) : depth x ≤ 0 ↔ 0 ≤ x.pos none := by
  unfold depth
  omega
theorem hidden_sub {K I : Type} [NontriviallyNormedField K]
    {x y : Box K I} (U : Weight K I) {w : I → ℕ}
    (e : ∀ i, w i ≤ 0 → U.get x i=U.get y i) : Hidden w (x-y) 0 := by
  intro i a
  change x i-y i=0
  exact sub_eq_zero.mpr (mul_left_cancel₀ (U.nz i) (e _ a))
theorem tensor_mod {z : ℂ_[p]} (e : (plain h).frob D f=z • f) (k : ℕ) :
    Hidden depth ((machine k h).frob D (embed h D f k)-z^(k+1) • (embed h D f k)) 0 := by
  apply hidden_sub ((machine k h).space D)
  intro i a
  rw [frob_match _ _ _ _ ((depth_zero i).mp a),e,
    Weight.get_smul,embed_get]
  have b : ((plain h).space D).get (z • f) =
      fun j => z*((plain h).space D).get f j := funext fun j => Weight.get_smul _ _ _ _
  rw [b,sheet_smul]
theorem sheet_nonzero (u : f≠0) (k : ℕ) :
    ∃ x : BigKey Ω k, 0 ≤ x.pos none ∧ sheet (((plain h).space D).get f) x ≠ 0 := by
  have g := mt ((plain h).space D).vanishes.mp u
  obtain ⟨i,b⟩ := Function.ne_iff.mp g
  let x := bind (k:=k) true 0 (fun _ => i)
  refine ⟨x,le_refl 0,?_⟩
  rw [sheet_at _ (show frontier x from ⟨rfl,rfl⟩)]
  apply prod_ne_zero_iff.mpr
  intro j _
  unfold x
  rw [panel_bind]
  exact b
theorem tensor_lift {z : ℂ_[p]} (hz : z ≠ 0)
    (e : (plain h).frob D f=z • f) (u : f≠0) (k : ℕ) :
    ∃ y : Box ℂ_[p] (BigKey Ω k), y ≠ 0 ∧ (machine k h).frob D y = z^(k+1) • y ∧
      ∀ x : BigKey Ω k, 0 ≤ x.pos none →
        ((machine k h).space D).get y x=sheet (((plain h).space D).get f) x := by
  obtain ⟨v,a,c⟩ := elevate h D (pow_ne_zero _ hz) (tensor_mod h D f e k)
  have m (x : BigKey Ω k) (b : 0≤x.pos none) :
      ((machine k h).space D).get (embed h D f k + v) x=sheet (((plain h).space D).get f) x := by
    rw [Weight.get_add,embed_get,Weight.get,a x ((depth_zero _).mpr b),mul_zero,add_zero]
  refine ⟨_,?_,c,m⟩
  intro n
  obtain ⟨x,t,q⟩ := sheet_nonzero h D f u k
  exact q (by rw [← m _ t,n,Weight.get_zero])
end
end

-- Fill
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable {K : Type} [NontriviallyNormedField K] (g : Box K (Tile Ω))
open Classical in
def put (x : (Small Ω)) := if e : Ω.band x.pos then g ⟨x.face,x.pos,x.valid,e⟩ else 0
def fill : Box K (Small Ω) := pack (put g) (A:=‖g‖) (by
  intro i
  rw [put]
  split
  · exact at_most _ _
  simp)
theorem fill_yes (x : (Tile Ω)) : fill g (forget x)=g x := by
  change put g (forget x)=_
  rw [put,dite_eq_left (show Ω.band (forget x).pos from x.valid.2)]
  rfl
theorem fill_no (x : (Small Ω)) (e : ¬Ω.band x.pos) : fill g x=0 := by
  change put g x=_
  rw [put,dite_eq_right e]
theorem fill_nz (e : g ≠ 0) : fill g ≠ 0 := by
  intro a
  apply e
  apply box_ext
  intro x
  rw [← fill_yes,a]
  rfl
theorem fill_scale (c : K) : fill (c • g)=c • fill g := by
  apply box_ext
  intro x
  change put _ _=c*put _ _
  unfold put
  split
  · rfl
  rw [mul_zero]
end
end

-- FillRead
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1))≤p) (D : Scale p) (g : Box ℂ_[p] (Tile Ω))
theorem read_yes (x : (Tile Ω)) : ((plain h).space D).get (fill g) (forget x) =
    ((curveChart h).space D).get g x := by
  rw [Weight.get,fill_yes]
  rfl
theorem read_no (x : (Small Ω)) (e : ¬Ω.band x.pos) :
    ((plain h).space D).get (fill g) x=0 := by
  rw [Weight.get,fill_no _ _ e,mul_zero]
theorem pick_yes (a : Ω.Seed → ℕ) (x : (Tile Ω)) :
    pick (flat Ω) Ω.home hp.out.pos a (((plain h).space D).get (fill g)) (forget x) =
      pick (core Ω) Ω.home hp.out.pos a (((curveChart h).space D).get g) x := by
  rw [pick,pick]
  by_cases e : ∃ y, (jump (core Ω) Ω.home hp.out.pos a).hit x y
  · obtain ⟨y,b⟩ := e
    have t : (jump (flat Ω) Ω.home hp.out.pos a).hit (forget x) (forget y) := b
    rw [Slot.get _ t,Slot.get _ b,read_yes]
  rw [Slot.off _ e]
  apply Slot.zero_if
  intro y b
  exact read_no _ _ _ y fun s => e ⟨⟨_,_,y.valid,s⟩,b⟩
theorem pick_no (a : Ω.Seed → ℕ) (x : (Small Ω)) (e : ¬Ω.band x.pos) :
    pick (flat Ω) Ω.home hp.out.pos a (((plain h).space D).get (fill g)) x=0 := by
  apply Slot.zero_if
  intro y b
  exact read_no _ _ _ y fun s => e ((Ω.close p hp.out h b.2).mpr s)
end
end

-- CoreLift
section
noncomputable section
variable {Ω : Spec}
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1))≤p) (D : Scale p) (g : Box ℂ_[p] (Tile Ω))
theorem total_yes (x : (Tile Ω)) :
    ((plain h).space D).get (((plain h).packet D).total (fill g)) (forget x) =
      ((curveChart h).space D).get (((curveChart h).packet D).total g) x := by
  have b := has_read (plain h) D (fill g) (forget x)
  simp only [pick_yes] at b
  exact b.unique (has_read (curveChart h) D g x)
theorem total_no (x : (Small Ω)) (e : ¬Ω.band x.pos) :
    ((plain h).space D).get (((plain h).packet D).total (fill g)) x = 0 := by
  have b := has_read (plain h) D (fill g) x
  simp only [pick_no _ _ _ _ _ e,mul_zero] at b
  exact b.unique hasSum_zero
theorem frob_fill :
    (plain h).frob D (fill g) = fill ((curveChart h).frob D g) := by
  apply ((plain h).space D).ext
  intro x
  by_cases e : Ω.band x.pos
  · let i : (Tile Ω) := ⟨x.face,x.pos,x.valid,e⟩
    change ((plain h).space D).get _ (forget i) = ((plain h).space D).get _ (forget i)
    rw [read_yes,frob_get,frob_get,total_yes]
    rfl
  rw [read_no _ _ _ _ e,frob_get,total_no _ _ _ _ e,mul_zero]
theorem core_lift {z : ℂ_[p]} (hz : z ≠ 0)
    (e : (curveChart h).frob D g=z • g) (u : g≠0) (k : ℕ) :
    ∃ y : Box ℂ_[p] (BigKey Ω k), y ≠ 0 ∧ (machine k h).frob D y = z^(k+1) • y ∧
      ∀ x : BigKey Ω k, 0 ≤ x.pos none →
        ((machine k h).space D).get y x=sheet (((plain h).space D).get (fill g)) x := by
  apply tensor_lift h D (fill g) hz _ (fill_nz _ u) k
  rw [frob_fill,e,fill_scale]
end
end

-- RealLink
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ}
variable [Fact p.Prime] (h : (1344*(Ω.d+1)) ≤ p) (D : Scale p)
theorem curve_link (i : Ω.Axis) :
    Commute (diff (curveChart h) D i) ((curveChart h).frob D) :=
  diff_link _ _ _ core_ready
theorem wide_link (k : ℕ) (i : Big Ω k) :
    Commute (diff (machine k h) D i) ((machine k h).frob D) :=
  diff_link _ _ _ (affine_ready _ _)
end
end

-- SheetOutside
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
def extract {A : Type} (i : Fin (k+1)) (u : Big Ω k → A) (v : Ω.Axis) := u (inside i v)
def factor (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ) (i : Fin (k+1)) :=
  read x (extract i f) (extract i u)
theorem read_invalid {V : Type} {E : Region V} (x : Key E → K) {f : V → Bool}
    {u : V → ℤ} (e : ¬E f u) : read x f u=0 := by
  rw [R47.read,dite_eq_right e]
theorem existence (f : Big Ω k → Bool) (u : Big Ω k → ℤ) :
    wide Ω k f u ↔ ∀ i, (flat Ω) (extract i f) (extract i u) := by
  constructor
  · intro b i v
    exact b (inside i v)
  rintro e (_ | ⟨i,v⟩)
  · exact Or.inl rfl
  exact e i v
theorem sheet_outside (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ) :
    read (sheet x) f u=
      if u none=0 ∧ f none=true then ∏ i, factor x f u i else 0 := by
  by_cases e : wide Ω k f u
  · rw [read_valid _ e]
    let w : BigKey Ω k := ⟨f,u,e⟩
    split
    next h =>
      rw [sheet_at _ (show frontier w from h)]
      exact prod_congr rfl fun i _ => (read_valid x ((existence f u).mp e i)).symm
    next h => exact sheet_off x h
  rw [read_invalid _ e]
  split
  · obtain ⟨i,b⟩ := not_forall.mp (mt (existence f u).mpr e)
    exact (prod_eq_zero (mem_univ i) (read_invalid x b)).symm
  rfl
end
end

-- FactorSheet
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ) (t : Fin (k+1))
def other :=
  if u none=0 ∧ f none=true then ∏ i ∈ univ.erase t, factor x f u i else 0
theorem read_isolate :
    read (sheet x) f u = read x (extract t f) (extract t u)*other x f u t := by
  rw [sheet_outside,other]
  split
  · exact (mul_prod_erase _ _ (mem_univ t)).symm
  rw [mul_zero]
theorem extract_one (j : Ω.Seed) :
    extract t (shove u (amp (.inl (t,j)))) = shove (extract t u) (Ω.home j) := by
  funext v
  simp only [extract,shove,inside_eq,ite_true]
theorem extract_else {l : Fin (k+1)} (e : l ≠ t) (j : Ω.Seed) :
    extract l (shove u (amp (.inl (t,j)))) = extract l u := by
  funext v
  simp only [extract,shove,inside_eq,Ne.symm e,ite_false,Nat.cast_zero,add_zero]
theorem other_stays (j : Ω.Seed) :
    other x f (shove u (amp (.inl (t,j)))) t = other x f u t := by
  rw [other,other]
  have h : shove u (amp (.inl (t,j))) none=u none := by
    rw [shove,free_none,Nat.cast_zero,add_zero]
  rw [h]
  split
  · apply prod_congr rfl
    intro l hl
    rw [factor,factor,extract_else u t (mem_erase.mp hl).1 j]
  rfl
end
end

-- SheetDifferential
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ)
    (c : K) (i : Big Ω k)
theorem absent (e : 0≤u none) (a : Term Ω k) (g : 0<amp a none) :
    leg amp i c a (read (sheet x) f) u = 0 := by
  have b : ¬ (shove u (amp a) none=0 ∧ f none=true) := by
    rw [shove]
    omega
  rw [leg,sheet_outside,ite_eq_right b,mul_zero]
theorem sheet_direct (e : 0≤u none) :
    direct amp i c (read (sheet x) f) u =
      (u i:K)*read (sheet x) f u+
      ∑ t : Fin (k+1), ∑ j : Ω.Seed, leg amp i c (.inl (t,j)) (read (sheet x) f) u := by
  rw [direct,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h (a : Extra Ω k) : leg amp i c (.inr a) (read (sheet x) f) u = 0 :=
    absent x f u c i e _ (extra_pos _)
  rw [sum_eq_zero (fun a _ => h a),add_zero]
theorem none_direct (e : 0≤u none) : direct amp none c (read (sheet x) f) u=0 := by
  rw [sheet_direct _ _ _ _ _ e,sheet_outside]
  have h (a : Fin (k+1) × Ω.Seed) : leg amp none c (.inl a) (read (sheet x) f) u = 0 := by
    rw [leg,free_none,Nat.cast_zero,mul_zero,zero_mul]
  simp only [h,sum_const_zero,add_zero]
  split
  next b => rw [b.1,Int.cast_zero,zero_mul]
  rw [mul_zero]
theorem part_direct (e : 0≤u none) (t : Fin (k+1)) (v : Ω.Axis) :
    direct amp (inside t v) c (read (sheet x) f) u =
      (u (inside t v):K)*read (sheet x) f u+
      ∑ j : Ω.Seed, leg amp (inside t v) c (.inl (t,j)) (read (sheet x) f) u := by
  rw [sheet_direct _ _ _ _ _ e,sum_eq_single t]
  · intro l _ b
    apply sum_eq_zero
    intro j _
    rw [leg,inside_eq,ite_eq_right b,Nat.cast_zero,mul_zero,zero_mul]
  simp
end
end

-- FillCycle
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1))≤p) (D : Scale p) (g : Box ℂ_[p] (Tile Ω))
theorem read_fill (f : Ω.Axis → Bool) (u : Ω.Axis → ℤ) :
    read (((plain h).space D).get (fill g)) f u =
    read (((curveChart h).space D).get g) f u := by
  by_cases e : (core Ω) f u
  · rw [read_valid _ e,read_valid _ e.1]
    exact read_yes h D g ⟨f,u,e⟩
  simp only [R47.read,dite_eq_right e]
  split
  next a => exact read_no _ _ _ _ (fun t => e ⟨a,t⟩)
  rfl
theorem read_bad (f : Ω.Axis → Bool) {u : Ω.Axis → ℤ} (e : ¬Ω.band u) :
    read (((curveChart h).space D).get g) f u=0 := by
  rw [R47.read,dite_eq_right (show ¬(core Ω) f u from fun t => e t.2)]
theorem fill_cycle (c : Cycle (curveChart h) D g) : Cycle (plain h) D (fill g) := by
  constructor
  · intro v i t
    by_cases a : Ω.band v.pos
    · let w : (Tile Ω) := ⟨v.face,v.pos,v.valid,a⟩
      exact (fill_yes g w).trans (c.1 w i t)
    exact fill_no _ _ a
  intro i
  rw [diff_null]
  intro v t
  have l : read (((plain h).space D).get (fill g)) (raised i v) =
      read (((curveChart h).space D).get g) (raised i v) := funext (read_fill h D g _)
  rw [l]
  by_cases a : Ω.band v.pos
  · exact (diff_null _ _ _).mp (c.2 i) ⟨v.face,v.pos,v.valid,a⟩ t
  rw [direct,read_bad _ _ _ _ a,mul_zero,zero_add]
  apply sum_eq_zero
  intro j _
  rw [leg,read_bad _ _ _ _ (mt (Ω.stable v.pos j).mpr a),mul_zero]
end
end

-- PartCycle
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ} {K : Type} [NontriviallyNormedField K]
variable (x : (Small Ω) → K) (f : Big Ω k → Bool) (u : Big Ω k → ℤ) (t : Fin (k+1))
theorem part_isolate (c : K) (v : Ω.Axis) (e : 0≤u none) :
    direct amp (inside t v) c (read (sheet x) f) u =
      direct Ω.home v c (read x (extract t f)) (extract t u) * other x f u t := by
  rw [part_direct _ _ _ _ e,read_isolate x f u t,direct,add_mul,Finset.sum_mul]
  congr 1
  · rw [mul_assoc]
    rfl
  apply sum_congr rfl
  intro j _
  rw [leg,leg,inside_eq,ite_eq_left rfl,read_isolate _ _ _ t,extract_one,other_stays]
  simp only [mul_assoc]
theorem extract_set (v : Ω.Axis) :
    extract t (setAt (inside t v) true f)=setAt v true (extract t f) := by
  funext w
  by_cases h : w=v
  · simp only [extract,h,set_self]
  have b : inside t w ≠ inside t v := by simp [inside,h]
  rw [set_else h,extract,set_else b]
  rfl
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1)) ≤ p) (D : Scale p)
    (g : Box ℂ_[p] (Small Ω))
theorem sheet_cycle (a : Cycle (plain h) D g) (i : Big Ω k) (v : BigKey Ω k)
    (e : 0≤v.pos none) (b : v.face i=false) :
    direct amp i D.pi (read (sheet (((plain h).space D).get g)) (raised i v)) v.pos = 0 := by
  rcases i with _ | ⟨l,w⟩
  · exact none_direct _ _ _ _ e
  change direct amp (inside l w) _ (read (sheet _) (raised (inside l w) v)) _ = 0
  rw [part_isolate _ _ _ l _ _ e,raised,extract_set]
  have t := (diff_null _ _ _).mp (a.2 w) (panel v l) b
  exact (congrArg (· * _) t).trans (zero_mul _)
end
end

-- TopTransfer
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1)) ≤ p) (D : Scale p)
    (g : Box ℂ_[p] (Small Ω)) (y : Box ℂ_[p] (BigKey Ω k))
def Covers :=
  ∀ v : BigKey Ω k, 0≤v.pos none →
    ((machine k h).space D).get y v=sheet (((plain h).space D).get g) v
theorem cover_read (a : Covers h D g y) (f : Big Ω k → Bool) (u : Big Ω k → ℤ)
    (e : 0 ≤ u none) :
    read (((machine k h).space D).get y) f u =
      read (sheet (((plain h).space D).get g)) f u := by
  by_cases b : wide Ω k f u
  · rw [read_valid _ b,read_valid _ b]
    exact a ⟨f,u,b⟩ e
  rw [read_invalid _ b,read_invalid _ b]
theorem cover_high (a : Covers h D g y) (u : High g) (v : BigKey Ω k)
    (e : 0≤v.pos none) (i : Big Ω k) (b : v.face i=false) : y v=0 := by
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  rw [mul_zero]
  change ((machine k h).space D).get y v=0
  rw [a v e]
  by_cases t : frontier v
  · rw [sheet_at _ t]
    rcases i with _|⟨l,w⟩
    · exact False.elim ((Bool.false_ne_true) (b.symm.trans t.2))
    exact prod_eq_zero (mem_univ l) (high_get _ _ w u (panel v l) b)
  exact sheet_off _ t
theorem top_all (a : Covers h D g y) (u : High g)
    {z : ℂ_[p]} (hz : z≠0) (e : (machine k h).frob D y=z • y) : High y := by
  intro v i b
  let f := fun m : Big Ω k → Bool => m i=false
  let S := sectionOp ℂ_[p] (wide Ω k) f
  have s : Hidden depth (S y) 0 := by
    intro w t
    rw [show S=sectionOp ℂ_[p] (wide Ω k) f from rfl,section_get]
    split
    next c => exact cover_high _ _ _ _ a u w ((depth_zero _).mp t) i c
    rfl
  have q : (machine k h).frob D (S y) = z • S y := by
    rw [← mul_apply_eq_comp,← (section_frob (machine k h) D f).eq,mul_apply_eq_comp,e,map_smul]
  have m := (big_pushes h D k).kill s hz q
  have r : S y v=0 := by rw [m];rfl
  rwa [show S=sectionOp ℂ_[p] (wide Ω k) f from rfl,section_get,ite_eq_left (show f _ from b)] at r
end
end

-- CycleLift
section
noncomputable section
variable {Ω : Spec}
variable {p k : ℕ}
variable [hp : Fact p.Prime] (h : (1344*(Ω.d+1)) ≤ p) (D : Scale p)
    (g : Box ℂ_[p] (Small Ω)) (y : Box ℂ_[p] (BigKey Ω k))
theorem cover_direct (a : Covers h D g y) (i : Big Ω k) (v : BigKey Ω k)
    (e : 0≤v.pos none) :
    direct amp i D.pi (read (((machine k h).space D).get y) (raised i v)) v.pos =
    direct amp i D.pi (read (sheet (((plain h).space D).get g)) (raised i v)) v.pos := by
  rw [direct,direct,cover_read h D g y a _ _ e]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [leg,leg,cover_read h D g y a _ _ (by rw [shove];omega)]
theorem cover_cycle (a : Covers h D g y) (u : Cycle (plain h) D g)
    {z : ℂ_[p]} (hz : z≠0) (e : (machine k h).frob D y=z • y) :
    Cycle (machine k h) D y := by
  refine ⟨top_all h D g y a u.1 hz e,fun i => ?_⟩
  apply (big_pushes h D k).kill _ hz
  · rw [← mul_apply_eq_comp,← (wide_link h D k i).eq,mul_apply_eq_comp,e,map_smul]
  intro v t
  have m := (depth_zero v).mp t
  apply mul_left_cancel₀ (((machine k h).space D).nz v)
  rw [mul_zero]
  change ((machine k h).space D).get _ v=0
  rw [diff_get,cover_direct h D g y a _ _ m]
  cases b : v.face i
  · exact sheet_cycle h D g u i v m b
  rfl
theorem cycle_lift {x : Box ℂ_[p] (Tile Ω)} {z : ℂ_[p]} (hz : z≠0)
    (u : Cycle (curveChart h) D x) (e : (curveChart h).frob D x=z • x)
    (a : x≠0) (k : ℕ) :
    ∃ v : Box ℂ_[p] (BigKey Ω k), v ≠ 0 ∧
      (machine k h).frob D v = z^(k+1) • v ∧ Cycle (machine k h) D v := by
  obtain ⟨v,r,b,t⟩ := core_lift h D x hz e a k
  exact ⟨v,r,b,cover_cycle h D (fill x) v t (fill_cycle h D x u) (pow_ne_zero _ hz) b⟩
end
end

end OGP.Dw
