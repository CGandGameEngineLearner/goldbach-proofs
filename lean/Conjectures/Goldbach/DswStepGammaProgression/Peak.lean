import Conjectures.Goldbach.DswStepGammaProgression.GaugeBlend
import Conjectures.Goldbach.DswStepGammaProgression.Folded
import Conjectures.Goldbach.DswStepGammaProgression.Ridges

/- LiftCycle -/
section
-- Local deletion argument builds on DswStepPerturbedSawinSum/Charges and Powers
-- by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Module GammaDwork Finset
open scoped Classical
namespace GpFruit.Nuclear
variable {p : ℕ} [Fact p.Prime] {R : ℝ} {z : ℂ_[p]}

namespace PeriodComplex
variable {P M L Q : PeriodComplex p}

lemma Deletion.cycle (D : Deletion P M L Q) (hq : Q.Killed R id)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R)
    (x : P.even.space) (hx : Root P.even.op z x) (hd : P.chain.d x = 0) :
    ∃ u : L.even.space, Root L.even.op z u ∧ L.chain.d u = 0 ∧
      ∃ v, x = D.retract.f (D.left.chain.f u) + P.chain.e v := by
  let i := D.left.localize z
  let j := D.right.localize z
  have hi : Function.Injective i.g := Block.mapRoot_injective _ D.left.odd D.injOdd
  have hj : Function.Surjective j.g := Block.mapRoot_surjective hz _ D.right.odd D.surjOdd
  have hk : ∀ a, j.f a = 0 → ∃ b, i.f b = a :=
    fun a ha => Block.mapRoot_lift hz _ D.left.even a (D.kerEven _ (congrArg Subtype.val ha))
  let a := (D.diagonal.localize z).f ⟨x,hx⟩
  have ha : (M.localChain z).d a = 0 := by
    dsimp only [a]
    rw [(D.diagonal.localize z).df]
    exact (congrArg _ (show (P.localChain z).d ⟨x,hx⟩ = 0 from Subtype.ext hd)).trans
      (map_zero _)
  obtain ⟨b,hb⟩ := hq.local_exact hz ht (j.f a) (by rw [j.df,ha,map_zero])
  obtain ⟨v,rfl⟩ := hj b
  obtain ⟨u,hu⟩ := hk (a - (M.localChain z).e v) (by rw [map_sub,← j.eg,hb,sub_self])
  have hd' : (L.localChain z).d u = 0 := by
    apply hi
    rw [← i.df,hu,map_sub,ha,(M.localChain z).de,sub_zero,map_zero]
  refine ⟨u,u.property,congrArg Subtype.val hd',D.retract.g v,?_⟩
  have he : D.left.chain.f u.val = D.diagonal.chain.f x - M.chain.e v.val :=
    congrArg Subtype.val hu
  rw [he,map_sub,D.splitEven,D.retract.eg,sub_add_cancel]

theorem Deletion.total_killed (D : Deletion P M L Q)
    (A : Bottom L) (B : Bottom P) (hl : L.Killed R A.positive) (hq : Q.Killed R id)
    (hb : ∀ x, B.inc (B.drop (D.retract.f (D.left.chain.f (A.inc x)))) =
      D.retract.f (D.left.chain.f (A.inc x)))
    (he : ∀ v, ∃ w, B.drop (P.chain.e v) = B.D w) :
    P.Killed R B.positive := by
  intro z hz ht x hx hd
  obtain ⟨u,hu,hdu,v,hv⟩ := D.cycle hq hz ht x hx hd
  obtain ⟨a,ha⟩ := hl z hz ht u hu hdu
  have h1 : u = L.chain.e a + A.inc (A.drop u) :=
    (sub_eq_iff_eq_add.mp ha.symm)
  let c := D.retract.g (D.left.chain.g a) + v
  have h2 : x = D.retract.f (D.left.chain.f (A.inc (A.drop u))) + P.chain.e c := by
    conv_lhs => rw [hv,h1,map_add,map_add,← D.left.chain.eg,← D.retract.eg]
    dsimp [c]
    rw [map_add]
    abel
  obtain ⟨w,hw⟩ := he c
  obtain ⟨b,hb'⟩ := B.boundary w
  refine ⟨c-b,?_⟩
  rw [Bottom.positive,h2,map_add B.drop,map_add B.inc,hb,hw,map_sub,hb']
  abel

end PeriodComplex

lemma total_pieces {X : Type} [AddCommGroup X] [Module ℂ_[p] X] [FiniteDimensional ℂ_[p] X]
    (T : Module.End ℂ_[p] X) (s : Finset ℂ_[p]) (m : ℂ_[p] → ℕ)
    (hw : ∀ z ∈ s, Witness T z (m z)) :
    ∑ z ∈ s, m z ≤ finrank ℂ_[p] (pieces T s) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert z s hz ih =>
    obtain ⟨W,hf,_,hle,hm⟩ := hw z (mem_insert_self _ _)
    have hd := (separate_pieces (T:=T) hz).mono_left hle
    have hs := Submodule.finrank_sup_add_finrank_inf_eq W (pieces T s)
    rw [hd.eq_bot,finrank_bot,add_zero] at hs
    rw [sum_insert hz]
    refine (Nat.add_le_add hm (ih fun w h => hw w (mem_insert_of_mem h))).trans ?_
    rw [← hs]
    apply Submodule.finrank_mono
    unfold pieces
    rw [Finset.sup_insert]
    exact sup_le_sup hle le_rfl
end Nuclear
end GpFruit
end
end

/- GradedMass -/
section
-- Local deletion argument builds on DswStepPerturbedSawinSum/Charges and Powers
-- by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Module GammaDwork Finset
open scoped Classical
namespace GpFruit.Nuclear
variable {p : ℕ} [Fact p.Prime] {R : ℝ} {z : ℂ_[p]}

namespace Graded
open Block
variable {ι : Type} [Fintype ι] (C : Graded p ι) (o : ι)

lemma bottom_closed :
    (C.bottom o).kernel ≤ (C.bottom o).kernel.comap (C.bottom o).zero.op.toLinearMap := by
  let B := C.bottom o
  have hc : IsClosed (B.kernel : Set B.zero.space) := isClosed_closure
  apply (B.D.range ⊔ B.W).topologicalClosure_minimal _
    (hc.preimage B.zero.op.continuous)
  apply sup_le
  · rintro _ ⟨v,rfl⟩
    change B.zero.op (B.D v) ∈ B.kernel
    rw [← B.chain]
    exact subset_closure (show B.D (B.one.op v) ∈ B.D.range ⊔ B.W from
      Submodule.mem_sup_left ⟨_,rfl⟩)
  intro x hx
  change B.zero.op x ∈ B.kernel
  have he : B.projector (B.zero.op x) = 0 := by rw [B.equivariant,B.kill _ hx,map_zero]
  exact subset_closure (show B.zero.op x ∈ B.D.range ⊔ B.W from Submodule.mem_sup_right he)

lemma drop_boundary (v : C.folded.odd.space) :
    ∃ w, (C.bottom o).drop (C.folded.chain.e v) = (C.bottom o).D w :=
  ⟨pull C.O o v, pull_assemble C.O C.E (Equiv.refl _) C.e o v⟩

def endOp := (C.bottom o).kernel.mapQ (C.bottom o).kernel
  (C.bottom o).zero.op.toLinearMap (C.bottom_closed o)

lemma bottom_witness (hk : C.folded.Killed R (C.bottom o).positive)
    (hz : z ≠ 0) (ht : 1 < ‖z⁻¹‖ * R) :
    Witness (C.endOp o) z (C.folded.localChain z).hdim :=
  (C.bottom o).witness (C.endOp o) (fun _ => rfl) hk hz ht

lemma sum_hdim {N : ℕ} (hk : C.folded.Killed R (C.bottom o).positive)
    (hw : Within (⊤ : Submodule ℂ_[p] (C.bottom o).space) N)
    (s : Finset ℂ_[p]) (hs : ∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * R) :
    (∑ z ∈ s, (C.folded.localChain z).hdim) ≤ N := by
  obtain ⟨hf,hn⟩ := hw
  let : FiniteDimensional ℂ_[p] (C.bottom o).space :=
    FiniteDimensional.of_injective (LinearMap.id.codRestrict
      (⊤ : Submodule ℂ_[p] (C.bottom o).space) (fun _ => Submodule.mem_top))
        (fun _ _ h => congrArg Subtype.val h)
  exact (total_pieces (C.endOp o) s _ (fun z hz =>
    C.bottom_witness o hk (hs z hz).1 (hs z hz).2)).trans
      ((Submodule.finrank_mono le_top).trans hn)

end Graded

namespace Cube.Data
open Equiv Block Levels GpFruit.Rank.Tate
variable {J : Type} [Fintype J] [LinearOrder J] {X : ℕ → Type} (C : Data p J X)

lemma bottom_support (m : ℕ) (j : J)
    (x : Ball p (Marked J X false 0)) :
    let y := C.evenMerge m (push (C.L evenDeg) 0 x,0) j
    push (C.W evenDeg) 0 (pull (C.W evenDeg) 0 y) = y := by
  intro y
  apply by_components (C.W evenDeg)
  intro i
  by_cases hi : i = 0
  · subst i
    exact pull_push _ _ _
  rw [pull_push_other _ (Ne.symm hi)]
  dsimp only [y,evenMerge]
  rw [merge_left]
  erw [pull_push_other (C.L evenDeg) (Ne.symm hi),map_zero]

lemma embed_bottom (j : J) (x : (C.left.bottom 0).zero.space) :
    let D := C.partition.deletion j
    let B := C.total.bottom 0
    B.inc (B.drop (D.retract.f (D.left.chain.f ((C.left.bottom 0).inc x)))) =
      D.retract.f (D.left.chain.f ((C.left.bottom 0).inc x)) := by
  let y := C.partition.even ((C.left.bottom 0).inc x,0)
  let q := Block.coordinates C.π C.total.folded.even
  let B := C.total.bottom 0
  change B.inc (B.drop (q (q.symm y) j)) = q (q.symm y) j
  rw [LinearEquiv.apply_symm_apply]
  exact C.bottom_support (Fintype.card J) j x

lemma kill_rest (j : J) (hr : 0 < R) (hl : C.High false R) (hq : C.High true R) :
    C.total.folded.Killed R (C.total.bottom 0).positive := by
  apply (C.partition.deletion j).total_killed (C.left.bottom 0) (C.total.bottom 0)
    _ _ (C.embed_bottom j) (C.total.drop_boundary 0)
  · exact C.left.even_killed 0 hr ((C.cutLevels false).all_even hr (C.cut_vacant false)
      (fun t => hl t (Nat.zero_le _)))
  · exact C.right.odd_killed hr ((C.cutLevels true).shifted_odd hr (C.cut_vacant true)
      C.cut_zero hq)
end Data
end Cube
end Nuclear
end GpFruit
end
end

/- Ground -/
section
noncomputable section
open GammaDwork Finset Equiv Module
open scoped Classical
namespace GpFruit.Nuclear.Cube
open Flat Rank.Tate Fiber.Koszul
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type}

def origin (J : Type) : Face J 0 := ⟨∅,rfl⟩

omit [Fintype J] [LinearOrder J] in
lemma origin_eq (i : Face J 0) : i = origin J :=
  Subtype.ext (card_eq_zero.mp i.property)

namespace Data
variable (C : Data p J X)

omit [Fintype J] [LinearOrder J] in
lemma put_origin (x : Ball p (Whole J X 0)) :
    put (origin J) (get (origin J) x) = x := by
  apply Flat.ext
  intro j
  rw [origin_eq j,get_put]

lemma project_origin (x : Ball p (X 0)) (hx : C.proj 0 x = 0) :
    C.fullProj 0 (put (origin J) x) = 0 := by
  apply Flat.ext
  intro j
  rw [origin_eq j,project,get_put,hx,map_zero]

lemma edge_origin (i : J) (x : Ball p (X 1)) :
    ∃ u, C.lower 0 u = put (origin J) (C.D 0 i x) := by
  let v (i : J) := above (origin J) i (notMem_empty i)
  refine ⟨put (v i) x,?_⟩
  apply Flat.ext
  intro j
  rw [origin_eq j,get_put,lower_apply,sum_eq_single i]
  · rw [edge_out _ _ _ (notMem_empty i)]
    have hh : parity ℂ_[p] i (origin J).val = 1 := by simp [parity,origin]
    rw [hh,one_smul,get_put]
  · intro k _ hk
    have he : v k ≠ v i := by
      intro he
      apply hk
      have he' := congrArg Subtype.val he
      simpa [v,above_val,origin] using he'
    rw [edge_out _ _ _ (notMem_empty k),get_other he,map_zero,smul_zero]
  · intro hi
    exact (hi (mem_univ _)).elim

abbrev baseK : Submodule ℂ_[p] (Ball p (Whole J X 0)) :=
  coinvariants (C.lower 0).toLinearMap (C.fullProj 0)

lemma baseK_closed : IsClosed (C.baseK : Set (Ball p (Whole J X 0))) := isClosed_closure

abbrev baseSpace := Ball p (Whole J X 0) ⧸ C.baseK

def baseF : Ball p (X 0) →L[ℂ_[p]] C.baseSpace :=
  C.baseK.mkQL.comp (put (origin J))

lemma baseF_onto : Function.Surjective C.baseF := by
  intro y
  obtain ⟨x,rfl⟩ := C.baseK.mkQ_surjective y
  refine ⟨get (origin J) x,?_⟩
  change C.baseK.mkQ (put (origin J) (get (origin J) x)) = _
  rw [put_origin]

lemma baseF_zero (x : Ball p (X 0)) (hx : C.proj 0 x = 0) : C.baseF x = 0 := by
  change C.baseK.mkQ (put (origin J) x) = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine Submodule.le_topologicalClosure _ ?_
  exact Submodule.mem_sup_right (C.project_origin x hx)

lemma baseF_edge (i : J) (x : Ball p (X 1)) : C.baseF (C.D 0 i x) = 0 := by
  change C.baseK.mkQ (put (origin J) (C.D 0 i x)) = 0
  obtain ⟨u,hu⟩ := C.edge_origin i x
  rw [← hu,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine Submodule.le_topologicalClosure _ ?_
  exact Submodule.mem_sup_left ⟨u,rfl⟩

end Data
end GpFruit.Nuclear.Cube

open GammaProg
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Bridge Rank.Tate
variable {p d k r : ℕ} [Fact p.Prime] {A B V : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)

lemma of_model_edges (F : Sheet p A B 0 →L[ℂ_[p]] V)
    (hp : ∀ x, project e p B 0 x = 0 → F x = 0)
    (he : ∀ i x, F (modelDiff A hb S 0 i x) = 0) : Witness e hb S S.scalar F := by
  refine ⟨hp,?_⟩
  have hk (x : Sheet p A B 0) : F (trim p A B 0 x) = F x := by
    rw [← sub_eq_zero,← map_sub]
    apply hp
    rw [map_sub,project_trim,sub_self]
  intro i x
  have h := he i x
  rw [modelDiff_apply A hb S (Nat.succ_le_succ (Nat.zero_le _)),map_sub,map_smul] at h
  change F (trim p A B 0 (startM A hb S (some i) x)) -
    S.scalar i • F (trim p A B 0 (startM A hb S none x)) = 0 at h
  rwa [hk,hk,sub_eq_zero] at h

variable [LinearOrder A] [LinearOrder (Option B)] (e' : A ≃ Fin d ⊕ Fin (r-d))

def Past (D : Stage p B) := ∃ S, S.Clear ∧ Move S D 2 1

theorem ground_via (hs : S.Past) (hr : Fintype.card B + 1 ≤ r)
    (C : Data p (Option B) (Letters B A))
    (hp : C.proj 0 = project e' p B 0) (he : C.D 0 = diff A hb S 0)
    {N : ℕ}
    (H : letI := C.baseK_closed
         ∀ T : Stage p B, ∀ F : Sheet p A B 0 →L[ℂ_[p]] C.baseSpace,
      Witness e' hb T T.scalar F → (∀ i, T.scalar i ≠ 0) →
      Nuclear.Within F.toLinearMap.range N) :
    Nuclear.Within (⊤ : Submodule ℂ_[p] C.baseSpace) N := by
  have hc := C.baseK_closed
  have ha := Fintype.card_congr e'
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at ha
  letI : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,ht,h⟩ := hs
  rw [← LinearMap.range_eq_top.mpr C.baseF_onto]
  refine convert_rank hb h C.baseF ?_ (H T _ ?_ (fun i =>
    (T.units (padicValSubring p).subtype ht i).ne_zero))
  · intro x
    erw [← sub_eq_zero,← map_sub]
    apply C.baseF_zero
    erw [hp,map_sub,project_trim,sub_self]
  apply of_model_edges
  · intro x hx
    apply C.baseF_zero
    erw [hp,convert_project,hx,map_zero]
    rfl
  intro i x
  change C.baseF (convertRows hb h A (modelDiff A hb T 0 i x)) = 0
  erw [convert_edge,← he]
  exact C.baseF_edge _ _


theorem ground_bound (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (C : Data p (Option B) (Letters B A))
    (hp : C.proj 0 = project e' p B 0) (he : C.D 0 = diff A hb S 0) :
    Nuclear.Within (⊤ : Submodule ℂ_[p] C.baseSpace)
      (Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1))) := by
  have hc := C.baseK_closed
  exact ground_via hb S e' hs hr C hp he (fun _ _ hw hv => hw.h0 hv hr hd)

theorem positive_bound (hs : S.Past) (hr : Fintype.card B + 1 ≤ r) (hd : d < Fintype.card B)
    (C : Data p (Option B) (Letters B A))
    (hp : C.proj 0 = project e' p B 0) (he : C.D 0 = diff A hb S 0)
    {R : ℝ} (hR : 0 < R) (hl : C.High false R) (hq : C.High true R)
    (s : Finset ℂ_[p]) (h : ∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * R) :
    (∑ z ∈ s, (C.total.folded.localChain z).hdim) ≤
      Ranks.row (Fintype.card B+1) d (r-(Fintype.card B+1)) :=
  C.total.sum_hdim 0 (C.kill_rest none hR hl hq)
    (ground_bound hb S e' hs hr hd C hp he) s h
end Stage
end GpFruit
end
end

/- GPSubfamily -/
section
-- Adapted from DswStepPerturbedSawinSum/Complete by @xiao-qiu-qiu 10423e4295.

section
open Finset GammaDwork Equiv
open scoped Classical
noncomputable section
namespace GpFruit.Stage
open Thin.Ordered
open Nuclear.Cube (Integral bottom)
open Nuclear.Cube.Bridge (heights Letters)

def ExactRows : Prop :=
  ∀ {A B J K : Type} [Fintype A] [Fintype B] [Fintype J] [LinearOrder A] [LinearOrder J]
    [DecidableEq B] [Field K] {E : ℕ → Finset B} {α : B → K} {s : B → Kˣ}
    {ι : J ↪ Option B} {D : Model.Arrows E K J} {β : J → K} {ε h : ℕ},
    Fintype.card J = Fintype.card B → 1 ≤ Fintype.card B → Fintype.card B < Fintype.card A →
    h ≤ Fintype.card A - Fintype.card B → ε ≤ 1 → Rank.Line.Nodes α →
    Model.Valid E → Model.Correct E α s ι D → Model.Exact E D β A ε h

variable {p r m d k h t : ℕ} [Fact p.Prime] {A B K : Type} [Field K]
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A] [LinearOrder (Option B)]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)

omit [LinearOrder (Option B)] in
include hb in
theorem exact_subfamily {J : Type} [Fintype J] [LinearOrder J]
    (hj : Fintype.card J = Fintype.card B + 1)
    {α : B → K} {s : B → Kˣ} {ι : J ↪ Option B}
    {D : Model.Arrows (Sigil.shelves B) K J} {β : J → K}
    (h : ExactRows) (hr : Fintype.card B < Fintype.card A) (ha : Rank.Line.Nodes α)
    (hc : Model.Correct (Sigil.shelves B) α s ι D) (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt D β A side (Fintype.card A - Fintype.card B) := by
  intro j l hl
  have hv : Model.Valid (Sigil.shelves B) := fun _ _ ht => shelf_legal ht
  have he : bottom side ≤ 1 := by cases side <;> simp [bottom]
  exact h (Nuclear.Cube.Bridge.card_rest hj j) hb hr hl he ha hv
    (Nuclear.Cube.Bridge.correct_restrict hc j)

theorem exact_on (φ : padicValSubring p →+* K) (hc : S.Clear) (h : ExactRows)
    (hr : Fintype.card B < Fintype.card A) (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt (stencil hb S φ) (fun i => (S.units φ hc i:K)) A side (Fintype.card A - Fintype.card B) := by
  exact exact_subfamily hb Fintype.card_option h hr (Fiber.Symbol.alpha_nodes φ S)
    (stencil_correct hb S φ) side

theorem exact_bound (a : Option B ≃ Fin m) (φ : padicValSubring p →+* K)
    (hc : S.Clear) (h : ExactRows) (hr : Fintype.card A = r) (hu : Fintype.card B < r)
    (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt (stencil hb S φ) (fun i => (S.units φ hc i:K)) A side (r-m+1) := by
  have hm := Fintype.card_congr a
  rw [Fintype.card_option,Fintype.card_fin] at hm
  rw [show r-m+1 = Fintype.card A - Fintype.card B by omega]
  exact exact_on hb S φ hc h (by omega) side

omit [LinearOrder A] in
theorem integ : Integral (modelStill e hb S) (heights B A) := edgeIntegral hb S rfl

omit [LinearOrder A] in
theorem adequate (φ : padicValSubring p →+* K) (hc : S.Clear) (H : ℕ) :
    Nuclear.Cube.Bridge.Agree (integ e hb S) φ (stencil hb S φ) (fun i => (S.units φ hc i:K)) H :=
  stage_agree hb S φ rfl _ hc H

theorem symbols (a : Option B ≃ Fin m) (hc : S.Clear) (h : ExactRows)
    (hr : Fintype.card A = r) (hu : Fintype.card B < r) (side : Bool)
    (ht : bottom side ≤ t) (hm : t+1 ≤ Fintype.card (Option B)) :
    (integ e hb S).Symbols side t (r-m+1) :=
  Nuclear.Cube.Bridge.symbols _ Fintype.card_option (adequate e hb S (padicRed p) hc _)
    (exact_bound hb S a (padicRed p) hc h hr hu side) ht hm

end GpFruit.Stage
end
end
/- Complete -/
section
open scoped Classical
namespace GpFruit

theorem ordered_exact : Stage.ExactRows := by
  intro A B J K _ _ _ _ _ _ _ E α s ι D β ε h hj _ hr hh hε ha hE hc
  exact Thin.Ordered.Model.deleted_exact E hE α ha s ι β D hc hj hr.le hε hh
end GpFruit
end
end

/- High -/
section
-- Strengthen high_symbols and ride_paid from DswStepPerturbedSawinSum by
-- @xiao-qiu-qiu 10423e4295. Use the full allowed radius at every length.

noncomputable section
open Finset GammaDwork Equiv Module
open scoped Classical
namespace GpFruit
def radius (p s : ℕ) := ((Raw.Canonical.rate p)^(s+2))⁻¹

lemma radius_pos (p s : ℕ) [Fact p.Prime] : 0 < radius p s :=
  inv_pos.mpr (pow_pos (Raw.Canonical.rate_pos p) _)

namespace Nuclear.Cube.Transport
open Rank.Tate
variable {p s t n m : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {side : Bool}
    {C E H : Data p J X} {F G : Transport p J X} {w : Heights X}

theorem Chain.sharp (hc : F.Chain C E) (A : Integral E w)
    (hs : A.Symbols side t (s+1))
    (ht : ∀ I : Finset J, I.card = t+1 → Travel (Raw.Canonical.rate p) (w.h (t+1)) (F.T (t+1) I)) :
    F.High C E side t (radius p s) := by
  obtain ⟨S⟩ := A.contraction hs
  exact hc.high S (A.norm side (t+1)) (A.norm side t) (radius_pos p s)
    ((w.initial J side (t+1) (s+1)).row_bound (F.travel side (t+1) ht)
      (Raw.Canonical.rate_pos p).le (Raw.Canonical.rate_lt_one p).le (radius_pos p s)
      (mul_inv_cancel₀ (pow_pos (Raw.Canonical.rate_pos p) (s+2)).ne').le)

lemma High.concat {r : ℝ} (f : F.High C E side t (r^n)) (g : G.High E H side t (r^m)) :
    (F.comp G).High C H side t (r^(n+m)) := by
  unfold High
  have he : 1/r^(n+m) = 1/r^m * (1/r^n) := by
    rw [pow_add,one_div,one_div,one_div,mul_inv,mul_comm]
  rw [cut_comp,cut_comp,he]
  exact g.comp f

lemma closed_high {R : ℝ}
    (h : ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → F.High C C side t R)
    (hπ : F.π = C.π)
    (ht : ∀ t (I : Finset J), I.card = t → F.T t I = C.T t I) :
    C.High side R := by
  have he : ∀ t, F.cut side t = C.cutOp side t := cut_ext (G := C.action) hπ ht side
  intro t ht' hm
  have hh := h t ht' hm
  unfold High at hh
  rw [he,he] at hh
  exact hh

end Nuclear.Cube.Transport

namespace Stage
open Nuclear.Cube (Data Transport bottom)
variable {p t r n m k d : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A] [LinearOrder (Option B)]
variable {S D : Stage p B} {π : Perm (Option B)}
variable (e : A ≃ Fin d ⊕ Fin k) (hp : 2 ≤ p) (hb : 1 ≤ Fintype.card B) (a : Option B ≃ Fin m)

include a in
theorem journey (hr : Fintype.card A = r) (hu : Fintype.card B < r) (side : Bool)
    (h : Steps S D n π) (hc : S.Clear)
    (ht : bottom side ≤ t) (hm : t+1 ≤ Fintype.card (Option B)) :
    (ride hp hb A S D n π).High (still e hb S) (still e hb D) side t (radius p (r-m)^n) := by
  induction h with
  | @unit S D π h =>
    rw [pow_one]
    refine (ride_chain e hp hb (Steps.unit h)).improved (n:=r-m+2) (integ e hb D)
      ?_ (diff_near A hb D) (diff_tilt A hb D (t+1)) (fun _ hi => transfer_cost A hp hb h hi)
    intro k hk
    exact Nuclear.Cube.Bridge.symbols _ Fintype.card_option
      (adequate e hb D (padicRed p) (h.clear hc) k)
      (fun j l hl => exact_bound hb D a (padicRed p) (h.clear hc) ordered_exact hr hu
        side j l (by omega)) ht hm
  | @join S D H π τ n b f g ih iu =>
    let _ : NeZero n := ⟨f.pos.ne'⟩
    let _ : NeZero b := ⟨g.pos.ne'⟩
    rw [ride_comp hp hb f.move g.move]
    exact (ih hc).concat (iu (f.move.clear hc))

include a in
theorem high [NeZero n] (hr : Fintype.card A = r) (hu : Fintype.card B < r) (side : Bool)
    (h : Steps S S n π) (hc : S.Clear) :
    (cube e hp hb h).High side (radius p (r-m)^n) := by
  refine Transport.closed_high (F:=ride hp hb A S S n π) ?_ rfl (fun _ _ _ => rfl)
  intro t ht hm
  exact journey e hp hb a hr hu side h hc ht hm
end Stage
end GpFruit
end
end

/- Peak -/
section
noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open GpFruit GpFruit.Nuclear GpFruit.Pivot GammaProg.Freq
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime] [NeZero b]
variable {τ : Perm (Fin (t+1))} {x y : Fin (t+1) → Bar p}

lemma sign_norm (p : ℕ) [Fact p.Prime] (τ : Perm (Fin (t+1))) (n : ℕ) :
    ‖sign p τ n‖ = 1 := by
  have h : ‖((Perm.sign τ:ℤ):ℂ_[p])‖ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with h|h <;> simp [h]
  rw [sign,Marked.twist,norm_mul,norm_pow,h,one_pow,one_mul]

lemma sign_ne (p : ℕ) [Fact p.Prime] (τ : Perm (Fin (t+1))) (n : ℕ) :
    sign p τ n ≠ 0 := norm_pos_iff.mp (by rw [sign_norm];norm_num)

def Limited (p b s : ℕ) [Fact p.Prime] (z : ℂ_[p]) := 1 < ‖z‖ * GpFruit.radius p s ^ b

omit [NeZero b] in
lemma Limited.ne {z : ℂ_[p]} (h : Limited p b s z) : z ≠ 0 := by
  rintro rfl
  norm_num [Limited] at h

variable [LinearOrder (Positions n d)] [LinearOrder (Option (Fin t))]

omit [LinearOrder (Positions n d)] in
lemma cardPos (hd : d ≤ n) : Fintype.card (Positions n d) = n := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

lemma prior_stage (h : Regular b τ x y) :
    Stage.Past (place h.distinct y 0) := by
  let π := rotate τ
  let k := orderOf π * 2
  have hk : 2 ≤ b*k := by
    have hb := NeZero.pos b
    have hm := orderOf_pos π
    unfold k
    exact (show 2 ≤ orderOf π*2 by omega).trans (Nat.le_mul_of_pos_left _ hb)
  have hm := (place_cycle h.based).move.repeat k
  rw [show rotate τ ^ k = 1 by change π ^ (orderOf π * 2) = 1;rw [pow_mul,pow_orderOf_eq_one,one_pow]] at hm
  let j := b*k-2
  have he : j + 2 = b*k := Nat.sub_add_cancel hk
  refine ⟨place h.distinct y j,place_clear h.distinct h.units j,?_,?_⟩
  · intro i l
    have hv := hm.1 i l
    rw [place_site,Raw.evolve] at hv
    rw [place_site,Raw.evolve,show (place h.distinct y j).coeff = Raw.evolve (site x) j from rfl,
      Raw.evolve,← pow_mul,← pow_add,he]
    exact hv
  intro i
  rw [show (place h.distinct y j).β i = values y i ^ p^j from rfl,← pow_mul,← pow_add,he]
  have hv := hm.2 i
  rw [place_values] at hv
  rw [place_values]
  exact hv

lemma low_mass (h : Regular b τ x y) (hp : 2 ≤ p) (ht : 1 ≤ Fintype.card (Fin t))
    (hd : d < t) (hn : t+1 ≤ n)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * GpFruit.radius p (n-(t+1))^b) :
    (∑ z ∈ u, ((period n d hp ht h).localChain z).hdim) ≤ Ranks.row (t+1) d (n-(t+1)) := by
  let C := Stage.cube (Equiv.refl (Positions n d)) hp ht (place_cycle h.based)
  have hc := place_clear h.distinct h.units 0
  have ha := Fintype.equivFinOfCardEq (show Fintype.card (Option (Fin t)) = t+1 by simp)
  have hh (side) : C.High side (GpFruit.radius p (n-(t+1))^b) :=
    Stage.high _ hp ht ha (cardPos (show d ≤ n by omega)) (by simpa using hn)
      side (place_cycle h.based) hc
  have h0 := Stage.positive_bound ht (place h.distinct y 0)
    (r:=n) (d:=d) (Equiv.refl (Positions n d)) (prior_stage h) (by simpa) (by simpa) C rfl rfl
    (pow_pos (GpFruit.radius_pos _ _) _) (hh false) (hh true) u hu
  rw [Fintype.card_fin] at h0
  exact h0

theorem low_plus (h : Regular b τ x y) (hp : 2 ≤ p)
    (hd : d < t) (hn : t+1 ≤ n)
    (u : Finset ℂ_[p]) (hu : ∀ z ∈ u, Limited p b (n-(t+1)) z)
    {r : Finset ℂ_[p]} {a c : ℂ_[p] → ℕ} (hd₀ : PowerData (signal b n d τ x y) r a c)
    (hr : u ⊆ r) : (∑ z ∈ u,a z) ≤ Ranks.row (t+1) d (n-(t+1)) := by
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
  have hm := low_mass (d:=d) h hp ht hd hn _ hl
  rw [sum_image hf.injOn] at hm
  refine le_trans (sum_le_sum fun z hz => ?_) hm
  rw [((signed h hp ht hd (by omega : d < n)).orders hd₀ (hr hz)).1,scale_dim,scale_dim]
  exact (period n d hp ht h).local_euler (mul_ne_zero (inv_ne_zero (hu z hz).ne) (sign_ne _ _ _))
end Labels
end GammaProg
end
end
