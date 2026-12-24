import Conjectures.Goldbach.DswStepGammaProgression.Origin

/- Variant -/
section
-- Adapted from DswStepPerturbedSawinSum by @xiao-qiu-qiu 10423e4295.

noncomputable section
open Finset GammaDwork Equiv GammaProg.RH GammaProg.RH.Toric
open scoped Classical
namespace GpFruit.Stage
open Nuclear Nuclear.Cube Nuclear.Cube.Flat GammaProg GammaProg.Stairs GammaProg.Joint
open Nuclear.Cube.Bridge (Letters heights measure)
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B]
variable (A : Type) [Fintype A] (hb : 1 ≤ Fintype.card B) (S : Stage p B)

def scaled (b : ℂ_[p]) (t : ℕ) (i : Option B) : Maps p A B (t+1) t :=
  if ht : t+1 ≤ Fintype.card B+1 then
    modelLane A hb S ht (some i) - (b * S.scalar i) • modelLane A hb S ht none
  else 0

lemma scaled_apply (b : ℂ_[p]) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Sheet p A B (t+1)) :
    scaled A hb S b t i x =
      modelLane A hb S ht (some i) x - (b * S.scalar i) • modelLane A hb S ht none x := by
  rw [scaled,dite_eq_left ht]
  rfl

theorem scaled_comm (b : ℂ_[p]) (t : ℕ) (i j : Option B) (x : Sheet p A B (t+2)) :
    scaled A hb S b t i (scaled A hb S b (t+1) j x) = scaled A hb S b t j (scaled A hb S b (t+1) i x) := by
  by_cases ht : t+2 ≤ Fintype.card B+1
  · have hl : t+1 ≤ Fintype.card B+1 := by omega
    simp only [scaled_apply A hb S b hl,scaled_apply A hb S b ht,map_sub,map_smul,smul_sub]
    rw [modelLane_comm A hb S ht (some i) (some j),modelLane_comm A hb S ht (some i) none,
      modelLane_comm A hb S ht none (some j),smul_comm (b * S.scalar i) (b * S.scalar j)]
    abel
  have he (k) : scaled A hb S b (t+1) k = 0 := dite_eq_right ht
  rw [he,he,zero_apply,map_zero,map_zero]

lemma scaled_perm (b : ℂ_[p]) (t : ℕ) (i : Option B) (σ : Perm A) (x : Sheet p A B (t+1)) :
    permute A p B t σ (scaled A hb S b t i x) =
      scaled A hb S b t i (permute A p B (t+1) σ x) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [scaled_apply A hb S b ht,scaled_apply A hb S b ht,map_sub,map_smul,modelLane_perm,modelLane_perm]
  simp [scaled,ht]


lemma origin_step (ht : t+1 ≤ Fintype.card B+1) (i : Option B) :
    scaled A hb S 0 t i = modelLane A hb S ht (some i) := by
  rw [scaled,dite_eq_left ht,zero_mul,zero_smul,sub_zero]

lemma affine (b : ℂ_[p]) (t : ℕ) (i : Option B) :
    scaled A hb S b t i = scaled A hb S 0 t i -
      b • (scaled A hb S 0 t i - modelDiff A hb S t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [origin_step A hb S ht,scaled,dite_eq_left ht,modelDiff,dite_eq_left ht,sub_sub_cancel,mul_smul]
  simp only [scaled,modelDiff,dite_eq_right ht,sub_zero,smul_zero]

lemma origin_bounded (t : ℕ) (i : Option B) :
    Bounded (measure B A (t+1)) (measure B A t) (scaled A hb S 0 t i) := by
  by_cases ht : t+1 ≤ Fintype.card B+1
  · rw [origin_step A hb S ht]
    exact modelLane_bounded A hb S ht _
  rw [scaled,dite_eq_right ht]
  exact ⟨fun _ _ => by change ‖(0:ℂ_[p])‖ ≤ 1;simp,fun _ _ _ => rfl⟩

variable {A} [LinearOrder (Option B)] (e : A ≃ Fin d ⊕ Fin l)

lemma scaled_proj (b : ℂ_[p]) (t : ℕ) (i : Option B) (x : Sheet p A B (t+1)) :
    project e p B t (scaled A hb S b t i x) = scaled A hb S b t i (project e p B (t+1) x) := by
  simp only [project,Nuclear.average_apply,acting_apply,scaled_perm,map_smul,map_sum]

def family (b : ℂ_[p]) : Data p (Option B) (Letters B A) :=
  Data.resting (scaled A hb S b) (project e p B)
    (scaled_comm A hb S b) (fun _ => project_idem e) (scaled_proj hb S e b)

lemma family_one : family hb S e 1 = modelStill e hb S := by
  have he : scaled A hb S 1 = modelDiff A hb S := by
    funext t i
    simp only [scaled,modelDiff,one_mul]
  simp only [family,modelStill,Data.resting,he]

def family_zero : Integral (family hb S e 0) (heights B A) :=
  ⟨origin_bounded A hb S⟩

def baseD (t : ℕ) := Body.integral (family_zero hb S e) t
def gradD (t : ℕ) := Body.integral (edgeIntegral hb S (C:=modelStill e hb S) rfl) t

lemma base_eq (t : ℕ) :
    Rank.Tate.extend (baseD hb S e t) = (family hb S e 0).lower t := Body.recover _ _

lemma grad_eq (t : ℕ) :
    Rank.Tate.extend (gradD hb S e t) = (modelStill e hb S).lower t := Body.recover _ _

lemma initial_input (t : ℕ) (ht : t+1 ≤ Fintype.card B+1) (i : Option B)
    (x : Letters B A (t+1)) :
    Rank.Tate.includeFinite (Bridge.arrow (family_zero hb S e) t i (Rank.Tate.unitVec _ x)) =
      trim p A B t (Rank.Tate.includeFinite (plainEntry A hb S ht (some i) (Rank.Tate.unitVec _ x))) := by
  have he : Rank.Tate.extend (Bridge.arrow (family_zero hb S e) t i) = scaled A hb S 0 t i :=
    Bounded.recover _ _
  erw [← Rank.Tate.extend_basis (Bridge.arrow (family_zero hb S e) t i) x,he,
    origin_step A hb S ht,plainEntry_apply]
  rfl

theorem origin_agree {K : Type} [Field K] (φ : padicValSubring p →+* K) (H : ℕ) :
    Bridge.Agree (family_zero hb S e) φ (stencil hb S φ) 0 H := by
  intro t ht i x _
  have hh := Nat.succ_le_succ ht
  rw [Thin.Ordered.Model.edge,LinearMap.sub_apply,LinearMap.smul_apply,Pi.zero_apply,zero_smul,sub_zero]
  change Thin.Ordered.Model.Vanishes _ _ (_ -
    Thin.Ordered.Model.lift _ _ _ (inked hb S φ t (some i)) (Rank.Tate.unitVec K x))
  rw [← plainEntry_top A hb S φ hh]
  cases t with
  | zero => exact Silent.Tate.portion_vanish φ _ _ (initial_input hb S e 0 hh i x) _
  | succ t =>
    have he : Bridge.arrow (family_zero hb S e) (t+1) i (Rank.Tate.unitVec _ x) =
        plainEntry A hb S hh (some i) (Rank.Tate.unitVec _ x) := by
      apply Finsupp.ext
      intro y
      apply Subtype.ext
      have eq := DFunLike.congr_fun (initial_input hb S e _ hh i x) y
      rw [← Rank.Tate.include_apply,← Rank.Tate.include_apply]
      exact eq
    rw [he,sub_self]
    rfl

theorem family_contraction (t : ℕ) :
    Nonempty (Contraction (initial A B (t+2)).height (initial A B (t+1)).height
      (initial A B t).height (baseD hb S e (t+1)) (baseD hb S e t)) :=
  Body.compatible Fintype.card_option (origin_agree hb S e (padicRed p))
    (Full.exact_all A (Fiber.Symbol.alpha_nodes (padicRed p) S)
      (Or.inr rfl) Fintype.card_option hb (Full.shelves_valid B)
      (stencil_correct hb S (padicRed p))) t

abbrev Room (A B : Type) [Fintype B] [LinearOrder (Option B)] (t : ℕ) :=
  Whole (Option B) (Letters B A) t

lemma affine_edge (I : Face (Option B) t) (i : Option B) (b : ℂ_[p])
    (x : Rank.Tate.Ball p (Room A B (t+1))) :
    (family hb S e b).edge I i x =
      (family hb S e 0).edge I i x -
      b • ((family hb S e 0).edge I i x - (modelStill e hb S).edge I i x) := by
  by_cases h : i ∈ I.val
  · rw [Data.edge_in _ _ _ h,Data.edge_in _ _ _ h,Data.edge_in _ _ _ h,
      sub_zero,smul_zero,sub_zero]
  have hd : (family hb S e b).D t i = (family hb S e 0).D t i -
      b • ((family hb S e 0).D t i - (modelStill e hb S).D t i) := affine A hb S b t i
  rw [Data.edge_out _ _ _ h,Data.edge_out _ _ _ h,Data.edge_out _ _ _ h,hd,
    sub_apply,smul_apply,sub_apply,smul_sub,smul_comm _ b,smul_sub]

def delta (t : ℕ) := (family hb S e 0).lower t - (modelStill e hb S).lower t

lemma affine_body (t : ℕ) (b : ℂ_[p]) (x : Rank.Tate.Ball p (Room A B (t+1))) :
    (family hb S e b).lower t x =
      (family hb S e 0).lower t x - b • delta hb S e t x := by
  apply Flat.ext
  intro I
  rw [delta,sub_apply,map_sub,map_smul,map_sub,Data.lower_apply,Data.lower_apply,
    Data.lower_apply]
  simp only [affine_edge hb S e (b:=b),sum_sub_distrib,← Finset.smul_sum]

lemma delta_square (t : ℕ) (x : Rank.Tate.Ball p (Room A B (t+2))) :
    (family hb S e 0).lower t (delta hb S e (t+1) x) +
      delta hb S e t ((family hb S e 0).lower (t+1) x) = 0 ∧
      delta hb S e t (delta hb S e (t+1) x) = 0 := by
  let D := (family hb S e 0).lower
  let E := delta hb S e
  let y := D t (E (t+1) x) + E t (D (t+1) x)
  let v := E t (E (t+1) x)
  have h (b : ℂ_[p]) (hb' : b ≠ 0) : y = b • v := by
    have he := (family hb S e b).lower_square t x
    rw [affine_body,affine_body hb S e (t+1) b,map_sub,map_sub,map_smul,map_smul,Data.lower_square] at he
    apply smul_right_injective _ hb'
    dsimp only [y,v,D,E]
    rw [smul_add]
    rw [smul_sub,zero_sub,sub_eq_zero] at he
    exact eq_of_sub_eq_zero (by rw [add_sub_assoc,← he,add_neg_cancel])
  have hv := h 1 one_ne_zero
  rw [one_smul] at hv
  have hu := h 2 (by norm_num)
  rw [two_smul,hv] at hu
  have ht := (add_left_cancel (show v + 0 = v + v by rwa [add_zero])).symm
  exact ⟨hv.trans ht,ht⟩

lemma delta_norm (t : ℕ) : ‖delta hb S e t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [delta,sub_apply,one_mul,← base_eq,← grad_eq]
  exact (Splice.nonarch _ _).trans (max_le (Splice.stiff (Rank.Tate.norm_extend _) _)
    (Splice.stiff (Rank.Tate.norm_extend _) _))

def chosen (t : ℕ) := Classical.choice (family_contraction hb S e t)
def liftD (t : ℕ) := Rank.Tate.extend (chosen hb S e t).up
def backD (t : ℕ) := Rank.Tate.extend (chosen hb S e t).down

theorem contract (t : ℕ) :
    Splice.Contract ((family hb S e 0).lower (t+1)) (delta hb S e (t+1))
      ((family hb S e 0).lower t) (delta hb S e t) (liftD hb S e t) (backD hb S e t) := by
  rw [← base_eq,← base_eq]
  apply (chosen hb S e t).analytic (delta_norm _ _ _ _) (delta_norm _ _ _ _) (Body.square _ _)
  · intro z
    rw [base_eq,base_eq]
    exact (delta_square hb S e t z).1
  exact fun z => (delta_square hb S e t z).2

def cutoff (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B]
    [LinearOrder (Option B)] (t n : ℕ) := (initial A B t).mask p n

lemma limit_delta (t n : ℕ) :
    (cutoff p A B t n).comp ((delta hb S e t).comp (cutoff p A B (t+1) n)) =
      (delta hb S e t).comp (cutoff p A B (t+1) n) := by
  let G := initial A B (t+1)
  let V := initial A B t
  have he := G.bounded V (A:=baseD hb S e t) (Body.lower _ _) n
  have hg := G.bounded V (A:=gradD hb S e t) (Body.lower _ _) n
  rw [base_eq] at he
  rw [grad_eq] at hg
  rw [delta,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
  exact congrArg₂ (· - ·) he hg

lemma keep_joint {I J : Type} {w : I → PosReal} {v : J → PosReal}
    {D : Arrow p w v} {H : Arrow p v w} {R : Joint.Endo p w} {P : Joint.Endo p v}
    (hd : P.comp (D.comp R) = D.comp R) (hh : R.comp (H.comp P) = H.comp P) :
    P.comp ((D.comp H).comp P) = (D.comp H).comp P := by
  apply ContinuousLinearMap.ext
  intro x
  have he : R (H (P x)) = H (P x) := DFunLike.congr_fun hh x
  have hw : P (D (R (H (P x)))) = D (R (H (P x))) := DFunLike.congr_fun hd _
  rw [he] at hw
  exact hw

open Splice
lemma up_cover (t n : ℕ) :
    (cutoff p A B (t+1) n).comp (((delta hb S e (t+1)).comp (liftD hb S e t)).comp
      (cutoff p A B (t+1) n)) =
    ((delta hb S e (t+1)).comp (liftD hb S e t)).comp (cutoff p A B (t+1) n) :=
  keep_joint (limit_delta hb S e (t+1) n)
    ((initial A B (t+1)).bounded (initial A B (t+2)) (chosen hb S e t).rises.lower n)

lemma down_cover (t n : ℕ) :
    (cutoff p A B t n).comp (((delta hb S e t).comp (backD hb S e t)).comp
      (cutoff p A B t n)) =
    ((delta hb S e t).comp (backD hb S e t)).comp (cutoff p A B t n) :=
  keep_joint (limit_delta hb S e t n)
    ((initial A B t).bounded (initial A B (t+1)) (chosen hb S e t).falls.lower n)

def thread {L : Type} (W : Poles.Window p L) (t : ℕ) :=
  vary W ((family hb S e 0).lower t) (delta hb S e t)

lemma one_gate {L : Type} (W : Poles.Window p L) (t n : ℕ)
    (gi : Poles.Window.BoundedInv
      (gauge W (((delta hb S e (t+1)).comp (liftD hb S e t)).comp (cutoff p A B (t+1) n))) 2)
    (gj : Poles.Window.BoundedInv
      (gauge W (((delta hb S e t).comp (backD hb S e t)).comp (cutoff p A B t n))) 2)
    {x : Sp p (cross W.w (flat (Room A B (t+1))))} (hx : thread hb S e W t x = 0) :
    ∃ z, ‖x - thread hb S e W (t+1) z‖ ≤
      2 * W.r * ‖x - up W (cutoff p A B (t+1) n) x‖ := by
  have he := (initial A B (t+1)).bounded (initial A B t) (A:=baseD hb S e t) (Body.lower _ _) n
  rw [base_eq] at he
  exact (contract hb S e t).vertical
    ⟨Floor.mask_norm _ _ _,Floor.idem _ _ _,up_cover hb S e t n,gi⟩
    ⟨Floor.mask_norm _ _ _,Floor.idem _ _ _,down_cover hb S e t n,gj⟩ he hx

end GpFruit.Stage
end
end

/- Corners -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg
open Poles Joint Poles.Window
variable {p Q : ℕ} [Fact p.Prime] {B I : Type} {w : I → PosReal}

structure Scene (p : ℕ) [Fact p.Prime] where
  labels : Type
  W : Window p labels

def Scene.Covers (F : Scene p) (t : Finset (Bar p)) : Prop :=
  F.W.Separated ∧ ∀ a ∈ t, ∃ b, F.W.z b = teichLift p a

def Available (P : Scene p → Prop) :=
  ∃ t : Finset (Bar p), 0 ∉ t ∧ ∀ᶠ r : ℝ in 𝓝 1, ∀ F, F.W.r = r → F.Covers t → P F

namespace Available

variable {P R : Scene p → Prop}

lemma monotone (h : Available P) (g : ∀ F, P F → R F) : Available R := by
  obtain ⟨t,ht,hq⟩ := h
  refine ⟨t,ht,?_⟩
  filter_upwards [hq] with r hr using fun F he hs => g F (hr F he hs)

lemma joint (h : Available P) (g : Available R) : Available fun F => P F ∧ R F := by
  obtain ⟨t,ht,hq⟩ := h
  obtain ⟨s,hs,hx⟩ := g
  refine ⟨t ∪ s,by simp [ht,hs],?_⟩
  filter_upwards [hq,hx] with r hr hg
  intro F he hf
  exact ⟨hr F he ⟨hf.1, fun a ha => hf.2 a (mem_union_left _ ha)⟩,
    hg F he ⟨hf.1,fun a ha => hf.2 a (mem_union_right _ ha)⟩⟩

lemma all {A : Type} [Fintype A] (P : A → Scene p → Prop) (h : ∀ i, Available (P i)) :
    Available fun F => ∀ i, P i F := by
  choose t ht hr using h
  refine ⟨univ.biUnion t,by simp [ht],?_⟩
  filter_upwards [eventually_all.mpr hr] with r he
  intro F hF hc i
  exact he i F hF ⟨hc.1,fun a ha => hc.2 _ (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩)⟩

lemma near {f : ℝ → Prop} (h : ∀ᶠ r in 𝓝 1, f r) :
    Available fun F : Scene p => f F.W.r := by
  refine ⟨∅,notMem_empty _,?_⟩
  filter_upwards [h] with r hr F he _
  rwa [he]

lemma invert {A : Joint.Endo p w} (h : ‖A‖ ≤ 1)
    (hf : FiniteDimensional ℂ_[p] A.toLinearMap.range) :
    Available fun F : Scene p => BoundedInv (Splice.gauge F.W A) 2 := by
  obtain ⟨l,hn,he⟩ := Roll.kill h hf
  obtain ⟨t,ht,b,_,_,_,hg⟩ := Affinoid.select l.toFinset
    (fun a ha => hn a (List.mem_toFinset.mp ha))
  have hp : ∀ᶠ r : ℝ in 𝓝 1, r^(2*l.length) < 2 :=
    ((continuousAt_id.pow (2*l.length)).tendsto).eventually (gt_mem_nhds (by simp))
  refine ⟨t,ht,?_⟩
  filter_upwards [hg,hp] with r hr hz
  rintro F rfl hs
  have fit (x) (hx : x ∈ l) : F.W.Fits x := by
    rcases hr F.W.large x (List.mem_toFinset.mpr hx) with h|⟨a,ha,hb⟩
    · exact .inl h
    obtain ⟨b,hh⟩ := hs.2 a.val a.property
    exact .inr ⟨b,ha,by rw [hh];exact hb⟩
  obtain ⟨V,hv,h₁,h₂⟩ := Roll.resolvent F.W h he hs.1 fit
  exact ⟨V,hv.trans hz.le,h₁,h₂⟩

end Available

end GammaProg

namespace GpFruit.Stage
open Nuclear.Cube GammaProg GammaProg.Stairs GammaProg.Joint GammaProg.Poles
variable {p t d l : ℕ} [Fact p.Prime] {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder (Option B)]
variable (hb : 1 ≤ Fintype.card B) (S : Stage p B) (e : A ≃ Fin d ⊕ Fin l)

def Boundaries (t n : ℕ) (F : Scene p) : Prop :=
  ∀ x : Sp p (cross F.W.w (flat (Room A B (t+1)))), thread hb S e F.W t x = 0 →
    ∃ z, ‖x - thread hb S e F.W (t+1) z‖ ≤
      2*F.W.r*‖x - Splice.up F.W (cutoff p A B (t+1) n) x‖

lemma cut_inv {I J : Type} (G : Floor I)
    {X : Arrow p (flat I) (flat J)} {Y : Arrow p (flat J) (flat I)}
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (n : ℕ) :
    Available fun F : Scene p =>
      Window.BoundedInv (Splice.gauge F.W ((Y.comp X).comp (G.mask p n))) 2 := by
  apply Available.invert _ (G.finite_comp _ _)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply mul_le_one₀ _ (norm_nonneg _) (G.mask_norm _ _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_one₀ hy (norm_nonneg _) hx)

theorem vertical_free (t n : ℕ) : Available (Boundaries hb S e t n) := by
  have h := contract hb S e t
  have hu := cut_inv (initial A B (t+1)) h.nh h.nC n
  have hv := cut_inv (initial A B t) h.nk h.nA n
  exact (hu.joint hv).monotone fun F hh _ hx => one_gate hb S e F.W t n hh.1 hh.2 hx

end GpFruit.Stage
end
end
