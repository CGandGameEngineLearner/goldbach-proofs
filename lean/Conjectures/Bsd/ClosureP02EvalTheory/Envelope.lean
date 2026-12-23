import Mathlib
import Conjectures.Bsd.ClosureP02DomChargeSpec
import Conjectures.Bsd.ClosureP02EvalTheory.State
 
/- Adapted and modified from openai/math, BSD/RADCOM/C04/Eval/Envelope.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Reworked for the verified SeedC03 structures. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core

class Filtration {W : Coh} (v : W.Place) : Prop extends Basics v where
  diamond {A X B D E : W.C.Ob} : SES A X B → SES D X E →
    ∃ R S T U, SES R A S ∧ SES T B U ∧ SES R D T ∧ SES S E U
  assoc {A B D X E : W.C.Ob} : SES A B D → SES B X E → ∃ Z, SES A X Z ∧ SES D Z E
  idSeq (X : W.C.Ob) : SES X X 0
  kRight {A X B : W.C.Ob} {s : ℝ} : SES A X B → v.Killed s X → v.Killed s B
  kLeft {s : ℝ} {X : W.C.Ob} : v.Killed s X → ∀ A, v.Killed s (A*X)
  seqL {A X B Z : W.C.Ob} : SES A X B → W.Bundle Z → SES (Z*A) (Z*X) (Z*B)
  seqR {A X B Z : W.C.Ob} : SES A X B → W.Bundle Z → SES (A*Z) (X*Z) (B*Z)
  subadd {L : W.C.Ob → ℝ} {A X B : W.C.Ob} : Semilength v L → SES A X B → v.Local X →
    ∀ Y, L (X*Y) ≤ L (A*Y) + L (B*Y)
  factor {L : W.C.Ob → ℝ} {X Z M : W.C.Ob} {p : W.C.Arr} :
    Semilength v L → p.On M Z → p.Epi → v.Local X → L (X*Z) ≤ L (X*M)
  defect {L : W.C.Ob → ℝ} {A X B : W.C.Ob} {s : ℝ} : Ray v L → SES A X B →
    v.Killed s X → ∀ Y, L (A * tail v s Y) ≤ L (X * Y) - L (B * Y)
  zeroMul {L : W.C.Ob → ℝ} : Ray v L → ∀ Y : W.C.Ob, L (0 * Y) = 0

variable {W : Coh} {v : W.Place} [Filtration v] {s : ℝ}
variable {A B X Y Z : W.C.Ob} {L : W.C.Ob → ℝ}

theorem Ray.middle (h : Ray v L) (ha : W.Bundle A) (hx : v.Local X) (Y : W.C.Ob) :
    L (X * A * Y) = W.r A * L (X * Y) := by
  rw [mul_assoc, Basics.swap h.toSemilength (Basics.mulR hx (A*Y)),
      mul_assoc, h.bundle ha (Basics.mulL hx Y),
      ← Basics.swap h.toSemilength (Basics.mulR hx Y)]

/-- Derivations of lower bounds on the additive, bundle-respecting
envelope of `X ↦ L (X * Z)`. Besides binary filtrations we allow
descent from bundle multiples. -/
inductive Bound (L : W.C.Ob → ℝ) (Z : W.C.Ob) : W.C.Ob → ℝ → Prop
  | leaf (U : W.C.Ob) : Bound L Z U (L (U*Z))
  | split {U V T a b} (ses : SES V U T)
      (l : Bound L Z V a) (r : Bound L Z T b) : Bound L Z U (a+b)
  | descend {M U a} (hb : W.Bundle M) (pos : 0 < W.r M)
      (p : Bound L Z (M*U) a) : Bound L Z U (a / W.r M)

def envelope (v : W.Place) (L : W.C.Ob → ℝ) (Z : W.C.Ob) :=
  trim v fun X => sSup {a | Bound L Z X a}

namespace Bound
variable (h : Ray v L) {r : ℝ}
include h

/-- Covering bound on any derivation. -/
theorem cover_bound {M} {p : W.C.Arr} (hb : W.Bundle M) (hp : p.On M Z) (ep : p.Epi)
    (b : Bound L Z X r) (hx : v.Local X) : r ≤ W.r M * L X := by
  induction b with
  | leaf X =>
    rw [← h.right hb hx]
    exact Filtration.factor h.toSemilength hp ep hx
  | split ses _ _ ih₁ ih₂ =>
    rw [← h.add ses hx, mul_add]
    exact add_le_add (ih₁ (ses.left hx)) (ih₂ (ses.right hx))

  | descend hm pos _ ih =>
    rw [div_le_iff₀ pos]
    refine (ih (Basics.mulL hx _)).trans ?_
    rw [h.bundle hm hx]
    exact le_of_eq (by ring)

theorem tensor (hb : W.Bundle B) (b : Bound L Z X r) (hx : v.Local X) :
    Bound L Z (X*B) (W.r B * r) := by
  induction b with
  | leaf X =>
    rw [← h.middle hb hx]
    exact leaf _
  | split ses _ _ ih₁ ih₂ =>
    rw [mul_add]
    exact .split (Filtration.seqR (v := v) ses hb) (ih₁ (ses.left hx)) (ih₂ (ses.right hx))
  | descend hm pos _ ih =>
    rw [← mul_div_assoc]
    exact .descend hm pos (by rw [← mul_assoc]; exact ih (Basics.mulL hx _))

theorem refine_sum (b : Bound L Z X r) (hx : v.Local X) (ses : SES A X B) :
    ∃ a c, Bound L Z A a ∧ Bound L Z B c ∧ r ≤ a+c := by
  induction b generalizing A B with
  | leaf X => exact ⟨_,_,.leaf _,.leaf _,Filtration.subadd h.toSemilength ses hx Z⟩
  | split ses' _ _ ih₁ ih₂ =>
    obtain ⟨_,_,_,_,left,right,row,col⟩ := Filtration.diamond (v := v) ses' ses
    obtain ⟨_,_,l₁,l₂,r₁⟩ := ih₁ (ses'.left hx) left
    obtain ⟨_,_,t₁,t₂,r₂⟩ := ih₂ (ses'.right hx) right
    exact ⟨_,_,.split row l₁ t₁, .split col l₂ t₂, by linarith⟩
  | descend hm pos _ ih =>
    obtain ⟨_,_,l,t,e⟩ := ih (Basics.mulL hx _) (Filtration.seqL (v := v) ses hm)
    exact ⟨_,_,.descend hm pos l,.descend hm pos t,
      by rw [← add_div]; exact div_le_div_of_nonneg_right e pos.le⟩

/-- The defect bound survives all derivations. -/
theorem defect (b : Bound L (tail v s Y) A r) (ses : SES A X B)
    (hx : v.Killed s X) : r ≤ L (X*Y) - L (B*Y) := by
  induction b generalizing X B with
  | leaf A => exact Filtration.defect h ses hx Y
  | split ses' _ _ ih₁ ih₂ =>
    obtain ⟨_,left,right⟩ := Filtration.assoc (v := v) ses' ses
    linarith [ih₁ left hx, ih₂ right (Filtration.kRight left hx)]

  | descend hm pos _ ih =>
    rw [div_le_iff₀ pos]
    refine (ih (Filtration.seqL (v := v) ses hm) (Filtration.kLeft hx _)).trans ?_
    have lx := (killedLocal hx)
    rw [mul_assoc, mul_assoc, h.bundle hm (Basics.mulR lx Y),
      h.bundle hm (Basics.mulR (ses.right lx) Y), ← mul_sub]
    exact (mul_comm _ _).le

theorem le (b : Bound L Z X r) (hx : v.Local X) : r ≤ envelope v L Z X := by
  rw [envelope, trim_eq hx]
  obtain ⟨p,t,hb,ep⟩ := W.exists_cover Z
  exact le_csSup ⟨_,fun _ b' => cover_bound h hb ⟨rfl,t⟩ ep b' hx⟩ b

end Bound

namespace Envelope

theorem le {c : ℝ} (hx : v.Local X)
    (hb : ∀ ⦃r⦄, Bound L Z X r → r ≤ c) : envelope v L Z X ≤ c := by
  rw [envelope, trim_eq hx]
  exact csSup_le ⟨_,Bound.leaf _⟩ (fun _ b => hb b)

variable (h : Ray v L)
include h

theorem dominated (Z : W.C.Ob) :
    ∃ c, 0 ≤ c ∧ ∀ X, envelope v L Z X ≤ c * L X := by
  obtain ⟨p,t,hb,ep⟩ := W.exists_cover Z
  refine ⟨_, rank_nn W p.src, fun X => ?_⟩
  by_cases hx : v.Local X
  · exact le hx fun _ b => b.cover_bound h hb ⟨rfl,t⟩ ep hx
  · rw [envelope, trim_off hx, h.off hx, mul_zero]

theorem sandwich (hx : v.Killed s X) (Y) :
    L (X * tail v s Y) ≤ envelope v L (tail v s Y) X ∧
      envelope v L (tail v s Y) X ≤ L (X*Y) := by
  refine ⟨(Bound.leaf X).le h (killedLocal hx), le (killedLocal hx) fun _ b => ?_⟩
  simpa [Filtration.zeroMul h] using b.defect h (Filtration.idSeq (v := v) X) hx

theorem semilength (Z : W.C.Ob) : Semilength v (envelope v L Z) where
  off := fun _ => trim_off
  nonneg X := by
    by_cases hx : v.Local X
    · exact (h.nonneg _).trans ((Bound.leaf X).le h hx)
    · exact (trim_off hx).ge
  add := by
    intro A X B ses hx
    have la := ses.left hx
    have lb := ses.right hx
    apply le_antisymm
    · rw [← le_sub_iff_add_le]
      refine le la fun _ b => ?_
      rw [le_sub_comm]
      exact le lb fun _ b' =>
        le_sub_iff_add_le'.mpr ((Bound.split ses b b').le h hx)
    · refine le hx fun _ b => ?_
      obtain ⟨_,_,b₁,b₂,e⟩ := b.refine_sum h hx ses
      exact e.trans (add_le_add (b₁.le h la) (b₂.le h lb))

theorem ray (Z : W.C.Ob) : Ray v (envelope v L Z) where
  toSemilength := semilength h Z
  bundle := by
    intro A X ha hx
    rcases (rank_nn W A).eq_or_lt with e|pos
    · rw [← e, zero_mul]
      obtain ⟨_,_,d⟩ := dominated h Z
      refine le_antisymm ((d _).trans ?_) ((semilength h Z).nonneg _)
      rw [h.bundle ha hx, ← e, zero_mul, mul_zero]
    · apply le_antisymm
      · exact le (Basics.mulL hx A) fun _ b =>
          (div_le_iff₀' pos).mp ((Bound.descend ha pos b).le h hx)
      · rw [Basics.swap (semilength h Z) (Basics.mulL hx A), ← le_div_iff₀' pos]
        exact le hx fun _ b => (le_div_iff₀' pos).mpr
          ((b.tensor h ha hx).le h (Basics.mulR hx A))

end Envelope

/-- Every extreme state crosses (given extremality in proportionality form). -/
theorem IsState.crosses (h : IsState v L)
    (prop : ∀ (G : W.C.Ob → ℝ), Ray v G →
      (∃ c, 0 ≤ c ∧ ∀ X, G X ≤ c * L X) →
      ∃ k, ∀ X, G X = k * L X) :
    v.Crosses L := by
  intro s X Y hs hx _
  let Z := tail v s Y
  obtain ⟨k,eq⟩ := prop _ (Envelope.ray h.toRay Z) (Envelope.dominated h.toRay Z)
  have a := Envelope.sandwich h.toRay hx Y
  have b := Envelope.sandwich h.toRay (Basics.kt (v := v) hs.le) Y
  rw [eq] at a b
  rw [h.tape hs.le] at b

  have swap : s * (k * L X) = L X * (k * s) := by ring
  exact ⟨(mul_le_mul_of_nonneg_left a.1 hs.le).trans
      (swap.le.trans (mul_le_mul_of_nonneg_left b.2 (h.nonneg X))),
    (mul_le_mul_of_nonneg_left b.1 (h.nonneg X)).trans
      (swap.ge.trans (mul_le_mul_of_nonneg_left a.2 hs.le))⟩

/-! ## Convexity and compactness -/

open Set

def crossing (v : W.Place) : Set (W.C.Ob → ℝ) :=
  states v ∩ {L | v.Crosses L}

omit [Filtration v] in
theorem IsState.combo {G} (h : IsState v L) (g : Ray v G) (a b : ℝ)
    (nn : ∀ X, 0 ≤ a * L X + b * G X)
    (norm : a + b * G (v.tape 1) = 1) :
    IsState v (fun X => a * L X + b * G X) where
  nonneg := nn
  off _ nx := by rw [h.off nx, g.off nx]; ring
  add _ _ _ ses hx := by rw [← h.add ses hx, ← g.add ses hx]; ring
  bundle _ _ ha hx := by rw [h.bundle ha hx, g.bundle ha hx]; ring
  norm := by rw [h.norm, mul_one, norm]

omit [Filtration v] in
theorem convex_states (v : W.Place) : Convex ℝ (states v) := by
  intro L h G g a b ha hb eq
  change IsState v L at h
  change IsState v G at g
  exact h.combo g.toRay a b
    (fun X => add_nonneg (mul_nonneg ha (h.nonneg X)) (mul_nonneg hb (g.nonneg X)))
    (by rw [g.norm, mul_one, eq])

theorem extreme_subset (v : W.Place) [Filtration v] :
    (states v).extremePoints ℝ ⊆ crossing v := by
  intro L ext
  have h : IsState v L := ext.1
  refine ⟨h,h.crosses ?_⟩
  intro G g dom
  obtain ⟨c,hc,dom⟩ := dom
  let u := (c + 1)⁻¹
  let k := G (v.tape 1)
  have up : 0 < u := by unfold u; positivity
  have kp : 0 ≤ k := g.nonneg _
  have kc : k ≤ c := by simpa [h.norm] using dom (v.tape 1)
  have uc : u*c ≤ 1 := by
    have : u * (c+1) = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  have uk := mul_le_mul_of_nonneg_left kc up.le
  let P := fun X => (1-u*k)*L X + u*G X
  let N := fun X => (1+u*k)*L X + -u*G X
  have hp : P ∈ states v :=
    h.combo g _ _ (fun X => add_nonneg
      (mul_nonneg (by linarith) (h.nonneg X)) (mul_nonneg up.le (g.nonneg X)))
      (by unfold k; ring)
  have hn : N ∈ states v := by
    refine h.combo g (1+u*k) (-u) ?_ (by unfold k; ring)
    intro X
    have h1 := mul_le_mul_of_nonneg_left (dom X) up.le
    have h2 := mul_le_mul_of_nonneg_right uc (h.nonneg X)
    have h3 := mul_nonneg (mul_nonneg up.le kp) (h.nonneg X)
    linarith
  have eq : P = L := by
    apply ext.2 hp hn
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext X
    change (1/2)*P X + (1/2)*N X = L X
    unfold P N
    ring
  refine ⟨k,fun X => mul_left_cancel₀ up.ne' ?_⟩
  have e := congrFun eq X
  unfold P at e
  linarith

open Filter Topology

omit [Filtration v] in
theorem closed_states (v : W.Place) : IsClosed (states v) := by
  rw [isClosed_iff_frequently]
  intro L fr
  change ∃ᶠ G in 𝓝 L, IsState v G at fr
  have t (X) := (continuous_apply X).tendsto L
  exact {
    nonneg := fun X => le_of_tendsto_of_tendsto_of_frequently
      tendsto_const_nhds (t X) (fr.mono fun _ g => g.nonneg X)
    off := fun X nx => tendsto_nhds_unique_of_frequently_eq
      (t X) tendsto_const_nhds (fr.mono fun _ g => g.off nx)
    add := fun A X B ses hx => tendsto_nhds_unique_of_frequently_eq
      ((t A).add (t B)) (t X) (fr.mono fun _ g => g.add ses hx)
    bundle := fun A X ha hx => tendsto_nhds_unique_of_frequently_eq
      (t _) ((t X).const_mul _) (fr.mono fun _ g => g.bundle ha hx)
    norm := tendsto_nhds_unique_of_frequently_eq
      (t _) tendsto_const_nhds (fr.mono fun _ g => g.norm)
  }

theorem compact_states (v : W.Place) [Filtration v] : IsCompact (states v) := by
  choose M h using states_bounded v
  refine (isCompact_pi_infinite (s := fun X => Icc 0 (M X))
    (fun _ => isCompact_Icc)).of_isClosed_subset (closed_states v) ?_
  exact fun _ g X => ⟨(show IsState v _ from g).nonneg X, h X g⟩

theorem compact_crossing (v : W.Place) [Filtration v] : IsCompact (crossing v) := by
  apply (compact_states v).inter_right
  rw [isClosed_iff_frequently]
  intro L fr s X Y hs hx hy
  change ∃ᶠ G in 𝓝 L, v.Crosses G at fr
  have t (A) := (continuous_apply A).tendsto L
  exact ⟨le_of_tendsto_of_tendsto_of_frequently
      ((t _).const_mul s) ((t X).mul (t _)) (fr.mono fun _ g => (g hs hx hy).1),
    le_of_tendsto_of_tendsto_of_frequently
      ((t X).mul (t _)) ((t _).const_mul s) (fr.mono fun _ g => (g hs hx hy).2)⟩

theorem ordinary_hull (v : W.Place) [Filtration v] :
    ordinary v ∈ closure (convexHull ℝ (crossing v)) := by
  apply closure_mono (convexHull_mono (extreme_subset v))
  rw [closure_convexHull_extremePoints (compact_states v) (convex_states v)]
  exact ordinary_state v


end EvalReduction.Core
