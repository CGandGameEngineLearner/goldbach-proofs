import Mathlib
import Conjectures.Bsd.ClosureShaStarEuclidGoalV1

noncomputable section

namespace ShaStarGoalProofAux

open scoped Classical
open Conjectures.Bsd.ShaStarEuclidGoalV1
open Conjectures.Bsd.ShaAvInitialBaseV1
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.EllipticRank.Star

private def duo {P Q : Type} (x : P) (y : Q) : WithLp 2 (P × Q) := WithLp.toLp 2 (x, y)

private lemma duo_dist {P Q : Type} [MetricSpace P] [MetricSpace Q] (x y : WithLp 2 (P × Q)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by simp), Real.sqrt_eq_rpow]
    norm_num
  rw [h, Real.sq_sqrt (by positivity)]

private lemma duo_sq {P Q : Type} [MetricSpace P] [MetricSpace Q]
    (x x' : P) (y y' : Q) :
    dist (duo x y) (duo x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  duo_dist (duo x y) (duo x' y')

private def pricePull {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) (f : T → S) : Price (fun s => W (s.image f)) v where
  val L t := p.val (L.map f) t
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M t u := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c t := p.val_smul _ c t
  mono_kernel hf := p.mono_kernel (by rw [← Layout.map_prod]; exact hf.map f)
  width_nonneg _ hs := p.width_nonneg _ (hs.image f)
  width_singleton a := by simp [p.width_singleton]
  direct := by
    intro _ _ _ _ s L t hs hL ht
    refine p.direct (hs.image f) ?_ ?_
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    intro b hb i j x y h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ht a ha i j x y (h a rfl)

private lemma preservesPull {S T : Type} {W : Finset S → ℝ} {p : Price W (trivAV ℚ)}
    (h : Preserves p) (f : T → S) : Preserves (pricePull p f) := by
  intro I _ g X Y _ _ L t M u hc
  change p.val ((L.map g).map f) t ≤ p.val ((M.map g).map f) u
  rw [← Layout.map_comp, ← Layout.map_comp]
  exact h (f ∘ g) hc

private def mpricePull {S T : Type} (p : MPrice S) (f : T → S) : MPrice T :=
  ⟨_, pricePull p.price f, preservesPull p.preserves f⟩

private lemma mpricePull_d {S T : Type} (p : MPrice S) (f : T → S) (a b : T) :
    (mpricePull p f).d a b = p.d (f a) (f b) := by
  simp [mpricePull, MPrice.d, Price.d]

private lemma mprice_d_nonneg {S : Type} (p : MPrice S) (a b : S) : 0 ≤ p.d a b :=
  p.price.width_nonneg {a, b} (by simp)

private lemma mprice_distances {S : Type} [Fintype S] (p : MPrice S) : Distances S p.d := by
  refine ⟨p.W, p.price, ?_, fun _ _ => rfl⟩
  intro X Y _ _ L t M u hc
  simpa only [Layout.map_id] using p.preserves id hc

private lemma growAxes (hEucl : BlockStarEuclidean) (hFlats : StarFlatsInnerTripodProp)
    (hGrow : StarGrowStepProp) (s : Finset ℕ) :
    ∃ (P : Type) (_ : MetricSpace P) (o : P) (e : Grove → P),
      StarRich P ∧ StarFlats P o ∧ ∀ x y, dist (e x) (e y) ^ 2 = ∑ i ∈ s, dist (x i) (y i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ℝ, inferInstance, 0, fun _ => 0, ?_, hFlats.1, by simp⟩
    intro E _ _ _
    exact hEucl (StarDuo ℝ E)
  | @insert i s hi ih =>
    obtain ⟨P, _, o, e, rich, fl, de⟩ := ih
    refine ⟨StarDuo P Tripod, inferInstance, duo o 0, fun x => duo (e x) (x i),
      hGrow rich fl, hFlats.2.2 fl hFlats.2.1, fun x y => ?_⟩
    rw [duo_sq, de, Finset.sum_insert hi, add_comm]

private lemma step_sq {x y : scene.Site} {r : ℝ} (h : Scene.Step x y r) :
    r ^ 2 = dist x.1 y.1 ^ 2 + sqGap x.2 y.2 := by
  cases h with
  | apt a u v =>
    change dist u v ^ 2 = dist u.fst v.fst ^ 2 + sqGap (a.y u.snd) (a.y v.snd)
    rw [(isFlat_apt a).gap, duo_dist u]

end ShaStarGoalProofAux

open ShaStarGoalProofAux
open Conjectures.Bsd.ShaAvInitialBaseV1
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.EllipticRank.Star

theorem Conjectures.Bsd.ShaStarGoalOfRichStepV1 :
    (Conjectures.Bsd.ShaStarEuclidGoalV1.StarGoalOfRichStepProp) := by
  intro hEucl hFlats hGrow t
  let s : Finset ℕ := t.biUnion (fun x => (x.2 : Grove).support)
  have hs : ∀ x : t, On (↑s : Set ℕ) x.val.2 := fun x =>
    (on_support x.val.2).mono fun i hi => Finset.mem_biUnion.mpr ⟨x.val, x.property, hi⟩
  obtain ⟨P, _, _, e, rich, _, de⟩ := growAxes hEucl hFlats hGrow s
  obtain ⟨p, hp⟩ := rich ℝ
  let q := mpricePull p (fun x : t => duo (e x.val.2) x.val.1)
  refine ⟨q.d, mprice_distances q, fun x y r h => (sq_eq_sq₀ (mprice_d_nonneg q x y) h.nonneg).mp ?_⟩
  dsimp only [q]
  rw [mpricePull_d, hp, duo_sq, de, step_sq h, sqGap_eq (hs x) (hs y), add_comm]

end
