import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ClosureShaAvMxBaseV1
import Conjectures.Bsd.ClosureShaAvMxV2
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U14MxGridRI
import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U20BgKitsBridge
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN

/-!
# Proof of `Conjectures.Bsd.ShaAvMxV2.RIKitV2` (`p383` Task 5/8)

Ports `OAI/NumberTheory/ShaAV/MX/RI/{Approx.approx_residue, CRT, Tweak, Proof}.lean`
directly on top of merged:
- `Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.AdelicN` (`adelic_target`, `exists_rep`)
- `Conjectures.Bsd.ShaAvMxP281M1PathAdm.U08MxRiCoreB` (`joint_local`, `specialize_entry`)
- `Conjectures.Bsd.ShaAvMxP281M1PathAdm.U14MxGridRI` (`short_packet`, `packet_mem`, `integral_atomEval`)

Zero placeholders, zero custom axioms, zero custom tactics, standard axioms only.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvMxV2P383RiPf

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.MX
open Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.RI
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvMxBaseV1
open Conjectures.Bsd.ShaAvMxV2
open Conjectures.Bsd.ShaAvMxU
open Conjectures.Bsd.ShaAvMxU.BgKitsBridge
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Filter Real Matrix MvPowerSeries

/-! ## `approx_residue` via merged `AdelicN.adelic_target` -/

private lemma approx_residue (K : Amb) [NumberField K] {T : Set Nat.Primes} (hT : T.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (p : Nat.Primes) → Pad p → ℂ,
      (∀ p ∈ T, ∀ e, f p e ∈ K ∧ (World.fin e).v (f p e) ≤ 1) →
      ∃ x : ℂ, SAV.MX.Short K ∅ C x ∧
        ∀ p ∈ T, ∀ e, Adelic.IsRep K e → (World.fin e).v (x - f p e) < 1 := by
  classical
  let s := hT.toFinset
  let C := ShaAvApproxBaseV1.adelicCost K + ∑ p ∈ s, log p.val
  refine ⟨|C|, abs_nonneg C, fun f hf => ?_⟩
  obtain ⟨x, hx, hx', hxa⟩ := Adelic.adelic_target K s (fun _ => 1) f fun p hp e _ =>
    (show K ≤ K ⊔ Conjectures.Bsd.ShaAvCoarseV1.padQ e from le_sup_left)
      (hf p (by simpa [s] using hp) e).1
  have hm p (hp : p ∈ T) (e : Pad p) (he : Adelic.IsRep K e) :
      (World.fin e).v (x - f p e) < 1 := by
    apply lt_of_le_of_lt (hx p (by simpa [s] using hp) e he)
    rw [pow_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.prop.one_lt)
  have hi {p : Nat.Primes} (e : Pad p) : (World.fin e).v x ≤ 1 := by
    by_cases hp : p ∈ T
    · obtain ⟨d, hd, hd'⟩ := Adelic.exists_rep K e
      change ‖e x‖ ≤ 1
      rw [hd' x x.property]
      change (World.fin d).v x ≤ 1
      rw [← sub_add_cancel (x : ℂ) (f p d)]
      letI : Fact p.val.Prime := ⟨p.prop⟩
      change ‖d ((x : ℂ) - f p d + f p d)‖ ≤ 1
      rw [map_add]
      exact (PadicComplex.isNonarchimedean ..).trans (max_le (hm p hp d hd).le (hf p hp d).2)
    · exact hx' p (by simpa [s] using hp)
        (Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.padRes K e)
  refine ⟨x, ⟨x.2, fun e _ => hi e, ?_⟩, hm⟩
  rintro (g | e)
  · let σ : Conjectures.Bsd.ShaAvCoarseV1.Arch K :=
      g.toRingHom.comp K.val.toRingHom
    apply le_trans (hxa σ)
    simpa [C] using exp_le_exp.mpr (le_abs_self C)
  · exact (hi e).trans (one_le_exp (abs_nonneg _))

/-! ## Global specialization (MX.RI.CRT) -/

private structure Spot (K : Amb) [NumberField K] (P : Set Nat.Primes) where
  p : Nat.Primes
  mem : p ∈ P
  v : Pad p
  rep : Adelic.IsRep K v

private abbrev Spot.w {K : Amb} [NumberField K] {P : Set Nat.Primes} (s : Spot K P) : World :=
  .fin s.v

private def Price (K : Amb) [NumberField K] (P : Set Nat.Primes) (a : ℝ) : Prop :=
  ∀ r : Spot K P → ℂ, (∀ s, r s ∈ K ∧ s.w.v (r s) ≤ 1) →
    ∃ x, SAV.MX.Short K ∅ a x ∧ ∀ s : Spot K P, s.w.v (x - r s) < 1

private lemma price_exists (K : Amb) [NumberField K] {P : Set Nat.Primes} (hP : P.Finite) :
    ∃ a : ℝ, 0 ≤ a ∧ Price K P a := by
  classical
  obtain ⟨a, ha, h⟩ := approx_residue K hP
  refine ⟨a, ha, fun r hr => ?_⟩
  let f (p : Nat.Primes) (v : Pad p) :=
    if hv : p ∈ P ∧ Adelic.IsRep K v then r ⟨p, hv.1, v, hv.2⟩ else 0
  have hf p (hp : p ∈ P) (v : Pad p) : f p v ∈ K ∧ (World.fin v).v (f p v) ≤ 1 := by
    unfold f; split
    · exact hr _
    · exact ⟨K.zero_mem, by simp⟩
  obtain ⟨x, hx, hv⟩ := h f hf
  refine ⟨x, hx, fun s => ?_⟩
  have he : f s.p s.v = r s := dite_eq_left ⟨s.mem, s.rep⟩
  rw [← he]
  exact hv s.p s.mem s.v s.rep

private def Wide (K : Amb) [NumberField K] (P : Set Nat.Primes) (m : ℕ) : Prop :=
  ∀ s : Spot K P, ∃ r : Finset ℂ, m < r.card ∧
    (∀ x ∈ r, x ∈ K ∧ s.w.v x ≤ 1) ∧
    ∀ x ∈ r, ∀ y ∈ r, x ≠ y → s.w.v (x - y) = 1

private def Works {K : Amb} [NumberField K] {P : Set Nat.Primes}
    {ι κ τ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [Fintype τ]
    (T : τ → Matrix ι ι ℂ) (H : τ → Matrix ι κ ℂ)
    (s : Spot K P) (t : τ) (Z : Matrix κ ι ℂ) : Prop :=
  IntAt s.w Z ∧ 1 ≤ s.w.v (T t + H t * Z).det

private lemma spec_step {K : Amb} [NumberField K] {P : Set Nat.Primes}
    {a : ℝ} {ι κ τ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] [Fintype τ]
    (T : τ → Matrix ι ι ℂ) (H : τ → Matrix ι κ ℂ)
    (hp : Price K P a) (hw : Wide K P (Fintype.card τ))
    (Z : Spot K P → τ → Matrix κ ι ℂ)
    (hZ : ∀ s t, Works T H s t (Z s t)) (k : κ) (i : ι) :
    ∃ x, SAV.MX.Short K ∅ a x ∧ ∀ s t, Works T H s t (put (Z s t) k i x) := by
  have loc (s : Spot K P) :
      ∃ r, (r ∈ K ∧ s.w.v r ≤ 1) ∧ ∀ t x, s.w.v x ≤ 1 → s.w.v (x - r) < 1 →
        1 ≤ s.w.v (T t + H t * put (Z s t) k i x).det := by
    obtain ⟨R, hc, hR, hd⟩ := hw s
    obtain ⟨r, hr, h⟩ := specialize_entry R hc hd T H (Z s) (hZ s) k i
    exact ⟨r, hR r hr, h⟩
  choose r hr h using loc
  obtain ⟨x, hx, hxr⟩ := hp r hr
  refine ⟨x, hx, fun s t => ?_⟩
  have hi : s.w.v x ≤ 1 := hx.integral s.v (by simp)
  refine ⟨?_, h s t x hi (hxr s)⟩
  intro k' i'
  simp only [put, Matrix.of_apply]
  split
  · exact hi
  · exact (hZ s t).1 _ _

private lemma global_specialization {K : Amb} [NumberField K] {P : Set Nat.Primes}
    {a : ℝ} {ι κ τ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [Fintype τ]
    (T : τ → Matrix ι ι ℂ) (H : τ → Matrix ι κ ℂ)
    (hp : Price K P a) (hw : Wide K P (Fintype.card τ))
    (h : ∀ (s : Spot K P) t, ∃ Z, IntAt s.w Z ∧ 1 ≤ s.w.v (T t + H t * Z).det) :
    ∃ Z, Affordable K ∅ a Z ∧ ∀ (s : Spot K P) t, 1 ≤ s.w.v (T t + H t * Z).det := by
  classical
  have aux (u : Finset (κ × ι)) :
      ∃ M : Matrix κ ι ℂ, Affordable K ∅ a M ∧
        ∀ (s : Spot K P) t, ∃ Z, Works T H s t Z ∧ ∀ k i, (k, i) ∈ u → Z k i = M k i := by
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨0, fun _ _ => SAV.MX.Short.zero, fun s t => ?_⟩
      obtain ⟨Z, hZ⟩ := h s t
      exact ⟨Z, hZ, by simp⟩
    | insert p u _ ih =>
      obtain ⟨k, i⟩ := p
      obtain ⟨M, hM, h⟩ := ih
      choose Z hZ he using h
      obtain ⟨x, hx, h⟩ := spec_step T H hp hw Z hZ k i
      refine ⟨put M k i x, ?_, fun s t => ⟨_, h s t, ?_⟩⟩
      · intro k' i'
        simp only [put, Matrix.of_apply]
        split
        · exact hx
        · exact hM _ _
      · intro k' i' hmem
        simp only [Finset.mem_insert, Prod.mk.injEq] at hmem
        simp only [put, Matrix.of_apply]
        split
        · rfl
        · exact he s t _ _ (hmem.resolve_left ‹_›)
  obtain ⟨M, hM, h'⟩ := aux Finset.univ
  refine ⟨M, hM, fun s t => ?_⟩
  obtain ⟨Z, hZ, he⟩ := h' s t
  rw [← show Z = M from Matrix.ext fun k i => he k i (Finset.mem_univ _)]
  exact hZ.2

/-! ## Global right inverse tweak (MX.RI.Tweak) -/

private lemma card_le_of_mul_eq_one {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℂ} {D : Matrix κ ι ℂ} (h : A * D = 1) :
    Fintype.card ι ≤ Fintype.card κ := by
  have hl : Function.LeftInverse A.mulVecLin D.mulVecLin := fun x => by
    change A *ᵥ D *ᵥ x = x
    rw [mulVec_mulVec, h, one_mulVec]
  simpa using LinearMap.finrank_le_finrank_of_injective hl.injective

private lemma det_product_mem {ι κ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ]
    {K : Amb} {B : Matrix ι κ ℂ} {Z : Matrix κ ι ℂ}
    (hB : ∀ i k, B i k ∈ K) (hZ : ∀ k i, Z k i ∈ K) :
    (B * Z).det ∈ K := by
  rw [det_apply']
  apply K.sum_mem
  intro σ _
  refine K.mul_mem (K.intCast_mem _) (K.prod_mem fun i _ => ?_)
  rw [Matrix.mul_apply]
  exact K.sum_mem fun k _ => K.mul_mem (hB _ k) (hZ _ _)

private lemma tweak_cost {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {K : Amb} {S : Set Nat.Primes} {a c : ℝ}
    (ha : 1 ≤ a) (hc : c ≤ a) (hk : (Fintype.card κ : ℝ) ≤ exp a)
    {A : Matrix ι κ ℂ} {D : Matrix κ ι ℂ} {Z : Matrix κ ι ℂ}
    (hA : Affordable K S a A) (h : A * D = 1) (hD : Affordable K S a D)
    (hZ : Affordable K ∅ c Z) :
    Affordable K S (7 * a) (D + (1 - D * A) * Z) := by
  have hi : (Fintype.card ι : ℝ) ≤ exp a :=
    le_trans (by exact_mod_cast card_le_of_mul_eq_one h) hk
  have hp := (Affordable.one.mono (by linarith)).sub (hD.mul hA hi)
  have hz := hp.mul ((hZ.scale le_rfl (Set.empty_subset _)).mono hc) hk
  exact ((hD.mono (by linarith)).add hz).mono (by linarith)

private lemma tweak {ι κ τ : Type} [DecidableEq ι] [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Amb} [NumberField K] {P : Set Nat.Primes} {S : Set Nat.Primes} {a c : ℝ}
    {A : Matrix ι κ ℂ} (B : τ → Matrix ι κ ℂ)
    (hp : Price K P c) (hw : Wide K P (Fintype.card τ))
    (hP : ∀ p ∈ P, p ∉ S)
    (ha : 1 ≤ a) (hc : c ≤ a) (hk : (Fintype.card κ : ℝ) ≤ exp a)
    (hA : Affordable K S a A) (hri : SAV.MX.HasRI (SAV.MX.Short K S a) A)
    (hB : ∀ t i k, B t i k ∈ K)
    (hl : ∀ t p, p ∈ P → ∀ v : Pad p,
      IntAt (.fin v) (B t) ∧ SAV.MX.HasRI (fun z => (World.fin v).v z ≤ 1) (B t)) :
    ∃ R, Affordable K S (7 * a) R ∧ A * R = 1 ∧
      ∀ t p, p ∈ P → ∀ v : Pad p, ‖v (B t * R).det‖ = 1 := by
  classical
  obtain ⟨D, h, hD⟩ := hri
  change Affordable K S a D at hD
  have hwit (s : Spot K P) (t : τ) :
      ∃ Z, IntAt s.w Z ∧ 1 ≤ s.w.v (B t * D + B t * (1 - D * A) * Z).det := by
    have hs := hP s.p s.mem
    obtain ⟨Z, hZ, haz, hbz⟩ := joint_local ⟨D, h, hD.intAt s.v hs⟩
      (hA.intAt _ hs) (hl t _ s.mem s.v).2
    refine ⟨Z, hZ, ?_⟩
    have hmat : B t * D + B t * (1 - D * A) * Z = B t * Z := by
      have h1 : B t * (1 - D * A) * Z = B t * Z - B t * D * (A * Z) := by
        calc B t * (1 - D * A) * Z
            = B t * ((1 - D * A) * Z) := Matrix.mul_assoc _ _ _
          _ = B t * (Z - D * A * Z) := by rw [Matrix.sub_mul, Matrix.one_mul]
          _ = B t * Z - B t * (D * A * Z) := Matrix.mul_sub _ _ _
          _ = B t * Z - B t * D * (A * Z) := by rw [Matrix.mul_assoc D A Z, Matrix.mul_assoc (B t) D (A * Z)]
      rw [h1, haz, Matrix.mul_one, add_sub_cancel]
    exact (congrArg (fun M : Matrix ι ι ℂ => s.w.v M.det) hmat) ▸ hbz
  obtain ⟨Z, hZ, hd⟩ := global_specialization
    (fun t => B t * D) (fun t => B t * (1 - D * A)) hp hw hwit
  let R := D + (1 - D * A) * Z
  have hR := tweak_cost ha hc hk hA h hD hZ
  refine ⟨R, hR, ?_, fun t p hmem v => ?_⟩
  · unfold R
    rw [Matrix.mul_add, h, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, h, Matrix.one_mul, sub_self, Matrix.zero_mul, add_zero]
  · obtain ⟨e, he, hv⟩ := Adelic.exists_rep K v
    have hr : (B t * R).det ∈ K := det_product_mem (hB t) (fun k i => (hR k i).mem)
    exact (hv (B t * R).det hr).trans <| by
      change (World.fin e).v (B t * R).det = 1
      apply le_antisymm ((hl t p hmem e).1.mul (hR.intAt e (hP _ hmem))).det
      rw [Matrix.mul_add, ← Matrix.mul_assoc]
      exact hd ⟨p, hmem, e, he⟩ t

/-! ## `RIKit` proof (MX.RI.Proof) -/

private lemma degree_bound [SAV.NNData] (X : SAV.AV) {T N m n : ℕ}
    (ht : 0 < T) (hn : m ≤ n)
    (hN : T * N ≤ (T - 1) * X.e * (m + n))
    (d : SAV.Taylor.idx X.wt N) :
    d.val.degree ≤ 2 * X.e * n := by
  apply le_trans ((SAV.Taylor.degree_le_weight X.wt_pos d.val).trans d.property)
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    T * N ≤ (T - 1) * X.e * (m + n) := hN
    _ ≤ T * X.e * (n + n) := by gcongr; omega
    _ = T * (2 * X.e * n) := by ring

private lemma eval_cost [SAV.NNData] (X : SAV.AV) {T N l m n : ℕ} {b : ℝ}
    (hb : 0 ≤ b) (ht : 0 < T) (hn : 4 ^ l * m ≤ n)
    (hN : T * N ≤ (T - 1) * X.e * (m + n))
    (d : SAV.Taylor.idx X.wt N) :
    b * (l + 1) * (4 ^ l * m + n + d.val.degree) ≤
      (b * (2 + 2 * X.e)) * (T ^ 4 + l + 1) * n := by
  have hm : m ≤ n := (Nat.le_mul_of_pos_left m (by positivity)).trans hn
  have h₁ : (4 : ℝ) ^ l * m ≤ n := by exact_mod_cast hn
  have h₂ : (d.val.degree : ℝ) ≤ 2 * X.e * n := by exact_mod_cast degree_bound X ht hm hN d
  calc
    b * (l + 1) * (4 ^ l * m + n + d.val.degree)
        ≤ b * (T ^ 4 + l + 1) * (n + n + 2 * X.e * n : ℝ) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left _ hb
            linarith [show (0 : ℝ) ≤ (T : ℝ) ^ 4 by positivity]
          · exact add_le_add (add_le_add h₁ le_rfl) h₂
          · positivity
          · positivity
    _ = (b * (2 + 2 * X.e)) * (T ^ 4 + l + 1) * n := by ring

private lemma atom_card (X : SAV.AV) {l m n : ℕ} (hn : 4 ^ l * m ≤ n) :
    (Fintype.card (SAV.MX.Atom X l m n) : ℝ) ≤ exp ((2 * Fintype.card X.ι) * n) := by
  have h : (Fintype.card X.ι : ℝ) ≤ exp (Fintype.card X.ι) := by
    linarith [add_one_le_exp (Fintype.card X.ι)]
  rw [SAV.MX.card_atom, Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have hn' : ((4 ^ l * m + n : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (show 4 ^ l * m + n ≤ 2 * n by omega)
  exact (mul_le_mul_of_nonneg_right hn' (by positivity)).trans (le_of_eq (by ring))

private lemma riKit_SAV
    [SAV.NNData] [SAV.NNTheory] [SAV.MetricKit] [SAV.PathKit]
    [SAV.MX.EvalKit] [SAV.MX.GridRIKit] :
    SAV.MX.RIKit := by
  refine { exists_ri := ?_ }
  intro X _ _ _ F _ hF
  obtain ⟨S₀, hS₀, c₀, hc₀, hgrid⟩ := SAV.MX.GridRIKit.exists_ri X F hF
  have hgood := (SAV.MX.evalSlack X).cofinite'
  rw [eventually_cofinite] at hgood
  let S := S₀ ∪ {p | ¬ ∀ v : Pad p, (SAV.MX.evalSlack X).toFun (.fin v) = 1}
  have hs : S₀ ⊆ S := Set.subset_union_left
  have hev (p : Nat.Primes) (hp : p ∉ S) :
      ∀ v : Pad p, (SAV.MX.evalSlack X).toFun (.fin v) = 1 :=
    by_contra fun h => hp (Or.inr h)
  let c₁ := Slx.bound (SAV.MX.evalSlack X) * (2 + 2 * X.e)
  let c₂ : ℝ := 2 * Fintype.card X.ι
  let C := max (max c₀ c₁) (max c₂ 1)
  have h₀ : c₀ ≤ C := (le_max_left ..).trans (le_max_left ..)
  have h₁ : c₁ ≤ C := (le_max_right ..).trans (le_max_left ..)
  have h₂ : c₂ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hC : 1 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨S, hS₀.union hgood, 7 * C, by positivity, ?_⟩
  intro K _ b hK hb l I _ _ g hi hg hr Z P hZ hz hP hp hrange hnear
  have hx : X.Defined K := fun _ hg' => hF (fun _ hz' => hg' _ (hK hz'))
  obtain ⟨m, hm⟩ := hgrid K b hK hb l I g hi hg hr
  obtain ⟨cost, _, hprice⟩ := price_exists K hP
  letI : Fintype Z := hZ.fintype
  have hwide : Wide K P (Fintype.card Z) := by
    intro s
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hrange s.p s.mem s.v
  refine ⟨m, fun T hT => ?_⟩
  have thick : 1 ≤ (T ^ 4 + l + 1 : ℝ) := le_add_of_nonneg_left (by positivity)
  filter_upwards [hm T hT, eventually_ge_atTop (4 ^ l * m),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max cost 1))]
    with n h hn hn' N hN
  obtain ⟨hri, hl⟩ := h N hN
  let a := C * (T ^ 4 + l + 1 : ℝ) * n
  have haC : C ≤ C * (T ^ 4 + l + 1 : ℝ) := le_mul_of_one_le_right (by positivity) thick
  have ha : max cost 1 ≤ a :=
    hn'.trans (le_mul_of_one_le_left (by positivity) (hC.trans haC))
  have up {c : ℝ} (hc : c ≤ C) : c * (T ^ 4 + l + 1 : ℝ) * n ≤ a := by
    unfold a; gcongr
  let E := SAV.MX.atomEval X b l m n N g
  have hri' : SAV.MX.HasRI (SAV.MX.Short K S a) (E 0) :=
    hri.mono fun _ hs' => (hs'.scale le_rfl hs).mono (up h₀)
  have hk : (Fintype.card (SAV.MX.Atom X l m n) : ℝ) ≤ exp a :=
    (atom_card X hn).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (h₂.trans haC) (by positivity)))
  have hA : Affordable K S a (E 0) := by
    intro i j
    unfold E
    rw [SAV.MX.atomEval_apply, add_zero]
    exact (Conjectures.Bsd.ShaAvArenaV2.MX.Pole.short_packet hb hx hev (hr _) (hg _) _ _).mono
      ((eval_cost X (Slx.bound_pos (SAV.MX.evalSlack X)).le hT hn hN i.2).trans (up h₁))
  have hrz (t : Z) (i) (j) : E t i j ∈ K :=
    Conjectures.Bsd.ShaAvArenaV2.MX.Pole.packet_mem hb hx
      (Conjectures.Bsd.ShaAvSmoothV1.AVH.defined_rat_add hx (hr i.1) (hz _ t.property)) j i.2.val
  have hl' (t : Z) (p : Nat.Primes) (hmem : p ∈ P) (v : Pad p) :
      IntAt (.fin v) (E t) ∧ SAV.MX.HasRI (fun x => (World.fin v).v x ≤ 1) (E t) := by
    have hs' := hp p hmem
    have hnz := hnear p hmem v t t.property
    refine ⟨?_, hl p (fun h => hs' (hs h)) v _ hnz⟩
    exact Conjectures.Bsd.ShaAvArenaV2.MX.Pole.integral_atomEval hb (hev p hs' v) hnz hg N
  obtain ⟨R, hR, he, hd⟩ := tweak (fun t : Z => E t) hprice hwide hp
    ((le_max_right ..).trans ha) ((le_max_left ..).trans ha) hk hA hri' hrz hl'
  exact ⟨R, fun x y => (hR x y).mono (le_of_eq (by unfold a; ring)), he, fun z hz => hd ⟨z, hz⟩⟩

/-! ## `SAV` ↔ `ShaAvApproxBaseV1` / `ShaAvMxBaseV1` adapter -/

private lemma augRes_mvps_eq (σ : Type*) :
    (inferInstance : SAV.Aug (MvPowerSeries σ ℂ)).res =
      (inferInstance : ShaAvApproxBaseV1.Aug (MvPowerSeries σ ℂ)).res := by
  ext f; rfl

private def infToP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (ξ : SAV.PV.Inf X R) : ShaAvApproxBaseV1.Inf X R where
  base := ξ.base; coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm; vanish h h' := ξ.vanish h h'

private def infFromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) : SAV.PV.Inf X R where
  base := ξ.base; coord := ξ.coord
  reduce i := by rw [← hres]; exact ξ.reduce i
  norm := ξ.norm; vanish h h' := ξ.vanish h h'

private lemma inf_eq_of_coord_eq {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [ShaAvApproxBaseV1.Aug R] {p q : ShaAvApproxBaseV1.Inf X R}
    (h : ∀ i, p.coord i = q.coord i) : p = q := by
  have hb : p.base = q.base :=
    X.coord_injective (funext fun i => by rw [← p.reduce, ← q.reduce, h])
  have hc := funext h
  cases p; cases q; cases hb; cases hc; rfl

private lemma infTo_fromP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (ξ : ShaAvApproxBaseV1.Inf X R) :
    infToP257 hres.symm (infFromP257 hres ξ) = ξ :=
  inf_eq_of_coord_eq fun _ => rfl

private lemma atom_eq (X : AV) (l m n : ℕ) (a : SAV.MX.Atom X l m n) :
    SAV.MX.atom X l m n a = ShaAvMxBaseV1.atom X l m n a := by
  funext x
  simp only [SAV.MX.atom, ShaAvMxBaseV1.atom]

private lemma frame_eq (X : AV) (b : X.ι → ℂ) (l : ℕ) :
    SAV.MX.frame X b l = ShaAvMxBaseV1.frame X b l := by
  funext x
  simp only [SAV.MX.frame, ShaAvMxBaseV1.frame]

private lemma infForm_eq {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (p : SAV.PV.Inf X R) (q : ShaAvApproxBaseV1.Inf X R)
    (hb : p.base = q.base) (hc : p.coord = q.coord) (d : ℕ) {f g : X.pts → ℂ} (hf : f = g) :
    SAV.PV.Inf.form p d f = ShaAvApproxBaseV1.Inf.form q d g := by
  cases p; cases q
  dsimp only at hb hc
  subst hb; subst hc; subst hf
  rfl

private lemma lift_toP257 {X : PV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (x : X.pts) :
    infToP257 hres (SAV.PV.lift X x : SAV.PV.Inf X R) = ShaAvApproxBaseV1.Inf.lift X x :=
  inf_eq_of_coord_eq fun _ => rfl

private lemma add_toP257 {X : SAV.AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : SAV.Aug R] [h₂ : ShaAvApproxBaseV1.Aug R]
    (hres : h₁.res = h₂.res) (p q : SAV.PV.Inf X.toPV R) :
    infToP257 hres (p + q) =
      ShaAvApproxBaseV1.Inf.add X (infToP257 hres p) (infToP257 hres q) :=
  inf_eq_of_coord_eq fun _ => rfl

private lemma add_fromP257 {X : SAV.AV} {R : Type*} [CommRing R] [Algebra ℂ R]
    [h₁ : ShaAvApproxBaseV1.Aug R] [h₂ : SAV.Aug R]
    (hres : h₁.res = h₂.res) (p q : ShaAvApproxBaseV1.Inf X.toPV R) :
    infFromP257 hres (ShaAvApproxBaseV1.Inf.add X p q) =
      infFromP257 hres p + infFromP257 hres q :=
  SAV.PV.Inf.ext fun _ => rfl

private lemma nsmul_toP257 {X : SAV.AV} {σ : Type*} (n : ℕ) (p : SAV.PV.Arc X.toPV σ) :
    infToP257 (augRes_mvps_eq σ) (n • p) =
      arcNsmul X n (infToP257 (augRes_mvps_eq σ) p) := by
  induction n with
  | zero => exact lift_toP257 (augRes_mvps_eq σ) 0
  | succ n ih => rw [succ_nsmul, arcNsmul, add_toP257 (augRes_mvps_eq σ), ih]

private lemma nsmul_fromP257 {X : SAV.AV} {σ : Type*} (n : ℕ) (p : ShaAvApproxBaseV1.Arc X.toPV σ) :
    infFromP257 (augRes_mvps_eq σ).symm (arcNsmul X n p) =
      n • infFromP257 (augRes_mvps_eq σ).symm p := by
  induction n with
  | zero => exact SAV.PV.Inf.ext fun _ => rfl
  | succ n ih => rw [arcNsmul, succ_nsmul, add_fromP257 (augRes_mvps_eq σ).symm, ih]

private lemma rename_toP257 {X : PV} {σ τ : Type*} {f : σ → τ} [Filter.TendstoCofinite f]
    (p : SAV.PV.Arc X σ) :
    infToP257 (augRes_mvps_eq τ) (p.rename f) =
      arcRename (infToP257 (augRes_mvps_eq σ) p) f :=
  inf_eq_of_coord_eq fun _ => rfl

private def paramFromP257 {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X) : SAV.AV.Params X where
  mat := p.mat; center := p.center; sep := p.sep

private lemma arc_fromP257_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X) {x : X.pts} (hx : p.Reg x) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x) = (paramFromP257 p).arc x := by
  haveI : SAV.SmoothKit := smoothKit_uncond
  have hex : ∃ ξ, p.IsArc x ξ := by
    obtain ⟨ξ, hbase, hev⟩ := smoothKit_uncond.exists_arc (paramFromP257 p) x hx
    exact ⟨infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ξ, hbase, hev⟩
  have harc : p.IsArc x (p.arc x) := by
    rw [ShaAvApproxBaseV1.Params.arc, dite_eq_left hex]
    exact hex.choose_spec
  have his : (paramFromP257 p).IsArc x
      (infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (p.arc x)) :=
    ⟨harc.1, harc.2⟩
  exact his.eq_arc hx

private lemma paramInc_fromP257_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X) (l : ℕ) :
    infFromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc p l) =
      (paramFromP257 p).inc l := by
  haveI : SAV.PathKit := pathKit_uncond
  have hex1 : ∃ z : ShaAvApproxBaseV1.Arc X.toPV (Fin (SAV.AV.g X)),
      z.base = (letI := X.add; 0) ∧ arcNsmul X (2 ^ l) z = p.arc (letI := X.add; 0) := by
    refine ⟨infToP257 (augRes_mvps_eq _) ((paramFromP257 p).inc l),
      SAV.AV.Params.inc_base (paramFromP257 p) l, ?_⟩
    rw [← nsmul_toP257, SAV.PathKit.nsmul_inc (paramFromP257 p) l,
      ← arc_fromP257_eq p ((paramFromP257 p).reg_zero)]
    exact inf_eq_of_coord_eq fun _ => rfl
  have hz : (infFromP257 (augRes_mvps_eq _).symm (paramInc p l)).base = (letI := X.add; 0) := by
    change (paramInc p l).base = _
    rw [paramInc, dite_eq_left hex1]; exact hex1.choose_spec.1
  have hmul : (2 ^ l : ℕ) • infFromP257 (augRes_mvps_eq _).symm (paramInc p l) =
      (paramFromP257 p).arc (letI := X.add; 0) := by
    rw [← nsmul_fromP257, paramInc, dite_eq_left hex1, hex1.choose_spec.2,
      arc_fromP257_eq p ((paramFromP257 p).reg_zero)]
  exact SAV.PathKit.nsmul_inj (paramFromP257 p) l hz
    (SAV.AV.Params.inc_base (paramFromP257 p) l)
    (hmul.trans (SAV.PathKit.nsmul_inc (paramFromP257 p) l).symm)

private lemma paramAxis_fromP257_eq {X : SAV.AV} (p : ShaAvApproxBaseV1.Params X) (a : Fin (SAV.AV.g X)) :
    infFromP257 (augRes_mvps_eq Unit).symm (paramAxis p a) = (paramFromP257 p).axis a := by
  refine SAV.PV.Inf.ext fun j => ?_
  have hc : (p.arc 0).coord j = ((paramFromP257 p).arc 0).coord j :=
    congrFun (congrArg SAV.PV.Inf.coord (arc_fromP257_eq p (paramFromP257 p).reg_zero)) j
  change (substHom _ ((p.arc 0).coord j)) = (SAV.PV.Inf.substHom _ (((paramFromP257 p).arc 0).coord j))
  rw [hc]; rfl

private lemma admToP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : SAV.Adm K f) : ShaAvMxBaseV1.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma admFromP281 {σ : Type*} {K : Amb} {f : MvPowerSeries σ ℂ}
    (hf : ShaAvMxBaseV1.Adm K f) : SAV.Adm K f :=
  ⟨hf.mem, by obtain ⟨C, hC⟩ := hf.gauss; exact ⟨C, fun w => ⟨(hC w).converges, (hC w).bound⟩⟩⟩

private lemma revertIter_eq {σ : Type*} (f : σ → MvPowerSeries σ ℂ) (n : ℕ) :
    ShaAvMxBaseV1.revertIter f n = MvPowerSeries.revertIter f n := by
  induction n with
  | zero => rfl
  | succ n ih => funext i; simp only [ShaAvMxBaseV1.revertIter, MvPowerSeries.revertIter, ih]

private lemma revert_eq {σ : Type*} (f : σ → MvPowerSeries σ ℂ) (i : σ) :
    ShaAvMxBaseV1.revert f i = MvPowerSeries.revert f i := by
  funext d
  exact congrArg (coeff d) (congrFun (revertIter_eq f d.degree) i)

private def nnDataFromP257 (D : ShaAvApproxBaseV1.NNData) : SAV.NNData where
  data X :=
    { e := (D.data X).e
      e_pos := (D.data X).e_pos
      param := paramFromP257 (D.data X).param
      slack := (D.data X).slack }

private lemma nnTheoryFromP257 (D : ShaAvApproxBaseV1.NNData) (hT : @ShaAvApproxBaseV1.NNTheory D) :
    @SAV.NNTheory (nnDataFromP257 D) := by
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := nnDataFromP257 D
  have harc0 (X : SAV.AV) :
      ((@SAV.AV.param (nnDataFromP257 D) X).arc 0).coord = ((@avParam D X).arc 0).coord :=
    (congrArg SAV.PV.Inf.coord (arc_fromP257_eq (D.data X).param (paramFromP257 (D.data X).param).reg_zero)).symm
  exact {
    hilbert_lower := fun X n => hT.hilbert_lower X n
    hilbert_upper := fun X n => hT.hilbert_upper X n
    param_defined := fun X _ hX => hT.param_defined X hX
    jetSurj := fun X _ hX n α => by
      obtain ⟨f, hf, hmem, hc⟩ := hT.jetSurj X hX n α
      exact ⟨f, hf, hmem, fun β hβ => by rw [harc0 X]; exact hc β hβ⟩
    eventually_goodJet := fun X => by
      filter_upwards [hT.eventually_goodJet X] with p hp v hv F hF n α
      obtain ⟨f, hf, hmem, hc⟩ := hp v (fun j β => by rw [← harc0 X]; exact hv j β) F hF n α
      exact ⟨f, hf, hmem, fun β hβ => by rw [harc0 X]; exact hc β hβ⟩
    detect := fun {X} p {x} hx {d} {f} hf h => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have ha : (p'.arc x).coord = (p.arc x).coord :=
        congrArg SAV.PV.Inf.coord (arc_fromP257_eq p' hx)
      exact hT.detect p' hx hf (by rw [ha]; exact h)
  }

private lemma pathKitFromP281 (hP : ShaAvMxBaseV1.PathKit) : SAV.PathKit := by
  letI : ShaAvMxBaseV1.PathKit := hP
  refine {
    C := fun hc => admFromP281 (hP.constC hc)
    X := fun i => admFromP281 (hP.varX i)
    add := fun hf hg => admFromP281 (hP.addS (admToP281 hf) (admToP281 hg))
    mul := fun hf hg => admFromP281 (hP.mulS (admToP281 hf) (admToP281 hg))
    inverse := fun hf => admFromP281 (hP.inverseS (admToP281 hf))
    subst := fun hf hsub ha => admFromP281 (hP.substS (admToP281 hf) hsub (fun i => admToP281 (ha i)))
    revert := fun {K} _ {σ} _ {f} hf ha i => by
      rw [← revert_eq]
      exact admFromP281 (hP.revertS ⟨hf.cc, hf.lin⟩ (fun j => admToP281 (ha j)) i)
    nsmul_inc := fun {X} p l => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have hinc : infFromP257 (augRes_mvps_eq _).symm (paramInc p' l) = p.inc l :=
        paramInc_fromP257_eq p' l
      rw [← hinc, ← nsmul_fromP257, hP.nsmul_inc p' l]
      exact arc_fromP257_eq p' p.reg_zero
    nsmul_inj := fun {X} p {σ} _ l {y z} hy hz heq => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      have heq' := congrArg (infToP257 (augRes_mvps_eq σ)) heq
      rw [nsmul_toP257, nsmul_toP257] at heq'
      have hinj := hP.nsmul_inj p' l hy hz heq'
      exact SAV.PV.Inf.ext fun i => congrFun (congrArg ShaAvApproxBaseV1.Inf.coord hinj) i
    adm_arc := fun {X} p {K} _ hX hp {x} hx hr => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      refine ⟨fun i => ?_⟩
      have hc : (p.arc x).coord i = (p'.arc x).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (arc_fromP257_eq p' hr).symm) i
      rw [hc]
      exact admFromP281 ((hP.adm_arc p' hX hp hx hr).coord i)
    adm_inc := fun {X} p {K} _ hX hp l => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      refine ⟨fun i => ?_⟩
      have hc : (p.inc l).coord i = (paramInc p' l).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (paramInc_fromP257_eq p' l).symm) i
      rw [hc]
      exact admFromP281 ((hP.adm_inc p' hX hp l).coord i)
    gauss_inc := fun {X} p {K} _ hX hp => by
      let p' : ShaAvApproxBaseV1.Params X := ⟨p.mat, p.center, p.sep⟩
      obtain ⟨C, hC⟩ := hP.gauss_inc p' hX hp
      refine ⟨C, fun l w i => ?_⟩
      have hc : (p.inc l).coord i = (paramInc p' l).coord i :=
        congrFun (congrArg SAV.PV.Inf.coord (paramInc_fromP257_eq p' l).symm) i
      rw [hc]
      exact ⟨(hC l w i).converges, (hC l w i).bound⟩
  }

private lemma curry_eq (σ τ R : Type*) [CommRing R] (f : MvPowerSeries (σ ⊕ τ) R) :
    MvPowerSeries.curry σ τ R f = ShaAvMxBaseV1.currySeries σ τ R f := by
  ext d k; rfl

private def idxEquiv (D : ShaAvApproxBaseV1.NNData) (X : SAV.AV) (N : ℕ) :
    @SAV.Taylor.idx (Fin X.g) (@SAV.AV.wt (nnDataFromP257 D) X) N ≃
      ShaAvMxBaseV1.Taylor.idx (@ShaAvApproxBaseV1.avWt D X) N where
  toFun d := ⟨d.1, d.2⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma evalKitFromP281 (D : ShaAvApproxBaseV1.NNData) (hE : @ShaAvMxBaseV1.EvalKit D) :
    @SAV.MX.EvalKit (nnDataFromP257 D) := by
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := nnDataFromP257 D
  refine { growth := ?_ }
  intro X hStd hAlg hNz
  obtain ⟨s, hs⟩ := hE.growth X
  have hinc_eq (l : ℕ) :
      infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ((@SAV.AV.param (nnDataFromP257 D) X).inc l) =
        paramInc (@avParam D X) l := by
    have h := congrArg (infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X)))) (paramInc_fromP257_eq (@avParam D X) l)
    exact h.symm.trans (infTo_fromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc (@avParam D X) l))
  have hpp_eq (l : ℕ) (x : X.pts) :
      infToP257 (augRes_mvps_eq _) (@SAV.MX.packetPoint (nnDataFromP257 D) X l x) =
        @ShaAvMxBaseV1.packetPoint D X l x := by
    unfold SAV.MX.packetPoint ShaAvMxBaseV1.packetPoint
    rw [add_toP257, lift_toP257, hinc_eq]
  have hpath_eq (l : ℕ) (t : SAV.PV.Arc X.toPV Unit) :
      infToP257 (augRes_mvps_eq _) (@SAV.MX.pathPoint (nnDataFromP257 D) X Unit _ l t) =
        @ShaAvMxBaseV1.pathPoint D X Unit _ l (infToP257 (augRes_mvps_eq _) t) := by
    unfold SAV.MX.pathPoint ShaAvMxBaseV1.pathPoint
    rw [add_toP257, rename_toP257, rename_toP257, hinc_eq]
  have hab (t : SAV.PV.Arc X.toPV Unit) (s' : Slack)
      (h : @ShaAvMxBaseV1.AtomBound D X s' (infToP257 (augRes_mvps_eq _) t)) :
      @SAV.MX.AtomBound (nnDataFromP257 D) X s' t := by
    intro K b hb l m n x w D' hB a d k
    have h' := h hb ⟨hB.one, hB.cover⟩ a d k
    have heq_p := hpath_eq l (SAV.PV.lift X.toPV x + t)
    rw [add_toP257, lift_toP257] at heq_p
    have hcoord := congrArg ShaAvApproxBaseV1.Inf.coord heq_p
    have hbase := congrArg ShaAvApproxBaseV1.Inf.base heq_p
    have hfe :
        SAV.MX.frameEval X b l (m + n) (@SAV.MX.pathPoint (nnDataFromP257 D) X Unit _ l (SAV.PV.lift X.toPV x + t)) (SAV.MX.atom X l m n a) =
        ShaAvMxBaseV1.frameEval X b l (m + n) (@ShaAvMxBaseV1.pathPoint D X Unit _ l (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) (infToP257 (augRes_mvps_eq _) t))) (ShaAvMxBaseV1.atom X l m n a) := by
      simp only [SAV.MX.frameEval, ShaAvMxBaseV1.frameEval]
      rw [infForm_eq _ _ hbase hcoord _ (atom_eq X l m n a),
          infForm_eq _ _ hbase hcoord _ (frame_eq X b l)]
    have hpp :
        @SAV.MX.pathPacket (nnDataFromP257 D) X b Unit _ l (m + n)
          (SAV.PV.lift X.toPV x + t) (SAV.MX.atom X l m n a) =
        @ShaAvMxBaseV1.pathPacket D X b Unit _ l (m + n)
          (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) (infToP257 (augRes_mvps_eq _) t))
          (ShaAvMxBaseV1.atom X l m n a) := by
      simp only [SAV.MX.pathPacket, ShaAvMxBaseV1.pathPacket, hfe]
      exact curry_eq Unit (Fin X.g) ℂ _
    have h'2 := h'
    rw [← hpp] at h'2
    exact h'2
  refine ⟨s, hs.le, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine hab t s (hs.atom ?_)
    rcases ht with rfl | ⟨a, rfl⟩
    · exact Or.inl (inf_eq_of_coord_eq fun _ => rfl)
    · exact Or.inr ⟨a, (congrArg (infToP257 (augRes_mvps_eq Unit)) (paramAxis_fromP257_eq (@avParam D X) a)).symm⟩
  · intro t K hz hadm
    have hadm' : ShaAvMxBaseV1.ArcAdm K (infToP257 (augRes_mvps_eq Unit) t) :=
      ⟨fun i => admToP281 (hadm.coord i)⟩
    obtain ⟨s', hle, hbd⟩ := hs.adm hz hadm'
    exact ⟨s', hle, hab t s' hbd⟩
  · intro l x w i hi j
    have := hs.packet l x w hi j
    have hc : ((@SAV.MX.packetPoint (nnDataFromP257 D) X l x).aff i j) =
        ((@ShaAvMxBaseV1.packetPoint D X l x).aff i j) := by rw [← hpp_eq]; rfl
    rw [hc]; exact ⟨this.converges, this.bound⟩
  · intro l x w t ht i hi j
    have ht' : infToP257 (augRes_mvps_eq _) t = arcZero X ∨
        ∃ a, infToP257 (augRes_mvps_eq _) t = paramAxis (@avParam D X) a := by
      rcases ht with rfl | ⟨a, rfl⟩
      · exact Or.inl (inf_eq_of_coord_eq fun _ => rfl)
      · exact Or.inr ⟨a, (congrArg (infToP257 (augRes_mvps_eq Unit)) (paramAxis_fromP257_eq (@avParam D X) a)).symm⟩
    have := hs.path l x w ht' hi j
    have heq_p := hpath_eq l (SAV.PV.lift X.toPV x + t)
    rw [add_toP257, lift_toP257] at heq_p
    have hc : ((@SAV.MX.pathPoint (nnDataFromP257 D) X Unit _ l (SAV.PV.lift X.toPV x + t)).aff i j) =
        ((@ShaAvMxBaseV1.pathPoint D X Unit _ l (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) (infToP257 (augRes_mvps_eq Unit) t))).aff i j) := by
      have hcoord :
          (@SAV.MX.pathPoint (nnDataFromP257 D) X Unit _ l (SAV.PV.lift X.toPV x + t)).coord =
          (@ShaAvMxBaseV1.pathPoint D X Unit _ l (ShaAvApproxBaseV1.Inf.add X (ShaAvApproxBaseV1.Inf.lift X.toPV x) (infToP257 (augRes_mvps_eq Unit) t))).coord :=
        congrArg ShaAvApproxBaseV1.Inf.coord heq_p
      dsimp only [SAV.PV.Inf.aff, ShaAvApproxBaseV1.Inf.aff]
      rw [hcoord]
    rw [hc]
    exact ⟨this.converges, this.bound⟩

private lemma gridRIKitFromP281 (D : ShaAvApproxBaseV1.NNData) (hG : @ShaAvMxBaseV1.GridRIKit D) :
    @SAV.MX.GridRIKit (nnDataFromP257 D) := by
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := nnDataFromP257 D
  refine { exists_ri := ?_ }
  intro X hStd hAlg hNz F hNF hF
  obtain ⟨S, hS, c, hc, hgri⟩ := hG.exists_ri X F hF
  have hinc_eq (l : ℕ) :
      infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ((@SAV.AV.param (nnDataFromP257 D) X).inc l) =
        paramInc (@avParam D X) l := by
    have h := congrArg (infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X)))) (paramInc_fromP257_eq (@avParam D X) l)
    exact h.symm.trans (infTo_fromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc (@avParam D X) l))
  have hae (b : X.ι → ℂ) (l m n N : ℕ) {I : Type} (g : I → X.pts) (x : X.pts)
      (i : I × @SAV.Taylor.idx (Fin X.g) (@SAV.AV.wt (nnDataFromP257 D) X) N) (a : SAV.MX.Atom X l m n) :
      SAV.MX.atomEval X b l m n N g x i a =
      @ShaAvMxBaseV1.atomEval D X b I l m n N g x (i.1, idxEquiv D X N i.2) a := by
    have hpp : infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) (@SAV.MX.packetPoint (nnDataFromP257 D) X l (g i.1 + x)) =
        @ShaAvMxBaseV1.packetPoint D X l (g i.1 + x) := by
      unfold SAV.MX.packetPoint ShaAvMxBaseV1.packetPoint
      rw [add_toP257, lift_toP257, hinc_eq]
    have hc' := congrArg ShaAvApproxBaseV1.Inf.coord hpp
    have hb' := congrArg ShaAvApproxBaseV1.Inf.base hpp
    simp only [SAV.MX.atomEval, ShaAvMxBaseV1.atomEval, SAV.MX.staticEval, ShaAvMxBaseV1.staticEval,
      SAV.MX.packet, ShaAvMxBaseV1.packet, SAV.MX.frameEval, ShaAvMxBaseV1.frameEval,
      Matrix.of_apply]
    rw [infForm_eq _ _ hb' hc' _ (atom_eq X l m n a),
        infForm_eq _ _ hb' hc' _ (frame_eq X b l)]
    rfl
  refine ⟨S, hS, c, hc, fun K _ b hK hb l I _ g hi hg hr => ?_⟩
  obtain ⟨m, hm⟩ := hgri K b hK hb l I g hi hg hr
  refine ⟨m, fun T hT => ?_⟩
  filter_upwards [hm T hT] with n hn N hN
  let eqv := idxEquiv D X N
  obtain ⟨⟨M0, hM0, hM0b⟩, hloc⟩ := hn N hN
  let M0' : Matrix (SAV.MX.Atom X l m n) (I × @SAV.Taylor.idx (Fin X.g) (@SAV.AV.wt (nnDataFromP257 D) X) N) ℂ :=
    Matrix.of fun a j => M0 a (j.1, eqv j.2)
  refine ⟨⟨M0', ?_, fun a j => ⟨(hM0b a (j.1, eqv j.2)).mem, (hM0b a (j.1, eqv j.2)).integral, (hM0b a (j.1, eqv j.2)).bound⟩⟩, ?_⟩
  · ext j₁ j₂
    have h0 := congrFun (congrFun hM0 (j₁.1, eqv j₁.2)) (j₂.1, eqv j₂.2)
    rw [Matrix.mul_apply, Matrix.one_apply] at h0 ⊢
    convert h0 using 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hae b l m n N g 0 j₁ a]; rfl
    · refine if_congr ?_ rfl rfl
      exact ⟨fun h => by subst h; rfl, fun h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext h1 (eqv.injective h2)⟩
  · intro p hp e x hx
    obtain ⟨Mx, hMx, hMxb⟩ := hloc p hp e x hx
    let Mx' : Matrix (SAV.MX.Atom X l m n) (I × @SAV.Taylor.idx (Fin X.g) (@SAV.AV.wt (nnDataFromP257 D) X) N) ℂ :=
      Matrix.of fun a j => Mx a (j.1, eqv j.2)
    refine ⟨Mx', ?_, fun a j => hMxb a (j.1, eqv j.2)⟩
    ext j₁ j₂
    have h0 := congrFun (congrFun hMx (j₁.1, eqv j₁.2)) (j₂.1, eqv j₂.2)
    rw [Matrix.mul_apply, Matrix.one_apply] at h0 ⊢
    convert h0 using 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hae b l m n N g x j₁ a]; rfl
    · refine if_congr ?_ rfl rfl
      exact ⟨fun h => by subst h; rfl, fun h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext h1 (eqv.injective h2)⟩

theorem riKitV2_proof : RIKitV2 := by
  intro D hT hM hP hE hG
  let Du := nnDataFromP257 D
  let hTu := nnTheoryFromP257 D hT
  let hPu := pathKitFromP281 hP
  let hEu := evalKitFromP281 D hE
  let hGu := gridRIKitFromP281 D hG
  have hR : @SAV.MX.RIKit Du := @riKit_SAV Du hTu hM hPu hEu hGu
  letI : ShaAvApproxBaseV1.NNData := D
  letI : SAV.NNData := Du
  letI : SAV.MetricKit := hM
  refine { exists_ri := ?_ }
  intro X hStd hAlg hNz F hNF hF
  obtain ⟨S, hS, c, hc, hri⟩ := hR.exists_ri X F hF
  have hinc_eq (l : ℕ) :
      infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) ((@SAV.AV.param Du X).inc l) =
        paramInc (@avParam D X) l := by
    have h := congrArg (infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X)))) (paramInc_fromP257_eq (@avParam D X) l)
    exact h.symm.trans (infTo_fromP257 (augRes_mvps_eq (Fin (SAV.AV.g X))).symm (paramInc (@avParam D X) l))
  have hae (b : X.ι → ℂ) (l m n N : ℕ) {I : Type} (g : I → X.pts) (x : X.pts)
      (i : I × ShaAvMxBaseV1.Taylor.idx (@ShaAvApproxBaseV1.avWt D X) N) (a : SAV.MX.Atom X l m n) :
      SAV.MX.atomEval X b l m n N g x (i.1, (idxEquiv D X N).symm i.2) a =
      @ShaAvMxBaseV1.atomEval D X b I l m n N g x i a := by
    have hpp : infToP257 (augRes_mvps_eq (Fin (SAV.AV.g X))) (@SAV.MX.packetPoint Du X l (g i.1 + x)) =
        @ShaAvMxBaseV1.packetPoint D X l (g i.1 + x) := by
      unfold SAV.MX.packetPoint ShaAvMxBaseV1.packetPoint
      rw [add_toP257, lift_toP257, hinc_eq]
    have hc' := congrArg ShaAvApproxBaseV1.Inf.coord hpp
    have hb' := congrArg ShaAvApproxBaseV1.Inf.base hpp
    simp only [SAV.MX.atomEval, ShaAvMxBaseV1.atomEval, SAV.MX.staticEval, ShaAvMxBaseV1.staticEval,
      SAV.MX.packet, ShaAvMxBaseV1.packet, SAV.MX.frameEval, ShaAvMxBaseV1.frameEval,
      Matrix.of_apply]
    rw [infForm_eq _ _ hb' hc' _ (atom_eq X l m n a),
        infForm_eq _ _ hb' hc' _ (frame_eq X b l)]
    rfl
  refine ⟨S, hS, c, hc, fun K _ b hK hb l I _ _ g hi hg hr Z P hZ hz hP' hp hrng hnr => ?_⟩
  obtain ⟨m, hm⟩ := hri K b hK hb l I g hi hg hr Z P hZ hz hP' hp hrng hnr
  refine ⟨m, fun T hT => ?_⟩
  filter_upwards [hm T hT] with n hn N hN
  let eqv := idxEquiv D X N
  obtain ⟨R, hRb, hid, hdet⟩ := hn N hN
  let R' : Matrix (SAV.MX.Atom X l m n) (I × ShaAvMxBaseV1.Taylor.idx (@ShaAvApproxBaseV1.avWt D X) N) ℂ :=
    Matrix.of fun a j => R a (j.1, eqv.symm j.2)
  refine ⟨R', fun a j => ⟨(hRb a (j.1, eqv.symm j.2)).mem, (hRb a (j.1, eqv.symm j.2)).integral, (hRb a (j.1, eqv.symm j.2)).bound⟩, ?_, ?_⟩
  · ext j₁ j₂
    have h0 := congrFun (congrFun hid (j₁.1, eqv.symm j₁.2)) (j₂.1, eqv.symm j₂.2)
    rw [Matrix.mul_apply, Matrix.one_apply] at h0 ⊢
    convert h0 using 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [hae b l m n N g 0 j₁ a]; rfl
    · refine if_congr ?_ rfl rfl
      exact ⟨fun h => by subst h; rfl, fun h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext h1 (eqv.symm.injective h2)⟩
  · intro z hz' p hp' e
    have hmat :
        @ShaAvMxBaseV1.atomEval D X b I l m n N g z * R' =
        (SAV.MX.atomEval X b l m n N g z * R).reindex
          (Equiv.prodCongr (Equiv.refl I) eqv) (Equiv.prodCongr (Equiv.refl I) eqv) := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hae b l m n N g z j₁ a]
      rfl
    rw [hmat, Matrix.det_reindex_self]
    exact hdet z hz' p hp' e

end Conjectures.Bsd.ShaAvMxV2P383RiPf

theorem Conjectures.Bsd.ShaAvMxV2P383Ri :
    Conjectures.Bsd.ShaAvMxV2.RIKitV2 :=
  Conjectures.Bsd.ShaAvMxV2P383RiPf.riKitV2_proof
