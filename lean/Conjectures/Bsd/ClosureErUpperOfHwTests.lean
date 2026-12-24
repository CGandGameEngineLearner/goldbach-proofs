import Mathlib
import Conjectures.Bsd.ClosureHwExistsEnvGeneral
import Conjectures.Bsd.ClosureHwCelltestsRadial
import Conjectures.Bsd.ClosureHwKernelFactsCofinite
import Conjectures.Bsd.ClosureErCoreContinuedScores
import Conjectures.Bsd.PortErRadialImpliesPair
import Conjectures.Bsd.PortErSeparateRadial
import Conjectures.Bsd.ClosureExportErUpperMegaA

/-!
Transfer the two exported versions of the cell tests at the level of
the scoring functional. Use the verified short-model and good-prime
lemmas directly, so no equivalence of the full geometric packages is needed.
The analytic steps use the public radial and continuation theorems.
-/
namespace WindowTransfer
open Conjectures.Bsd Conjectures.Bsd.ErUpperMegaA Filter
open scoped Topology

section Cells
variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {χ : Window.Color}
  {spin : Bool} {r : ℕ} {X U D c ζ g : ℝ}

def palette (P : SeedTests.Window.Palette) : Window.Palette :=
  ⟨P.n,P.np,P.c,P.meas,P.cap,P.mem,P.base,P.prob⟩

def tracks (R : Window.Tracks S θ) : SeedTests.Window.Tracks S θ where
  rail p hp := ⟨(R.rail p hp).μ,(R.rail p hp).marginal,(R.rail p hp).invariant⟩

lemma strip (R : Window.Tracks S θ) (p : Nat.Primes) (A : Set ℝ) :
    (tracks R).strip p A = R.strip p A := by
  unfold SeedTests.Window.Tracks.strip Window.Tracks.strip
  split <;> rfl

lemma score (P : SeedTests.Window.Palette) (R : Window.Tracks S θ) (x y i t : ℝ)
    (a : Window.Two) :
    P.sortedScore X (tracks R) χ ζ g x y i t a =
      (palette P).sortedScore X R χ ζ g x y i t a := by
  simp only [SeedTests.Window.Palette.sortedScore,Window.Palette.sortedScore,
    SeedTests.Window.Palette.echoScore,Window.Palette.echoScore,
    SeedTests.Window.Palette.cellScore,Window.Palette.cellScore,
    SeedTests.Window.Palette.reward,Window.Palette.reward,strip]
  rfl

lemma layout (P : SeedTests.Window.Palette)
    (h : Window.LayoutBound S θ χ spin (palette P) X U D c ζ g) :
    SeedTests.Window.LayoutBound S θ χ spin P X U D c ζ g := by
  obtain ⟨R,hR⟩ := h
  refine ⟨tracks R,?_⟩
  intro n s x m σ hx hs hm t a
  simp only [score]
  exact hR n s x m σ hx ⟨hs.spaced,hs.avoid⟩ hm t a

lemma cell (P : SeedTests.Window.Palette)
    (h : Window.CellBound S θ χ spin (palette P) X U D c ζ) :
    SeedTests.Window.CellBound S θ χ spin P X U D c ζ := by
  obtain ⟨T,δ,hδ,h⟩ := h
  exact ⟨T,δ,hδ,fun p hp hl k hk ht => layout P (h p hp hl k hk ht)⟩

lemma short (h : Window.CellShort S θ χ) : SeedTests.Window.CellShort S θ χ := by
  filter_upwards [h] with X hx
  exact fun P hc hn ζ hζ => cell P (hx (palette P) hc hn ζ hζ)

lemma long (h : Window.CellLong S θ χ r) : SeedTests.Window.CellLong S θ χ r := by
  intro c hc
  obtain ⟨a,ha,k,hk,h⟩ := h c hc
  refine ⟨a,ha,k,hk,?_⟩
  filter_upwards [h] with X hx
  intro P hp hm hn
  obtain ⟨h₁,h₂⟩ := hx (palette P) hp hm hn
  exact ⟨cell P h₁,cell P h₂⟩

theorem transfer (h : Window.CellTests S θ χ r) :
    SeedTests.Window.CellTests S θ χ r := ⟨short h.raw,short h.twist,long h.long⟩

end Cells


open BsdClosureAttackHw

lemma trace (e : EC.Env) (p : Nat.Primes) (hp : 4 < p.val) (b : ℤ)
    (h : 2 * Real.sqrt p.val * Real.cos (e.angle p) = b) :
    SeedTests.Window.TraceAngle p (e.θ p) := by
  refine ⟨hp, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,?_⟩
  unfold EC.Base.angle at h
  split at h
  · rw [Real.cos_add_pi,mul_neg] at h
    refine ⟨-b,?_⟩
    rw [Int.cast_neg,← h,neg_neg]
  exact ⟨b,h⟩

lemma matching (he : EC.Existence) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (r : ℕ) (hr : (r : Cardinal) ≤ HW.pointRank E) :
    ∃ e : EC.Env, (r = 0 ∨ r = e.r ∧ e.Untwisted) ∧
      ∀ᶠ p in cofinite, HW.Nice E p (e.angle p) ∧
        SeedTests.Window.TraceAngle p (e.θ p) := by
  obtain ⟨W,hW,c,hc⟩ := exists_short E
  have hle : (r : Cardinal) ≤ Module.rank ℤ (W.map (Int.castRingHom ℚ)).toAffine.Point := by
    rw [← hc, (VC.equiv E c).toIntLinearEquiv.rank_eq]
    exact hr
  obtain ⟨v,hv⟩ := Module.le_rank_iff.mp hle
  obtain ⟨e,hm⟩ := he W hW r v hv
  refine ⟨e,hm.rank_or,?_⟩
  have good : ∀ᶠ p in cofinite, p ∉ e.bad :=
    e.bad.finite_toSet.subset (fun _ h => not_not.mp h)
  filter_upwards [eventually_lp hW.2.2.2 c hc,good,eventually_large 4] with p hl hp h4
  have ht := hm.cos p hp
  refine ⟨?_,trace e p h4 _ ht⟩
  intro s
  rw [HW.den,ht]
  change Polynomial.eval₂ _ _ (BsdClosureAttackHw.lp E p) = _
  rw [hl]
  simp [Polynomial.eval₂_mul,EC.curveTrace,SeedEc.curveTrace]

lemma scores (he : EC.Existence) (ht : HW.Tests)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℕ) (hr : (r : Cardinal) ≤ HW.pointRank E) :
    ∃ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ), Sᶜ.Finite ∧
      (∀ p ∈ S, HW.Nice E p (θ p)) ∧ SeedTests.Window.RadialScores S θ r := by
  obtain ⟨e,hm,hg⟩ := matching he E r hr
  let T := {p | HW.Nice E p (e.angle p) ∧ SeedTests.Window.TraceAngle p (e.θ p)}
  obtain ⟨S,hs,hf,h⟩ := ht e r hm T hg
  refine ⟨S,e.angle,hf,fun p hp => (hs hp).1,?_⟩
  exact ClosureHwCelltestsRadial (transfer h) hf (fun p hp => (hs hp).2)
    (ClosureHwKernelFactsCofinite S hf)

section Alignment
open SeedTests.Window (PPIdx ppow logp patch shift weight tent)

noncomputable def mult (q : PPIdx) : ℝ := if q.2 then 2 else 1
noncomputable def time (q : PPIdx) := mult q * logp q.1

lemma mult_eq (q : PPIdx) : mult q = ppow q := by
  simp [mult,ppow,apply_ite Nat.cast]

lemma time_eq : time = shift := by
  funext q
  rw [time,mult_eq,shift]

noncomputable def region (S : Set Nat.Primes) (d : ℝ) :=
  (show Set.Finite {q : PPIdx | q.1 ∈ S ∧ |d - time q| ≤ 1} from by
    rw [time_eq]
    exact SeedTests.Window.patch_finite S d).toFinset

noncomputable def energy (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d : ℝ) :=
  ∑ q ∈ region S d, (logp q.1 * Real.exp (-time q / 2)) * tent (d-time q) *
    (2 * Real.cos (mult q * θ q.1))

lemma energy_eq (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) :
    energy S θ = SeedTests.Window.K S θ := by
  have hr : region S = patch S := by
    funext d
    ext q
    simp only [region,patch,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,time_eq]
  funext d
  simp only [energy,hr,mult_eq,time_eq]
  rfl
end Alignment

lemma radial (he : EC.Existence) (ht : HW.Tests)
    (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] : HW.Radial E := by
  apply (PortErSeparateRadial E hE).mpr
  intro r hr
  obtain ⟨S,θ,hS,h,hk⟩ := scores he ht E r hr
  obtain ⟨hpoly,hlap⟩ := hk
  rw [← energy_eq] at hpoly hlap
  obtain ⟨L,⟨hL,hd⟩,hn,hc⟩ :=
    ClosureErCoreContinuedScores (S := S) (θ := θ) (r := r) (E := E) hS
      ⟨hpoly,hlap⟩ h
  exact ⟨L,hL,fun s hs => ⟨hd hs,hn s hs⟩,hc⟩

lemma unique (E : WeierstrassCurve ℚ) {L M : ℂ → ℂ}
    (h : HW.IsLFunction E L) (k : HW.IsLFunction E M) : L = M := by
  have hl : AnalyticOnNhd ℂ L Set.univ := fun s _ => h.1.analyticAt s
  have hm : AnalyticOnNhd ℂ M Set.univ := fun s _ => k.1.analyticAt s
  apply hl.eq_of_eventuallyEq hm (z₀ := 2)
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : (3/2 : ℝ) < (2 : ℂ).re))] with z hz
  exact (h.2 z hz).unique (k.2 z hz)

theorem upper (he : EC.Existence) (ht : HW.Tests) (hcomp : HW.CompletionExistence) :
    HW.Upper := by
  intro E hE
  obtain ⟨L,Λ,hL⟩ := hcomp E hE
  have pair : HW.RankBound E ∧ HW.EllipticRH E :=
    PortErRadialImpliesPair E hE (radial he ht E) ⟨L,hL.1⟩
  refine ⟨⟨L,hL.1,fun M hm => unique E hm hL.1⟩,?_⟩
  intro M hm
  obtain rfl := unique E hm hL.1
  refine ⟨?_,pair.1 _ hm⟩
  intro s hs h0
  apply hs.ne
  symm
  apply pair.2 _ _ hL s
  obtain ⟨N,_,h⟩ := hL.2.2.1
  rw [h s (by linarith),h0,mul_zero]

end WindowTransfer

theorem Conjectures.Bsd.ClosureErUpperOfHwTests : (Conjectures.Bsd.ErUpperMegaA.Targets.UpperArithmeticOfTests) := by
  intro _ he ht hc
  exact WindowTransfer.upper he ht hc
