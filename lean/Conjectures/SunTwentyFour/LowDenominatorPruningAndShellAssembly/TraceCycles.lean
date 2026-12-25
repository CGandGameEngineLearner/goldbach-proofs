import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.FixedPoints
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.TracePhase

noncomputable section
open Function Finset Polynomial
open scoped Classical
namespace SunLow

variable {p : ℕ} [Fact p.Prime] {g : Polynomial (ZMod p)} {n : ZMod p}

def price (ψ : Clo p → ℂ) (x : Point g n) := ψ x.val.2⁻¹

lemma from_extension {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (e : E →ₐ[ZMod p] Clo p) {d : ℕ} (hd : 0 < d) (hc : Fintype.card E = p^d)
    (x : E × E) :
    valid g n (e x.1,e x.2) ↔
      x ∈ cover (g.map (algebraMap (ZMod p) E)) (algebraMap (ZMod p) E n) := by
  have he (a : E) : e a ^ (p^d) = e a := by rw [← hc,← map_pow,FiniteField.pow_card]
  have hf : (g.map (algebraMap (ZMod p) E)).map e = g.map (algebraMap (ZMod p) (Clo p)) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext fun t => e.commutes t
  unfold valid cover
  rw [mem_filter]
  have heval : (g.map (algebraMap (ZMod p) (Clo p))).eval (e x.1) =
      e ((g.map (algebraMap (ZMod p) E)).eval x.1) := by
    rw [← hf]
    exact Polynomial.eval_map_apply (f:=e.toRingHom) (p:=g.map (algebraMap (ZMod p) E)) x.1
  have hr : algebraMap (ZMod p) (Clo p) n * (e x.2)^4 =
      e (algebraMap (ZMod p) E n * x.2^4) := by rw [map_mul,e.commutes,map_pow]
  simp only [mem_univ,true_and,heval,hr]
  have hne : e x.2 ≠ 0 ↔ x.2 ≠ 0 := map_ne_zero_iff e e.injective
  exact ⟨fun h => ⟨hne.mp h.1,e.injective h.2.1⟩,
    fun h => ⟨hne.mpr h.1,congrArg e h.2,d,hd,he _,he _⟩⟩

lemma moment_value (g : Polynomial (ZMod p)) (n : ZMod p)
    {z : ℂ} {ψ : Clo p → ℂ} (h0 : ψ 0 = 1)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ t : ZMod p, ψ (algebraMap (ZMod p) (Clo p) t) = z^t.val)
    (E : Type) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    (d : ℕ) (hd : 0 < d) (hc : Fintype.card E = p^d) :
    characterSum p (g.map (algebraMap (ZMod p) E)) (algebraMap (ZMod p) E n) z =
      (orbitModel g n).moment (price ψ) d := by
  let e : E →ₐ[ZMod p] Clo p := IsAlgClosed.lift
  let f := @step p _ g n
  let U := orbitModel g n
  have fix (x : Point g n) : x ∈ U.points d ↔ f^[d] x = x := by
    rw [U.memP _ hd]
    change (cyc f x).card ∣ d ↔ IsPeriodicPt f d x
    rw [cyc_card,isPeriodicPt_iff_minimalPeriod_dvd]
  unfold characterSum OrbitData.moment
  refine sum_bij (fun y hy => (⟨(e y.1,e y.2),
    (from_extension e hd hc y).mpr hy⟩ : Point g n)) ?_ ?_ ?_ ?_
  · intro y hy
    apply (fix _).mpr
    apply Subtype.ext
    rw [step_pow]
    simp only [← hc,← map_pow,FiniteField.pow_card]
  · intro x hx y hy he
    have he' : (e x.1,e x.2) = (e y.1,e y.2) := congrArg Subtype.val he
    exact Prod.ext (e.injective (Prod.mk.inj he').1) (e.injective (Prod.mk.inj he').2)
  · intro x hx
    have he := step_pow x d
    rw [show step^[d] x = x from (fix x).mp hx,← hc] at he
    obtain ⟨a,ha⟩ := fixed_image e _ (congrArg Prod.fst he.symm)
    obtain ⟨b,hb⟩ := fixed_image e _ (congrArg Prod.snd he.symm)
    have he' : (e a,e b) = x.val := Prod.ext ha hb
    exact ⟨(a,b),(from_extension e hd hc _).mp (by change valid g n (e a,e b);rw [he'];exact x.property),
      Subtype.ext he'⟩
  · intro y hy
    let x : Point g n := ⟨(e y.1,e y.2),(from_extension e hd hc y).mpr hy⟩
    have hx : f^[d] x = x := by
      apply Subtype.ext
      rw [step_pow]
      simp only [x,← hc,← map_pow,FiniteField.pow_card]
    have hv : minimalPeriod f x ∣ d := isPeriodicPt_iff_minimalPeriod_dvd.mp hx
    change z ^ (trval p y).val = OrbitData.weight (price ψ)
      ((d/(cyc f x).card) • (cyc f x).val)
    rw [orbit_product,cyc_card,Nat.mul_div_cancel' hv]
    refine (phase_product h0 hψ hp e hc y.2⁻¹).symm.trans ?_
    refine prod_congr rfl fun i _ => ?_
    unfold price f
    rw [step_pow]
    simp only [x,map_inv₀,inv_pow]

def Vanishing : Prop :=
  ∃ J : ℕ, ∀ (q : ℕ) [Fact q.Prime], 3 < q →
    ∀ (G : Polynomial (ZMod q)) (b : ZMod q), 3 ≤ G.natDegree → G.natDegree ≤ 4 →
      G.Separable → b ≠ 0 → ∀ z : ℂ, IsPrimitiveRoot z q →
      ∀ ψ : Clo q → ℂ, ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) →
      (∀ t : ZMod q, ψ (algebraMap (ZMod q) (Clo q) t) = z^t.val) →
      ∀ d, 2^J < d → (orbitModel G b).coeff (price ψ) d = 0

theorem prime_of_vanishing (hv : Vanishing) : PrimeBound := by
  apply prime_of_polynomiality
  obtain ⟨J,h⟩ := hv
  refine ⟨J,?_⟩
  intro q hq h3 G b hl hu hs hb z hz
  obtain ⟨ψ,h0,hψ,hp⟩ := phase_exists (Ω:=Clo q) hz
  let U := orbitModel G b
  exact ⟨U.coeff (price ψ), U.moment (price ψ), U.coeff_zero _,
    h q h3 G b hl hu hs hb z hz ψ h0 hψ hp, U.newton_relation _,
    fun E _ _ _ _ d hd hc => moment_value G b h0 hψ hp E d hd hc⟩

end SunLow
