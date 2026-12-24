import Conjectures.Bsd.ClosureDotPort02.HwThetaPencil
import Conjectures.Bsd.ClosureOaiPort05.OAI_NumberTheory_RankCircuits_Spectral_Codes
import Conjectures.Bsd.ClosureEcExistence.EcRelief

-- Adapted from Spectral/Series a8767bc3eb6aa4692f92df724957f9f12d4653c1 and Spectral/Test 5062d07f0de112079b619c8c9cd4ee46656de572.
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC

variable {X Y : Type*} {T : Theta}

/-- A unary complete series sampled on the grid. Uses points on the cover. -/
def series (T : Theta) (d : ℤ) (z : Z) (x : X → Z) :=
  pull x (T.space d z)

variable {d e : ℤ} {z w : Z} {x : X → Z} {u : X → ℂ}

theorem mem_series :
    u ∈ series T d z x ↔ ∃ f, T.Sec d z f ∧ (fun i => f (x i)) = u := Iff.rfl

theorem mem_series_of {f} (hf : T.Sec d z f) (x : X → Z) :
    (fun i => f (x i)) ∈ series T d z x := mem_series.mpr ⟨_, hf, rfl⟩

theorem series_zero : series T 0 0 x = 1 := by
  rw [series, space_zero, map_one]

theorem pull_series (p : Y → X) :
    pull p (series T d z x) = series T d z (x ∘ p) := pull_pull ..

theorem series_mul :
    series T d z x * series T e w x ≤ series T (d+e) (z+w) x := by
  unfold series
  rw [← map_mul]
  exact pull_mono _ (Submodule.mul_le.mpr fun _ h₁ _ h₂ => Theta.Sec.mul h₁ h₂)

theorem series_mono [Finite X] (gap : d + 2 ≤ e) :
    Below (series T d z x) (series T e w x) := by
  obtain ⟨f,hf,n⟩ := exists_nonzero T (d := e-d) (by omega) (w-z) x
  refine ⟨fun i => f (x i), n, fun v hv => ?_⟩
  have h := series_mul (Submodule.mul_mem_mul (mem_series_of hf x) hv)
  rwa [sub_add_cancel, sub_add_cancel] at h

theorem series_lift {y : X → Z} (e : ∀ i, pr (x i) = pr (y i)) :
    Below (series T d z x) (series T d z y) := by
  refine ⟨fun i => mult (y i - x i) (x i) ^ d,
    fun _ => zpow_ne_zero _ (mult_ne _ _), fun v hv => ?_⟩
  obtain ⟨f,hf,rfl⟩ := mem_series.mp hv
  exact mem_series.mpr ⟨_, hf, funext fun i => hf.per.congr (e i).symm⟩

theorem series_label (e : pr z = pr w) :
    Below (series T d z x) (series T d w x) := by
  refine ⟨fun i => phase (w-z) (x i) ^ 2,
    fun _ => pow_ne_zero _ (phase.ne_zero _ _), fun v hv => ?_⟩
  obtain ⟨f,hf,rfl⟩ := mem_series.mp hv
  exact mem_series.mpr ⟨_, hf.relabel e.symm, funext fun _ => mul_comm ..⟩

namespace Pencil

/-- A pencil reads values `u` at `x`, with nonzero denominator. -/
def Reads (p : Pencil T) (x : X → Z) (u : X → ℂ) : Prop :=
  ∀ i, p.den (x i) ≠ 0 ∧ p.num (x i) = p.den (x i) * u i

variable {p q : Pencil T}

theorem Reads.pullback (h : p.Reads x u) (r : Y → X) :
    p.Reads (x ∘ r) (u ∘ r) := fun _ => h _

theorem Reads.lift (h : p.Reads x u) {y} (e : ∀ i, pr (y i) = pr (x i)) :
    p.Reads y u := by
  intro i
  rw [p.den_sec.per.congr (e i), p.num_sec.per.congr (e i), (h i).2, ← mul_assoc]
  exact ⟨mul_ne_zero (zpow_ne_zero _ (mult_ne _ _)) (h i).1, rfl⟩

theorem Reads.below (h : p.Reads x u) :
    Below (cell u) (series T 2 p.label x) :=
  below_cell.mpr ⟨_, fun i => (h i).1, mem_series_of p.den_sec x,
    mem_series.mpr ⟨_, p.num_sec, funext fun i => (h i).2⟩⟩

theorem Reads.above (h : p.Reads x u) :
    Below (series T 2 p.label x) (cell u) := by
  rw [series, p.span, pull_span, Set.image_pair]
  let k := fun i => (p.den (x i))⁻¹
  refine Below.of_span (k := k) (fun i => inv_ne_zero (h i).1) ?_
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · have e : k * (p.den ∘ x) = 1 := funext fun i => inv_mul_cancel₀ (h i).1
    rw [e]; exact one_mem_cell _
  · rw [Set.mem_singleton_iff.mp hv]
    have e : k * (p.num ∘ x) = u := funext fun i => by
      simp only [Pi.mul_apply, Function.comp_apply, k, (h i).2]
      rw [inv_mul_cancel_left₀ (h i).1]
    rw [e]; exact mem_cell _

/-- Erosion ingredient: one main probe and one helper probe. -/
theorem Reads.cover [Finite X] {v : X → ℂ}
    (hu : p.Reads x u) (hv : q.Reads x v) (hne : pr q.label ≠ pr p.label)
    {k : ℕ} (gap : d ≤ 2 * k) :
    Below (series T d z x) (cell u ^ k * cell v) := by
  refine Below.trans ?_ ((hu.above.pow k).mul hv.above)
  unfold series
  rw [← map_pow, ← map_mul, p.pow_space q hne]
  exact series_mono (by omega)

theorem Reads.pairs {v : X → ℂ}
    (hu : p.Reads x u) (hv : q.Reads x v) (hne : pr q.label ≠ pr p.label) (k : ℕ) :
    Below (series T (4*k) (k • (p.label + q.label)) x) ((cell u * cell v)^k) := by
  rw [series, ← p.pairs q hne, map_pow, map_mul]
  exact (hu.above.mul hv.above).pow _

end Pencil

end OAI.NumberTheory.RankCircuits.Spectral

namespace OAI.NumberTheory.RankCircuits.Spectral

open EC

variable {E : Env}

/-- A degree-two pencil ratio, entirely unit-valued on the master grid. -/
structure Test (J : Job E) extends Pencil E.T where
  read : Grid J.d → J.K
  read_ne : ∀ p, read p ≠ 0
  agree : ∀ p : Grid J.d, toPencil.val p = J.incl (read p)

namespace Test

variable {J : Job E}

theorem eval (t : Test J) (p : Grid J.d) (x : Z) (hx : pr x = p) :
    t.num x / t.den x = J.incl (t.read p) := by
  rw [← Pencil.val_pr, hx, t.agree]

theorem reads {S : Type*} (t : Test J) (p : S → Grid J.d) (x : S → Z)
    (hx : ∀ s, pr (x s) = p s) :
    t.toPencil.Reads x (J.incl ∘ t.read ∘ p) := by
  intro s
  have eq := t.eval _ _ (hx s)
  have h : t.den (x s) ≠ 0 := fun hn => by
    rw [hn, div_zero] at eq
    exact (map_ne_zero J.incl).mpr (t.read_ne _) eq.symm
  exact ⟨h, by rw [mul_comm]; exact (div_eq_iff h).mp eq⟩

def flip (t : Test J) : Test J where
  toPencil := t.toPencil.flip
  read p := t.read (-p)
  read_ne p := t.read_ne _
  agree p := t.eval _ _ (by rw [map_neg, pr_up]; rfl)

@[simp] lemma flip_label (t : Test J) : t.flip.label = -t.label := rfl
@[simp] lemma flip_read (t : Test J) (p : Grid J.d) :
    t.flip.read p = t.read (-p) := rfl

/-- Multiply the numerator by a nonzero field scalar. -/
def scale (t : Test J) (a : J.K) (h : a ≠ 0) : Test J where
  label := t.label
  den := t.den
  num x := J.incl a * t.num x
  den_sec := t.den_sec
  num_sec := t.num_sec.const_mul _
  cover x := (t.cover x).imp_right (mul_ne_zero ((map_ne_zero _).mpr h))
  read p := a * t.read p
  read_ne p := mul_ne_zero h (t.read_ne p)
  agree p := by
    rw [Pencil.val, map_mul, ← t.agree, Pencil.val, ← mul_div_assoc]

/-- Cheap test on the master grid, in both directions. The
unnormalized bound is ample on the log scale (job index reads
the exponent of the level). -/
def Blue (t : Test J) : Prop :=
  ∀ p, E.TwoWay ((J.k : ℝ)^100) (J.incl (t.read p))

theorem Blue.flip {t : Test J} (h : Blue t) : Blue t.flip := fun _ => h _

end Test

end OAI.NumberTheory.RankCircuits.Spectral
