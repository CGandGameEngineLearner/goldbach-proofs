-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Zeros.Series.Line
import GaussianModel.QuaternionForms.Zeros.Basic.ProperFunctions

noncomputable section
namespace QuaternionForms.SeriesFamily
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Products
open scoped ENNReal NNReal Polynomial

variable {B B' B₁ ι ι' ι₁ κ κ' κ₁ : Type} [NRing B] [NRing B'] [NRing B₁] [HasConst B] [HasConst B'] [HasConst B₁] [Nontrivial B]
  [Nontrivial B'] [Nontrivial B₁] [Fintype ι] [Fintype ι'] [Fintype ι₁] [Countable κ] [Countable κ'] [Countable κ₁]

section
variable (F : SeriesFamily B ι κ)

theorem nonempty_model : Nonempty F.Model := by
  obtain ⟨τ, -, o, a, x⟩ := ScalarPolynomialRing.exists_act (z := ()) (Series.constHom ι B).toAct (Sum.elim .X F) (by simp)
    (by rintro (i | i) (j | j) <;> simp [F.comm, MvPowerSeries.commute_X, Commute.symm])
    (fun _ i _ p => (Series.C_apart (p.symm.apply i).symm).comm) apart_unit apart_unit
  obtain ⟨Q, _, χ, φ, -, -, inj, e, -⟩ := Act.exists_joint₂ (z := ()) τ τ rfl τ.commutes_self apart_unit apart_unit
  have : τ.Unital := ⟨by simp [o]⟩
  have : χ.Unital := ⟨by simpa using e.one⟩
  obtain ⟨R, _, p, ρ, _, s, inj, e⟩ : ∃ (R : Type) (_ : NRing R) (p : ScalarPolynomialRing (ι ⊕ κ) B →ᵣ R) (ρ : Act R (MvPowerSeries ι B)),
      ρ.Unital ∧ Surjective p ∧ Injective ρ ∧ (ρ.comp p.toAct).Agrees τ :=
    ⟨φ.range, inferInstance, φ.codRestrict φ.range fun a => ⟨a, rfl⟩, χ.comp φ.range.incl.toAct, inferInstance,
      fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e⟩, inj.comp Subtype.val_injective, e⟩
  have fix i (g : 𝔖) : g • p (.X i) = p (.X i) := by rw [← map_smul, ScalarPolynomialRing.smul_X]
  replace x i := (e.apply_hom (a := .X i) (by apart) (by apart)).trans (x i)
  obtain ⟨k, _, c, -⟩ := ‹HasConst B›.out
  let L (i : ι) : Leg B R := ⟨k, Free, seriesLine k, c, Free.lift _ (fix (.inl i))⟩
  have l i : (germ ρ).comap (L i).incl = .of ((recast c (.punit i)).comp (Free.series k)) :=
    Free.germ_ext (by simp [L, x, Free.series, PowerSeries.X]; rfl)
  refine ⟨R, mkVariety (ScalarPolynomialRing.serves_C.comp_surjective s) ρ (germ_eq.2 ((e.comp_right (by apart) (by apart)).trans a)) L
    (fun i => ⟨1, by rw [one_smul]; exact l i⟩) (fun i j _ => by simpa only [l] using Germ.of_apart), fun i => p (.X (.inl i)), fun i => p (.X (.inr i)),
    fun _ _ => fix .., fun _ _ => fix .., fun _ => x _, fun _ => x _, inj,
    fun Q a b c => s.forall.2 (ScalarPolynomialRing.mem (Q := Q.comap p.toRingHom) a (Sum.rec b c)), fun {i n ξ} => ⟨?_, ?_⟩⟩
  · rintro ⟨a, h, e⟩
    obtain ⟨m, n, h⟩ := (isParam_poly c (p := Free.of.symm a)).1 h
    exact ⟨m, _, n, h, e⟩
  · rintro ⟨m, a, n, h, e⟩
    exact ⟨Free.of a, (isParam_poly c).2 ⟨m, n, h⟩, e⟩

def model : F.Model := F.nonempty_model.some
def Alg : Type := F.model.Alg
instance : NRing F.Alg := F.model.ring
def variety : Variety B F.Alg ι := F.model.variety

def var : ι → F.Alg := F.model.var

def fn : κ → F.Alg := F.model.fn

def coord (k : κ) (x : Pt F.Alg) : ℝ≥0∞ := x.len (F.fn k)

@[simp] theorem smul_var (g : 𝔖) (i) : g • F.var i = F.var i := F.model.smul_var g i
@[simp] theorem smul_fn (g : 𝔖) (k) : g • F.fn k = F.fn k := F.model.smul_fn g k
@[simp] theorem act_var (i) : F.variety.act (F.var i) = .X i := F.model.act_var i
@[simp] theorem act_fn (k) : F.variety.act (F.fn k) = F k := F.model.act_fn k

theorem param_var (i) : F.variety.Param i 1 (F.var i) := F.model.param.2 ⟨1, .X, by simp, ⟨one_pos, by simp, by simp, by simp⟩, Polynomial.aeval_X (F.var i)⟩
theorem depth_eq (i x) : F.variety.depth i x = x.len (F.var i) := by simp [(F.param_var i).len_eq]
@[fun_prop] theorem continuous_coord (k) : Continuous (F.coord k) := continuous_len_scalar (F.smul_fn · k)

theorem generate (Q : Subring F.Alg) (p : ∀ c, F.variety.alg c ∈ Q) (q : ∀ i, Sum.elim F.var F.fn i ∈ Q) : ∀ a, a ∈ Q :=
  F.model.generate Q p (fun i => q (.inl i)) fun k => q (.inr k)

end

section
variable {F : SeriesFamily B ι κ} {H : SeriesFamily B₁ ι₁ κ₁} {G : SeriesFamily B' ι' κ'}

structure Sends (π : F.variety.Hom G.variety) (j : κ → κ') : Prop where
  var (i) : π.ring (F.var i) = G.var (π.line i)
  fn (k) : π.ring (F.fn k) = G.fn (j k)

variable {π : F.variety.Hom G.variety} {σ : H.variety.Hom G.variety} {j : κ → κ'} {j₁ : κ₁ → κ'}

theorem Sends.coord (h : Sends π j) (k) (x : Pt G.Alg) : F.coord k (x.comap π.ring) = G.coord (j k) x := congrArg x.len (h.fn k)

theorem Sends.fixed (h : Sends π j) (g : 𝔖) (e : g • (fun k => G (j k)) = fun k => G (j k)) :
    g • (germ G.variety.act).comap π.ring = (germ G.variety.act).comap π.ring :=
  germ_scalars (ρ := g • G.variety.act.comp π.ring.toAct) (τ := G.variety.act.comp π.ring.toAct) _ (by simp) F.generate
    (by rw [← Germ.smul_germ, ← Germ.comap_germ, Germ.comap_copy, ← Germ.comap_comp, germ_base π.ring_alg, Germ.copy_of])
    (by simpa [Act.smul_apply, h.var, h.fn] using congrFun e)

theorem Sends.indep (h : Sends π j) (h₁ : Sends σ j₁) (l : ∀ i i₁, π.line i ≠ σ.line i₁) (p : (fun k => G (j k)) ⫫ fun k => G (j₁ k)) :
    π.Indep σ :=
  indep_iff.2 ⟨l, ((p.of h.fixed).symm.of h₁.fixed).symm⟩

end

end QuaternionForms.SeriesFamily
