import Mathlib
import Conjectures.LanglandsBridges.V4OnePlaceSiegelCover
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution
import Conjectures.LanglandsBridges.V4InnerFormLocalCharts
import Conjectures.LanglandsBridges.V4StandardLeviAutomorphicInduction.SphericalSection
import Conjectures.LanglandsBridges.V4SphericalTransformIntegralLattice
import Conjectures.LanglandsBridges.V4RestrictedQuotientSphericalSchur
import Conjectures.LanglandsBridges.V4AdelicLevelRadicalAverages

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
/-!
Adelic packets and their local spherical Hecke action.
-/

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev GM (n : ℕ) (R : Type) [Field R] := (M n R)ˣ
abbrev W (F : Type) [Field F] (n : ℕ) := TMA.G F →* Equiv.Perm (Fin n)
abbrev Pairs (r : ℕ) := Finset (Lattice r × Lattice r)

def act (τ : W F n) (g : TMA.G F) (x : M n k) : M n k :=
  Matrix.of fun i j => x (τ g⁻¹ i) (τ g⁻¹ j)

def pos (D : Pairs r) (h : Lattice r) := D.filter (fun d => 0 < pairing d.1 h)

def simple (D : Pairs r) (h : Lattice r) (d : Lattice r × Lattice r) :=
  d ∈ pos D h ∧ ∀ a ∈ pos D h, ∀ b ∈ pos D h, d.1 ≠ a.1 + b.1

def sep (x : M n (TMA.B F)) := ∀ i j, IsSeparable F (x i j)

structure Data (F : Type) [Field F] (n r : ℕ) where
  S : Set (MvPolynomial (Bi n) ℤ)
  w : Fin n → Lattice r
  D : Pairs r
  h : Lattice r
  G : Subgroup (GM n (TMA.B F))
  d : TMA.G F → G
  σ : W F n

def Data.tw (A : Data F n r) (g : TMA.G F) :
    M n (TMA.B F) →+* M n (TMA.B F) :=
  TMA.twist g ((A.σ g⁻¹)⁻¹) (A.d g).val

def Data.ds (A : Data F n r) (x : M n (TMA.B F)) : Prop :=
  sep x ∧ ∀ g, A.tw g x = x

def localSet (σ : W F n) (d : TMA.G F → GM n (TMA.B F)) (V : ValuationSubring (TMA.B F)) :=
  closure {x : M n (TMA.E V) | ∃ y, (sep y ∧ ∀ g, TMA.twist g ((σ g⁻¹)⁻¹) (d g) y = y) ∧ ∀ i j, x i j = TMA.coeV V (y i j)}

def Data.qs (A : Data F n r) (V : ValuationSubring (TMA.B F)) (a : GM n (TMA.E V)) :=
  ICv.good A.S a ∧ ∀ x : GM n (TMA.E V), ICv.good A.S x →
    (a.inv*x.val*a.val ∈ localSet A.σ (fun g => (A.d g).val) V ↔
     x.val ∈ localSet A.σ (fun _ => 1) V)

def Data.fixed (A : Data F n r) (b : Lattice r) : Prop :=
  ∀ g i, grade A.w b (A.σ g i) = grade A.w b i

structure Pinned (A : Data F n r) (u : Fin n → Lattice r) (τ : W F n)
    (L : Subgroup (GM n k)) : Prop where
  dim : 0 < n
  equations : ∀ g, g ∈ A.G ↔ ICv.good A.S g
  modelG : model A.G A.w A.D
  modelL : model L u (A.D.image Prod.swap)
  regular : ∀ d ∈ A.D, pairing d.1 A.h ≠ 0
  openKer : IsOpen (A.σ.ker : Set (TMA.G F))
  fixed : A.fixed A.h
  stable : ∀ g : TMA.G F, (A.σ g = 1 ↔ τ g = 1) ∧
    (∀ x ∈ A.G, ∃ y ∈ A.G, ∀ i j, y.val (A.σ g i) (A.σ g j) = x.val i j) ∧
    (∀ x ∈ L, ∃ y ∈ L, y.val = act τ g x.val) ∧
    (∀ i j, pairing (A.w (A.σ g i)) (u (τ g j)) = pairing (A.w i) (u j)) ∧
    ((∀ i, A.w (A.σ g i) = A.w i) → A.σ g = 1)
  pinL : ∀ d, simple A.D A.h d → ∀ t, pin L u d.2 t → ∀ g,
    (∀ i, pairing (A.w (A.σ g i)) d.2 = pairing (A.w i) d.2) → act τ g t = t
  pinG : ∀ d, simple A.D A.h d → ∀ t, pin A.G A.w d.1 t → ∀ g,
    (∀ i, pairing d.1 (u (τ g i)) = pairing d.1 (u i)) → ∀ i j, t (A.σ g i) (A.σ g j) = t i j
  locallyConstant : IsLocallyConstant A.d
  sep : ∀ g x, x ∈ A.G → DualSupport.sep x.val → DualSupport.sep (A.tw g x.val)
  law : ∀ g h, ∀ x ∈ A.G, A.tw (g*h) x.val = A.tw g (A.tw h x.val)

structure Sites (V : Place F → ValuationSubring (TMA.B F)) (n : ℕ) where
  j : ∀ v, GM n (TMA.E (V v))
  H : ∀ v, Subgroup (GM n (TMA.E (V v)))
  K : ∀ v, Subgroup (H v)

structure Valid (A : Data F n r) (C : Sites V n) : Prop where
  comap : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val
  chart : ∀ v, ICv.good A.S (C.j v) ∧ ((∃ a, A.qs (V v) a) → A.qs (V v) (C.j v))
  integral : ∀ᶠ v in cofinite, ∀ i j, (C.j v).val i j ∈ TMA.O (V v) ∧ (C.j v).inv i j ∈ TMA.O (V v)
  subgroup : ∀ v g, g ∈ C.H v ↔ ICv.good A.S g ∧
    (C.j v).inv*g.val*(C.j v).val ∈ localSet A.σ (fun g => (A.d g).val) (V v)
  level : ∀ v, ∀ g : C.H v, g ∈ C.K v ↔
    ∀ i j, g.val.val i j ∈ TMA.O (V v) ∧ g.val.inv i j ∈ TMA.O (V v)

abbrev Sites.Ad (C : Sites V n) := USieg.Ad C.K

def Sites.rat (C : Sites V n) (A : Data F n r) (x : C.Ad) : Prop :=
  ∃ y, A.ds y ∧ ∀ v, (x v).val.val = (C.j v).val * (TMA.coeV (V v)).mapMatrix y * (C.j v).inv

def Data.ch (A : Data F n r) (b : Lattice r) (a : A.G) (t : Fˣ) : M n (TMA.B F) :=
  a.val.val * Matrix.diagonal (fun i => (algebraMap F (TMA.B F) t.val) ^ grade A.w b i) * a.val.inv

def Sites.rad (C : Sites V n) (A : Data F n r) (b : Lattice r) (a : A.G) (x : C.Ad) : Prop :=
  ∀ v, let y := (C.j v).val * (TMA.coeV (V v)).mapMatrix a.val.val
       let yi := (TMA.coeV (V v)).mapMatrix a.val.inv * (C.j v).inv
       ∀ i j, grade A.w b i ≤ grade A.w b j →
         (yi*(x v).val.val*y) i j = (1 : M n (TMA.E (V v))) i j

def Sites.cusp (C : Sites V n) (A : Data F n r) (f : C.Ad → ℂ) :=
  ∀ b, (∃ e ∈ A.D, pairing e.1 b ≠ 0) → ∀ a : A.G, sep a.val.val →
    (∀ t, A.ds (A.ch b a t)) → ∀ x : C.Ad, ∃ R : Finset C.Ad, R.Nonempty ∧
    (∀ y ∈ R, C.rad A b a y) ∧ ∀ z, C.rad A b a z → (∑ y ∈ R, f (y*z*x)) = 0

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

section Group

variable {A : Type} [Group A]

def tr (a : A) (f : A → ℂ) := fun x => f (x*a)
def cyc (f : A → ℂ) := Submodule.span ℂ (Set.range fun a => tr a f)

variable [TopologicalSpace A]

def admissible (Z : Submodule ℂ (A → ℂ)) :=
  ∀ J : Subgroup A, IsOpen (J : Set A) →
    ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
      ∀ g ∈ Z, (∀ j ∈ J, tr j g = g) → g ∈ Y

def smooth (Z : Submodule ℂ (A → ℂ)) :=
  ∀ g ∈ Z, IsLocallyConstant (fun a => tr a g)

def smoothIrred (f : A → ℂ) (N : Submodule ℂ (A → ℂ)) :=
  ∀ g ∈ cyc f, IsLocallyConstant (fun a => tr a g) ∧ (g ∉ N → cyc g ⊔ N = cyc f)

end Group

def q (v : Place F) := Nat.card (IsLocalRing.ResidueField v.val)

def fr (v : Place F) (V : ValuationSubring (TMA.B F)) (g : V.decompositionSubgroup F) :=
  ∀ x : V, V.valuation ((g⁻¹).val x.val - x.val ^ q v) < 1

def unif (V : ValuationSubring (TMA.B F)) (t : TMA.E V) :=
  let base := closure (Set.range (TMA.emb V))
  t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
    (x ∈ TMA.O V ∧ (x=0 ∨ x⁻¹ ∉ TMA.O V)) ↔ ∃ y ∈ base, y ∈ TMA.O V ∧ x=t*y

def weight (ι : k ≃+* ℂ) (v : Place F) (D : Pairs r) (z : Fin r → kˣ) (e : Lattice r) :=
  (∏ i, ι (z i).val ^ e i) *
    (Real.sqrt (q v : ℝ) : ℂ) ^ (-(∑ d ∈ D, pairing d.1 e))

def Sites.fixed (C : Sites V n) (v : Place F)
    (N : Submodule ℂ (C.Ad → ℂ)) (z : C.Ad → ℂ) :=
  ∀ b ∈ C.K v, tr (RestrictedProduct.mulSingle C.K v b) z - z ∈ N

def Sites.good (C : Sites V n) (A : Data F n r) (f : C.Ad → ℂ)
    (N : Submodule ℂ (C.Ad → ℂ)) : Set (Place F) :=
  {v | A.qs (V v) (C.j v) ∧ (∀ g ∈ (V v).inertiaSubgroup F, A.σ g.val = 1) ∧
    ∃ z ∈ cyc f, z ∉ N ∧ C.fixed v N z}

def Sites.sat (C : Sites V n) (A : Data F n r) (ι : k ≃+* ℂ)
    (f : C.Ad → ℂ) (N : Submodule ℂ (C.Ad → ℂ))
    (v : Place F) (z : Fin r → kˣ) : Prop :=
  (∃ t, unif (V v) t) ∧ ∀ t, unif (V v) t →
  (∀ x : C.H v, ∃ b e, Upper t A.w A.h b e ∧ ∃ a ∈ C.K v, x = b*a) ∧
  ∃ φ : C.H v → ℂ,
    (∀ b e, Upper t A.w A.h b e → ∀ a ∈ C.K v, φ (b*a) = weight ι v (pos A.D A.h) z e) ∧
    ∀ b : C.H v, (∃ R, Reps (C.K v) b R) ∧ ∀ R, Reps (C.K v) b R →
      ∀ y ∈ cyc f, C.fixed v N y →
        (∑ a ∈ R, tr (RestrictedProduct.mulSingle C.K v a) y) - (∑ a ∈ R, φ a) • y ∈ N

structure Auto (A : Data F n r) (C : Sites V n)
    (f : C.Ad → ℂ) (N : Submodule ℂ (C.Ad → ℂ)) : Prop where
  le : N ≤ cyc f
  nonzero : f ∉ N
  stable : ∀ g ∈ N, ∀ a, tr a g ∈ N
  left : ∀ b, C.rat A b → ∀ x, f (b*x) = f x
  irred : smoothIrred f N
  adm : admissible (cyc f)

def Packet (ι : k ≃+* ℂ) (u : Fin n → Lattice r) (V : Place F → ValuationSubring (TMA.B F))
    (τ : W F n) (cp : Prop) (L : Subgroup (GM n k)) (U : Set (Place F)) (z : Place F → Fin r → kˣ) :=
  ∃ (A : Data F n r) (C : Sites V n) (f : C.Ad → ℂ) (N : Submodule ℂ (C.Ad → ℂ)),
    Pinned A u τ L ∧ Valid A C ∧ Auto A C f N ∧ C.good A f N = U ∧ Uᶜ.Finite ∧
    (∀ v ∈ U, C.sat A ι f N v (z v)) ∧ (cp → N=⊥ ∧ C.cusp A f)

def Match (u : Fin n → Lattice r) (V : Place F → ValuationSubring (TMA.B F)) (τ : W F n)
    (L : Subgroup (GM n k)) (U : Set (Place F)) (z z₀ : Place F → Fin r → kˣ) :=
  ∀ v ∈ U, ∀ g : (V v).decompositionSubgroup F, fr v (V v) g →
    ∃ a : L, tor u (z₀ v) = a.val.val * tor u (z v) * act τ g.val a.val.inv

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

theorem Data.tw_eq (A : Data F n r) (g : TMA.G F) :
    A.tw g = TMA.twist g (A.σ g) (A.d g).val := by
  rw [Data.tw,map_inv,inv_inv]

theorem Data.ds_iff (A : Data F n r) (x : M n (TMA.B F)) :
    A.ds x ↔ TMA.fixM (fun g => (A.d g).val) A.σ x := by
  simp only [Data.ds,TMA.fixM,Data.tw_eq,sep]

theorem localSet_eq (σ : W F n) (d : TMA.G F → GM n (TMA.B F)) (V : ValuationSubring (TMA.B F)) :
    localSet σ d V = closure (TMA.source d σ (TMA.coeV V)) := by
  unfold localSet
  congr 1
  ext x
  simp only [TMA.source,TMA.fixM,sep,Set.mem_ofPred_eq,map_inv,inv_inv]
  apply exists_congr
  intro y
  exact and_congr_right fun _ => Matrix.ext_iff

theorem localSet_split (σ : W F n) (V : ValuationSubring (TMA.B F)) :
    localSet σ (fun _ => 1) V =
      closure {x | ∃ y, RadA.desc σ y ∧ ∀ i j, x i j = TMA.coeV V (y i j)} := by
  rw [localSet_eq]
  congr 1
  ext x
  apply exists_congr
  intro y
  exact and_congr (RadA.fix_eq _) Matrix.ext_iff.symm

theorem Sites.good_local (hc : Valid A C) (v : Place F) (hqs : A.qs (V v) (C.j v)) :
    ∀ x, x ∈ C.H v ↔ ICv.good A.S x ∧
      x.val ∈ closure {y | ∃ z, RadA.desc A.σ z ∧ ∀ i j, y i j = TMA.coeV (V v) (z i j)} := by
  intro x
  rw [hc.subgroup,←localSet_split]
  exact and_congr_right fun h => hqs.2 x h

theorem Valid.topology (hc : Valid A C) (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hp : Pinned A u τ L) (v : Place F) :
    IsClosed (C.H v : Set (GM n (TMA.E (V v)))) ∧ IsOpen (C.K v : Set (C.H v)) ∧
      IsCompact (C.K v : Set (C.H v)) := by
  obtain ⟨H,hH,hcl,ho,hcm⟩ := TMA.setup (fun g => (A.d g).val) A.σ v (V v) (hc.comap v)
    (ZMod p) (C.j v) A.S A.G hp.equations
  have he : H = C.H v := by
    ext x
    rw [hH,hc.subgroup,localSet_eq]
    rfl
  subst H
  have hk : C.K v = TMA.cut (C.H v) (TMA.O (V v)) := by
    ext x
    rw [hc.level]
    exact ⟨fun h => ⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,
      fun h i j => ⟨h.1 i j,h.2 i j⟩⟩
  rw [hk]
  exact ⟨hcl,ho,hcm⟩

theorem Pinned.charts (hp : Pinned A u τ L) (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hv : ∀ v, (V v).comap (algebraMap F (TMA.B F)) = v.val) :
    ∃ C : Sites V n, Valid A C ∧
      ∀ᶠ v in cofinite, A.qs (V v) (C.j v) ∧ ∀ g ∈ (V v).inertiaSubgroup F, A.σ g.val = 1 := by
  obtain ⟨j,H,K,hj,hi,hH,hK,hg,_⟩ := Conjectures.LanglandsBridges.V4InnerFormLocalCharts
    p n r F A.S A.w u A.D A.h A.G A.d V A.σ τ hp.dim hp.equations hp.modelG hp.modelL.2.2.2.1
    hp.regular hp.openKer hp.fixed
    (fun g => ⟨(hp.stable g).1,(hp.stable g).2.1,(hp.stable g).2.2.2⟩) hp.pinG
    hp.locallyConstant hp.sep hp.law hv
  exact ⟨⟨j,H,K⟩,⟨hv,hj,hi,hH,hK⟩,hg⟩

theorem Valid.good (hc : Valid A C) (p : ℕ) [Fact p.Prime]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (hp : Pinned A u τ L) :
    ∀ᶠ v in cofinite, A.qs (V v) (C.j v) ∧ ∀ g ∈ (V v).inertiaSubgroup F, A.σ g.val = 1 := by
  obtain ⟨C',_,hg⟩ := hp.charts p hc.comap
  exact hg.mono fun v hv => ⟨(hc.chart v).2 ⟨C'.j v,hv.1⟩,hv.2⟩

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

/-- Each automorphic radical has bounded representatives localized at the chosen place,
up to a prescribed right level. -/
def BoundedRad (A : Data F n r) (C : Sites V n) : Prop :=
  ∀ b, (∃ e ∈ A.D, pairing e.1 b ≠ 0) → ∀ a : A.G, sep a.val.val →
    (∀ t, A.ds (A.ch b a t)) → ∀ (v : Place F) (J : Subgroup C.Ad), IsOpen (J : Set C.Ad) →
    ∃ T : Set (C.H v), IsCompact T ∧ ∀ z, C.rad A b a z →
      ∃ q, C.rat A q ∧ ∃ y ∈ T, C.rad A b a (RestrictedProduct.mulSingle C.K v y) ∧
        ∃ j ∈ J, j v = 1 ∧ z = q * RestrictedProduct.mulSingle C.K v y * j

end
end DualSupport
end

section
/- The spherical algebra is realized in the common ring of functions on
the dual torus.  Its action on one vector is recorded by a linear extension
to that ambient vector space.  No property of the extension away from the
spherical algebra is used. -/
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

namespace DuSat

abbrev Z (k : Type) [Field k] (r : ℕ) := Fin r → kˣ

def mon (ι : k ≃+* ℂ) (e : Lattice r) (z : Z k r) : ℂ := ∏ i, ι (z i).val ^ e i

def lat (A : Data F n r) (W : ValuationSubring (TMA.B F)) : Set (Lattice r) :=
  {e | ∀ g : W.decompositionSubgroup F, ∀ i, grade A.w e (A.σ g.val i) = grade A.w e i}

def uniformizer (W : ValuationSubring (TMA.B F)) : TMA.E W :=
  Classical.epsilon (unif W)

def normalized (A : Data F n r) (C : Sites V n) (ι : k ≃+* ℂ)
    (v : Place F) (z : Z k r) (φ : C.H v → ℂ) : Prop :=
  ∀ b e, Upper (uniformizer (V v)) A.w A.h b e →
    ∀ a ∈ C.K v, φ (b*a) = weight ι v (pos A.D A.h) z e

def value (A : Data F n r) (C : Sites V n) (ι : k ≃+* ℂ)
    (v : Place F) (a : C.H v) (z : Z k r) : ℂ :=
  Classical.epsilon (normalized A C ι v z) a

def reps (C : Sites V n) (v : Place F) (b : C.H v) : Finset (C.H v) :=
  Classical.epsilon (Reps (C.K v) b)

def trans (A : Data F n r) (C : Sites V n) (ι : k ≃+* ℂ)
    (v : Place F) (b : C.H v) : Z k r → ℂ :=
  ∑ a ∈ reps C v b, value A C ι v a

def alg (A : Data F n r) (C : Sites V n) (ι : k ≃+* ℂ) (v : Place F) :=
  Algebra.adjoin ℂ (Set.range (trans A C ι v))

def op (C : Sites V n) (v : Place F) (R : Finset (C.H v)) (f : C.Ad → ℂ) : C.Ad → ℂ :=
  ∑ a ∈ R, tr (RestrictedProduct.mulSingle C.K v a) f

end DuSat

open DuSat

structure SphAt (A : Data F n r) (C : Sites V n) (ι : k ≃+* ℂ)
    (v : Place F) (B : Subalgebra ℂ (Z k r → ℂ)) (z : Z k r) (f : C.Ad → ℂ) : Prop where
  qs : A.qs (V v) (C.j v)
  inertia : ∀ g ∈ (V v).inertiaSubgroup F, A.σ g.val = 1
  fixed : ∀ b ∈ C.K v, tr (RestrictedProduct.mulSingle C.K v b) f = f
  sub : B ≤ alg A C ι v
  integral : ∀ e ∈ lat A (V v), IsIntegral B (mon ι e)
  eigen : ∃ l : (Z k r → ℂ) →ₗ[ℂ] (C.Ad → ℂ),
    (∀ b R, Reps (C.K v) b R → l (trans A C ι v b) = op C v R f) ∧
    ∀ a ∈ B, l a = a z • f

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open DuSat

structure Active (A : Data F n r) (C : Sites V n) (ι : k ≃+* ℂ)
    (U : Set (Place F)) (B : Place F → Subalgebra ℂ (Z k r → ℂ))
    (z : Place F → Z k r) (f : C.Ad → ℂ) : Prop where
  nonzero : f ≠ 0
  left : ∀ b, C.rat A b → ∀ x, f (b*x) = f x
  smooth : IsLocallyConstant fun a => tr a f
  sphere : ∀ v ∈ U, SphAt A C ι v (B v) (z v) f

def Smaller (A : Data F n r) (C : Sites V n)
    (u : Fin n → Lattice r) (τ : W F n) (L : Subgroup (GM n k)) (ι : k ≃+* ℂ)
    (U : Set (Place F)) (B : Place F → Subalgebra ℂ (Z k r → ℂ))
    (z : Place F → Z k r) (f : C.Ad → ℂ) :=
  ¬ C.cusp A f → ∃ (A₀ : Data F n r) (C₀ : Sites V n) (L₀ : Subgroup (GM n k)) (f₀ : C₀.Ad → ℂ),
    A₀.D.card < A.D.card ∧ L₀ ≤ L ∧ Pinned A₀ u τ L₀ ∧ Valid A₀ C₀ ∧ Active A₀ C₀ ι U B z f₀

def ReductionStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι : k ≃+* ℂ)
    (n r : ℕ) (u : Fin n → Lattice r) (V : Place F → ValuationSubring (TMA.B F)) (τ : W F n)
    (L : Subgroup (GM n k)) (U : Set (Place F)) (B : Place F → Subalgebra ℂ (Z k r → ℂ))
    (z : Place F → Z k r) (A : Data F n r) (C : Sites V n) (f : C.Ad → ℂ),
    Pinned A u τ L → Valid A C → Uᶜ.Finite → Active A C ι U B z f →
    Smaller A C u τ L ι U B z f

def SmallModCenter (A : Data F n r) (C : Sites V n) : Prop :=
  ∀ (v : Place F) (J : Subgroup C.Ad), IsOpen (J : Set C.Ad) →
    ∃ T : Finset C.Ad, ∀ f : C.Ad → ℂ,
      (∀ b, C.rat A b → ∀ x, f (b*x) = f x) →
      (∀ j ∈ J, tr j f = f) → C.cusp A f → ∀ x, f x ≠ 0 →
      ∃ q, C.rat A q ∧ ∃ c ∈ Subgroup.center (C.H v),
        ∃ y ∈ T, ∃ j ∈ J, x = q * RestrictedProduct.mulSingle C.K v c * y * j

def CuspidalStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι : k ≃+* ℂ)
    (n r : ℕ) (u : Fin n → Lattice r) (V : Place F → ValuationSubring (TMA.B F)) (τ : W F n)
    (L : Subgroup (GM n k)) (U : Set (Place F)) (B : Place F → Subalgebra ℂ (Z k r → ℂ))
    (z : Place F → Z k r) (A : Data F n r) (C : Sites V n) (f : C.Ad → ℂ),
    Pinned A u τ L → Valid A C → Uᶜ.Finite → Active A C ι U B z f →
    U.Nonempty → SmallModCenter A C → C.cusp A f →
    ∃ h : C.Ad → ℂ, Auto A C h ⊥ ∧ C.cusp A h ∧ Active A C ι U B z h

end
end DualSupport
end

section
/- A concrete action of the Satake image, expressed using linear maps
instead of quotient representatives. We use the reindexing lemmas in
V4LocalSphericalCharacterRealization.Spectrum for vector-valued functions. -/
namespace DualSupport.DuSat
noncomputable section
open Spherical SatakeSection DoubleCoset
open scoped Classical
variable {H V X : Type} [Group H] [AddCommGroup V] [Module ℂ V]
    {K : Subgroup H} {a b : H} {R S : Finset H} {F : H → V} {p P : H → X → ℂ}

structure Family (K : Subgroup H) (p P : H → X → ℂ) : Prop where
  reps : ∀ b, ∃ R, Reps K b R
  stable : Stable K p
  one : P 1 = 1
  sum : ∀ b R, Reps K b R → ∑ a∈R, p a = P b
  mul : ∀ a b R S, Reps K a R → Reps K b S → (∑ x∈R, ∑ y∈S, p (x*y)) = P a * P b
  indep : ∀ s : Finset H, (∀ a∈s, ∀ b∈s, a ∈ doubleCoset b K K → a=b) →
    ∀ c : H → ℂ, (∀ z, (∑ b∈s, c b * P b z) = 0) → ∀ b∈s, c b=0

namespace Family
variable (h : Family K p P)
include h

lemma independent : LinearIndependent ℂ
    (fun j : DoubleCoset.Quotient (K : Set H) K => P j.out) := by
  rw [linearIndependent_iff']
  intro s g he j hj
  let u := fun i : DoubleCoset.Quotient (K : Set H) K => i.out
  have hu : Function.Injective u :=
    Function.LeftInverse.injective (g := DoubleCoset.mk K K) (fun i => out_eq' i)
  let c := fun a => g (DoubleCoset.mk K K a)
  have hc := h.indep (s.image u) (by
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hb
    have e : DoubleCoset.mk K K (u k) = DoubleCoset.mk K K (u i) := DoubleCoset.eq.mpr (mem_doubleCoset.mp hab)
    exact congrArg u ((out_eq' i).symm.trans (e.symm.trans (out_eq' k)))) c (by
      intro z
      rw [Finset.sum_image hu.injOn]
      have eq := congrFun he z
      simpa only [c,u,out_eq',Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using eq)
    (u j) (Finset.mem_image_of_mem u hj)
  simpa only [c,u,out_eq'] using hc

lemma interpolate (hf : Stable K F) :
    ∃ L : (X → ℂ) →ₗ[ℂ] V, ∀ a R, Reps K a R → L (P a) = ∑ x∈R, F x := by
  let Q := DoubleCoset.Quotient (K : Set H) K
  choose rep hr using h.reps
  let d := fun j : Q => ∑ y ∈ rep j.out, F y
  let f := Finsupp.linearCombination ℂ (fun j : Q => P j.out)
  obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.independent)
  refine ⟨(Finsupp.linearCombination ℂ d).comp l,fun a R hR => ?_⟩
  let j := DoubleCoset.mk K K a
  have hi : Reps K a (rep j.out) := same_reps (hr _) (out_eq' j)
  have eq : l (P j.out) = Finsupp.single j 1 := by
    simpa [f] using LinearMap.congr_fun hl (Finsupp.single j 1)
  have he := (h.sum a _ hi).symm.trans (h.sum _ _ (hr _))
  rw [LinearMap.comp_apply,he,eq,Finsupp.linearCombination_single,one_smul]
  simpa only [one_mul] using reindex_vector hf K.one_mem hi hR

lemma prod_mem (a b : H) : P a * P b ∈ Submodule.span ℂ (Set.range P) := by
  let W := Submodule.span ℂ (Set.range P)
  obtain ⟨R,hR⟩ := h.reps a
  obtain ⟨S,hS⟩ := h.reps b
  apply (Submodule.Quotient.mk_eq_zero W).mp
  rw [←W.mkQ_apply,←h.mul a b R S hR hS,map_sum]
  simp_rw [map_sum]
  refine product_zero hR hS (F := fun x => W.mkQ (p x))
    (fun x y hy => congrArg W.mkQ (h.stable x y hy)) ?_
  intro c
  obtain ⟨T,hT⟩ := h.reps c
  refine ⟨T,hT,?_⟩
  rw [←map_sum,h.sum c T hT,W.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Set.mem_range_self c)

lemma span_mul {x y : X → ℂ} (hx : x ∈ Submodule.span ℂ (Set.range P))
    (hy : y ∈ Submodule.span ℂ (Set.range P)) :
    x*y ∈ Submodule.span ℂ (Set.range P) := by
  let W := Submodule.span ℂ (Set.range P)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b,rfl⟩ := hy; exact h.prod_mem a b
    | zero => rw [mul_zero]; exact W.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact W.add_mem h₁ h₂
    | smul c _ _ hc => rw [mul_smul_comm]; exact W.smul_mem c hc
  | zero => rw [zero_mul]; exact W.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact W.add_mem h₁ h₂
  | smul c _ _ hc => rw [smul_mul_assoc]; exact W.smul_mem c hc

lemma span {x : X → ℂ} (hx : x ∈ Algebra.adjoin ℂ (Set.range P)) :
    x ∈ Submodule.span ℂ (Set.range P) := by
  let W := Submodule.span ℂ (Set.range P)
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one,←h.one]
    exact W.smul_mem c (Submodule.subset_span (Set.mem_range_self 1))
  | add _ _ _ _ h₁ h₂ => exact W.add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact h.span_mul h₁ h₂

lemma on_product (hR : Reps K a R) (hS : Reps K b S) (hf : Stable K F)
    (L : (X → ℂ) →ₗ[ℂ] V) (hL : ∀ c T, Reps K c T → L (P c) = ∑ y∈T, F y) :
    (∑ x∈R, ∑ y∈S, F (x*y)) = L (P a * P b) := by
  let D := fun y => F y - L (p y)
  have hD : Stable K D := fun x k hk => by simp only [D,hf x k hk,h.stable x k hk]
  have hz (c : H) : ∃ T, Reps K c T ∧ (∑ y∈T, D y) = 0 := by
    obtain ⟨T,hT⟩ := h.reps c
    refine ⟨T,hT,?_⟩
    rw [show D = (fun y => F y - L (p y)) from rfl]
    simp only [Finset.sum_sub_distrib,←map_sum,h.sum c T hT,hL c T hT,sub_self]
  have he := product_zero hR hS hD hz
  simp only [D,Finset.sum_sub_distrib,←map_sum,h.mul a b R S hR hS,sub_eq_zero] at he
  exact he

lemma linear_eq {L L' : (X → ℂ) →ₗ[ℂ] V} (he : ∀ b, L (P b) = L' (P b))
    {x} (hx : x ∈ Algebra.adjoin ℂ (Set.range P)) : L x = L' x := by
  have hm := h.span hx
  clear hx
  induction hm using Submodule.span_induction with
  | mem _ h => obtain ⟨b,rfl⟩ := h; exact he b
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
  | smul _ _ _ h => rw [map_smul,map_smul,h]

end Family
end
end DualSupport.DuSat
end

section
/- Realize at a quasi-split unramified place the transforms furnished by
V4UnramifiedCartanIwasawa and V4SphericalTransformIntegralLattice. -/
namespace DualSupport.DuSat
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData
open SatakeSection (Reps Upper)
open Conjectures.LanglandsBridges
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {C : Sites V n} {ι : k ≃+* ℂ} {v : Place F}

structure At (A : Data F n r) (C : Sites V n) (ι : k ≃+* ℂ) (v : Place F) : Prop where
  uniform : unif (V v) (uniformizer (V v))
  decomp : ∀ x : C.H v, ∃ b e, Upper (uniformizer (V v)) A.w A.h b e ∧
    ∃ a ∈ C.K v, x=b*a
  norm : ∀ z, normalized A C ι v z (fun a => value A C ι v a z)
  family : Family (C.K v) (value A C ι v) (trans A C ι v)
  sub : alg A C ι v ≤ Algebra.adjoin ℂ (mon ι '' lat A (V v))
  integral : ∀ e ∈ lat A (V v), IsIntegral (alg A C ι v) (mon ι e)
  Q : EisSat.Q v ≠ 0

lemma At.unique (h : At A C ι v) {z : Z k r} {φ : C.H v → ℂ}
    (hφ : normalized A C ι v z φ) : ∀ a, φ a = value A C ι v a z := by
  intro a
  obtain ⟨b,e,hb,k,hk,rfl⟩ := h.decomp a
  exact (hφ b e hb k hk).trans (h.norm z b e hb k hk).symm

lemma At.integral_of {B : Subalgebra ℂ (Z k r → ℂ)}
    (h : At A C ι v) (hb : ∀ e ∈ lat A (V v), IsIntegral B (mon ι e))
    {x} (hx : x ∈ alg A C ι v) : IsIntegral B x := by
  let T := (integralClosure B (Z k r → ℂ)).restrictScalars ℂ
  have he : Algebra.adjoin ℂ (mon ι '' lat A (V v)) ≤ T := by
    apply Algebra.adjoin_le
    rintro _ ⟨e,he,rfl⟩
    exact hb e he
  exact he (h.sub hx)

lemma At.congr (h : At A C ι v) {z : Z k r} {φ : C.H v → ℂ}
    (hφ : normalized A C ι v z φ) (b : C.H v) (R) (hr : Reps (C.K v) b R) :
    (∑ a∈R, φ a) = trans A C ι v b z := by
  rw [←h.family.sum b R hr,Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => h.unique hφ a

set_option maxHeartbeats 2200000 in
theorem at_of (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [IsAlgClosed k] (ι : k ≃+* ℂ)
    (ha : Pinned A u τ L) (hc : Valid A C)
    (hqs : A.qs (V v) (C.j v)) (hi : ∀ g ∈ (V v).inertiaSubgroup F, A.σ g.val = 1) :
    At A C ι v := by
  let _ : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let _ : IsDiscreteValuationRing v.val := v.property
  let _ : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  have hq : 0 < EisSat.q v := Nat.card_pos
  have hQ : EisSat.Q v ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)).ne'
  have hl := Sites.good_local hc v hqs
  let t := uniformizer (V v)
  have ht : unif (V v) t := by
    apply Classical.epsilon_spec
    exact (V4LocalSphericalCharacterRealization p n r F k ι v.val A.S A.w u A.D A.h
      A.G L (V v) A.σ τ ha.dim ha.equations ha.modelG ha.modelL ha.regular ha.openKer
      ha.fixed ha.stable ha.pinL ha.pinG (hc.comap v) hi (C.H v) (C.K v) hl (hc.level v)).1
  obtain ⟨_,_,hreps,_,_,hiw,_,hnorm⟩ :=
    V4UnramifiedCartanIwasawa p n r F k ι v.val A.S A.w u A.D A.h A.G L (V v) A.σ τ
      ha.dim ha.equations ha.modelG ha.modelL ha.regular ha.openKer ha.fixed ha.stable
      ha.pinL ha.pinG (hc.comap v) hi (C.H v) (C.K v) t hl (hc.level v) ht.1 ht.2.1 ht.2.2
  have iw (x : C.H v) : ∃ b e, Upper t A.w A.h b e ∧ ∃ y∈C.K v, x=b*y := by
    obtain ⟨e,b,hb,hb'⟩ := (hiw x).exists
    exact ⟨b,e,hb,hb'⟩
  let φ := fun z a => value A C ι v a z
  have hφ (z) : normalized A C ι v z (φ z) :=
    Classical.epsilon_spec (p:=normalized A C ι v z) (hnorm z).exists
  have hr (b : C.H v) : Reps (C.K v) b (reps C v b) :=
    Classical.epsilon_spec (hreps b)
  have hi' := V4SphericalTransformIntegralLattice p n r F k ι v.val A.S A.w u A.D A.h
    A.G L (V v) A.σ τ ha.dim ha.equations ha.modelG ha.modelL ha.regular ha.openKer
    ha.fixed ha.stable ha.pinL ha.pinG (hc.comap v) hi (C.H v) (C.K v) hl (hc.level v)
    t ht iw (reps C v) φ hr hφ
  have ht' : (fun b : C.H v => fun z => ∑ a∈reps C v b, φ z a) = trans A C ι v := by
    funext b z
    simp only [trans,Finset.sum_apply,φ]
  dsimp only at hi'
  rw [ht'] at hi'
  obtain ⟨hlin,hsub,hint⟩ := hi'
  have law (z) := SatakeSection.normalized ι z hQ (pos A.D A.h) ht.2.1 iw (φ z) (hφ z)
  have hs (a b) (hb : b ∈ C.K v) : value A C ι v (a*b) = value A C ι v a :=
    funext fun z => (law z).2.1 a b hb
  have hsum (b R) (hR : Reps (C.K v) b R) :
      (∑ a∈R, value A C ι v a) = trans A C ι v b := by
    simpa only [one_mul,trans] using
      Spherical.reindex_vector (F:=value A C ι v) hs (C.K v).one_mem hR (hr b)
  refine ⟨ht,iw,hφ,⟨hreps,hs,?_,hsum,?_,fun s hs c hz => hlin s hs c (by simpa only [←ht'] using hz)⟩,hsub,hint,hQ⟩
  · rw [←hsum 1 _ (SatakeSection.reps_one (C.K v)),Finset.sum_singleton]
    exact funext fun z => (law z).1
  intro a b R S hR hS
  rw [←hsum a _ hR,←hsum b _ hS]
  funext z
  simp only [Finset.sum_apply,Pi.mul_apply]
  change (∑ x∈R, ∑ y∈S, φ z (x*y)) = (∑ x∈R, φ z x) * (∑ y∈S, φ z y)
  simp_rw [SatakeSection.eigen (law z) hS]
  rw [←Finset.mul_sum,mul_comm]

end
end DualSupport.DuSat
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData RestrictedProduct
open SatakeSection (Reps)
open scoped Classical
open DuSat
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {C : Sites V n} {ι : k ≃+* ℂ} {v : Place F}
    {B : Subalgebra ℂ (Z k r → ℂ)} {z : Z k r} {f g : C.Ad → ℂ}
    {b : C.H v} {R : Finset (C.H v)}

namespace DuSat

def right {G : Type} [Group G] (a : G) : Module.End ℂ (G → ℂ) where
  toFun := tr a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma right_mul {G : Type} [Group G] (a b : G) (f : G → ℂ) :
    tr a (tr b f) = tr (a*b) f := by
  funext x
  simp only [tr,mul_assoc]

def opL (C : Sites V n) (v : Place F) (R : Finset (C.H v)) : Module.End ℂ (C.Ad → ℂ) :=
  ∑ a∈R, right (mulSingle C.K v a)

lemma opL_apply (C : Sites V n) (v : Place F) (R : Finset (C.H v)) (f : C.Ad → ℂ) :
    opL C v R f = op C v R f := by
  rw [opL,LinearMap.sum_apply]
  rfl

lemma tr_stable (hf : ∀ b ∈ C.K v, tr (mulSingle C.K v b) f = f) :
    Spherical.Stable (C.K v) (fun b => tr (mulSingle C.K v b) f) := by
  intro a b hb
  dsimp only
  rw [mulSingle_mul,←right_mul,hf b hb]

lemma op_fix (hf : ∀ b ∈ C.K v, tr (mulSingle C.K v b) f = f)
    (hR : Reps (C.K v) b R) :
    ∀ a ∈ C.K v, tr (mulSingle C.K v a) (op C v R f) = op C v R f := by
  intro a ha
  change right (mulSingle C.K v a) (op C v R f) = _
  rw [op,map_sum]
  have he := Spherical.reindex_vector (tr_stable hf) ha hR hR
  simp only [mulSingle_mul,←right_mul] at he
  exact he

lemma action (hs : At A C ι v) (hf : ∀ b ∈ C.K v, tr (mulSingle C.K v b) f = f)
    {l : (Z k r → ℂ) →ₗ[ℂ] (C.Ad → ℂ)}
    (hl : ∀ b R, Reps (C.K v) b R → l (trans A C ι v b) = op C v R f)
    (hR : Reps (C.K v) b R) {a} (ha : a ∈ alg A C ι v) :
    l (trans A C ι v b * a) = op C v R (l a) := by
  rw [←opL_apply]
  refine hs.family.linear_eq (L:=l.comp (LinearMap.mulLeft ℂ (trans A C ι v b)))
    (L':=(opL C v R).comp l) ?_ ha
  intro c
  obtain ⟨S,hS⟩ := hs.family.reps c
  change l (trans A C ι v b * trans A C ι v c) = opL C v R (l (trans A C ι v c))
  rw [←hs.family.on_product hR hS (tr_stable hf) l hl,hl c S hS,opL_apply]
  simp only [mulSingle_mul,←right_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (map_sum (right (mulSingle C.K v x)) (fun y => tr (mulSingle C.K v y) f) S).symm

lemma trans_mem (A : Data F n r) (C : Sites V n) (ι : k ≃+* ℂ) (v : Place F) (b : C.H v) :
    trans A C ι v b ∈ alg A C ι v := Algebra.subset_adjoin (Set.mem_range_self b)

lemma at_one (hs : At A C ι v)
    {l : (Z k r → ℂ) →ₗ[ℂ] (C.Ad → ℂ)}
    (hl : ∀ b R, Reps (C.K v) b R → l (trans A C ι v b) = op C v R f) : l 1 = f := by
  rw [←hs.family.one,hl 1 _ (SatakeSection.reps_one _),op,Finset.sum_singleton,mulSingle_one]
  funext x
  exact congrArg f (mul_one x)

end DuSat

namespace SphAt

theorem map (h : SphAt A C ι v B z f) (T : Module.End ℂ (C.Ad → ℂ))
    (ht : ∀ b : C.H v, T (tr (mulSingle C.K v b) f) = tr (mulSingle C.K v b) (T f)) :
    SphAt A C ι v B z (T f) := by
  obtain ⟨l,hl,he⟩ := h.eigen
  refine ⟨h.qs,h.inertia,fun b hb => ?_,h.sub,h.integral,T.comp l,fun b R hR => ?_,fun a ha => ?_⟩
  · rw [←ht,h.fixed b hb]
  · rw [LinearMap.comp_apply,hl b R hR,op,map_sum]
    exact Finset.sum_congr rfl (fun b _ => ht b)
  rw [LinearMap.comp_apply,he a ha,map_smul]

theorem shift (h : SphAt A C ι v B z f) (a : C.Ad) (ha : a v = 1) :
    SphAt A C ι v B z (tr a f) := by
  refine h.map (right a) fun b => ?_
  change tr a (tr (mulSingle C.K v b) f) = tr (mulSingle C.K v b) (tr a f)
  rw [right_mul,right_mul]
  apply congrArg (fun x => tr x f)
  ext w
  by_cases hw : w = v
  · subst w; simp [ha]
  simp [mulSingle_eq_of_ne _ _ hw]

theorem add (h : SphAt A C ι v B z f) (h' : SphAt A C ι v B z g) :
    SphAt A C ι v B z (f + g) := by
  obtain ⟨l,hl,he⟩ := h.eigen
  obtain ⟨m,hm,hj⟩ := h'.eigen
  refine ⟨h.qs,h.inertia,fun b hb => ?_,h.sub,h.integral,l+m,fun b R hR => ?_,fun a ha => ?_⟩
  · exact congrArg₂ (· + ·) (h.fixed b hb) (h'.fixed b hb)
  · rw [LinearMap.add_apply,hl b R hR,hm b R hR,←opL_apply,←opL_apply,←opL_apply,map_add]
  rw [LinearMap.add_apply,he a ha,hj a ha,smul_add]

theorem smul (h : SphAt A C ι v B z f) (c : ℂ) : SphAt A C ι v B z (c • f) :=
  h.map (c • LinearMap.id) (fun _ => rfl)

theorem zero (h : SphAt A C ι v B z f) : SphAt A C ι v B z 0 :=
  h.map 0 (fun _ => rfl)

theorem hecke (h : SphAt A C ι v B z f) (hs : At A C ι v)
    (hR : Reps (C.K v) b R) : SphAt A C ι v B z (op C v R f) := by
  obtain ⟨l,hl,he⟩ := h.eigen
  refine ⟨h.qs,h.inertia,op_fix h.fixed hR,h.sub,h.integral,
    l.comp (LinearMap.mulLeft ℂ (trans A C ι v b)),fun c S hS => ?_,fun a ha => ?_⟩
  · change l (trans A C ι v b * trans A C ι v c) = _
    rw [mul_comm,action hs h.fixed hl hS (trans_mem _ _ _ _ _),hl b R hR]
  change l (trans A C ι v b * a) = _
  rw [action hs h.fixed hl hR (h.sub ha),he a ha,←opL_apply,←opL_apply,map_smul]

end SphAt
end
end DualSupport
end

section
/- Initial eigenvectors and the identification at the last cuspidal layer.
The injectivity theorem is applied to the original group's parameters. -/
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData RestrictedProduct
open SatakeSection (Reps)
open Conjectures.LanglandsBridges
open scoped Classical
open DuSat
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}
    {A : Data F n r} {C : Sites V n} {ι : k ≃+* ℂ} {v : Place F}
    {B : Subalgebra ℂ (Z k r → ℂ)} {z z₀ : Z k r} {f : C.Ad → ℂ}

def DuSat.evl {X Y : Type} [AddCommGroup Y] [Module ℂ Y] (z : X) (f : Y) :
    (X → ℂ) →ₗ[ℂ] Y where
  toFun a := a z • f
  map_add' a b := add_smul (a z) (b z) f
  map_smul' c a := mul_smul c (a z) f

theorem SphAt.initial (hs : At A C ι v)
    (hqs : A.qs (V v) (C.j v)) (hi : ∀ g ∈ (V v).inertiaSubgroup F, A.σ g.val = 1)
    (hfix : ∀ b ∈ C.K v, tr (mulSingle C.K v b) f = f)
    (he : ∀ b R, Reps (C.K v) b R → op C v R f = trans A C ι v b z • f) :
    SphAt A C ι v (alg A C ι v) z f :=
  ⟨hqs,hi,hfix,le_rfl,hs.integral,evl z f,fun b R hr => (he b R hr).symm,fun _ _ => rfl⟩

theorem SphAt.agree (h : SphAt A C ι v B z f) (hs : At A C ι v) (hf : f ≠ 0)
    (he : ∀ b R, Reps (C.K v) b R → op C v R f = trans A C ι v b z₀ • f) :
    ∀ a∈B, a z₀ = a z := by
  obtain ⟨l,hl,he'⟩ := h.eigen
  have hL (b : C.H v) : evl z₀ f (trans A C ι v b) = l (trans A C ι v b) := by
    obtain ⟨R,hr⟩ := hs.family.reps b
    exact (he b R hr).symm.trans (hl b R hr).symm
  intro a ha
  have eq : a z₀ • f = a z • f :=
    (hs.family.linear_eq hL (h.sub ha)).trans (he' a ha)
  exact smul_left_injective ℂ hf eq

set_option synthInstance.maxHeartbeats 150000 in
theorem SphAt.agree_sat (h : SphAt A C ι v B z f) (hs : At A C ι v) (hf : f ≠ 0)
    (he : C.sat A ι f ⊥ v z₀) : ∀ a∈B, a z₀ = a z := by
  obtain ⟨_,φ,hφ,hrep⟩ := he.2 _ hs.uniform
  apply h.agree hs hf
  intro b R hr
  have hm : f ∈ cyc f :=
    Submodule.subset_span ⟨1,funext fun x => congrArg f (mul_one x)⟩
  have hfix : C.fixed v ⊥ f := fun b hb => by rw [h.fixed b hb,sub_self]; exact zero_mem _
  have hx := (hrep b).2 R hr f hm hfix
  rw [Submodule.mem_bot,sub_eq_zero,hs.congr (z:=z₀) hφ b R hr] at hx
  exact hx

set_option maxHeartbeats 1600000 in
theorem DuSat.twisted (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [IsAlgClosed k] (ι : k ≃+* ℂ)
    (ha : Pinned A u τ L) (hc : Valid A C)
    (hqs : A.qs (V v) (C.j v)) (hi : ∀ g ∈ (V v).inertiaSubgroup F, A.σ g.val = 1)
    (he : ∀ a ∈ alg A C ι v, a z₀ = a z)
    (g : (V v).decompositionSubgroup F) (hg : fr v (V v) g) :
    ∃ a : L, tor u z₀ = a.val.val * tor u z * act τ g.val a.val.inv := by
  have hs := at_of p ι ha hc hqs hi
  let _ : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let _ : IsDiscreteValuationRing v.val := v.property
  let _ : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  refine V4LocalTwistedSatakeInjectivity p n r F k ι v.val A.S A.w u A.D A.h A.G
    L (V v) A.σ τ ha.dim ha.equations ha.modelG ha.modelL ha.regular ha.openKer ha.fixed
    ha.stable ha.pinL ha.pinG (hc.comap v) hi g (C.H v) (C.K v) (uniformizer (V v)) z z₀
    (fun a => value A C ι v a z) (fun a => value A C ι v a z₀) hg
    (Sites.good_local hc v hqs) (hc.level v) hs.uniform.1 hs.uniform.2.1 hs.uniform.2.2
    hs.decomp (hs.norm z) (hs.norm z₀) ?_
  intro b
  refine ⟨hs.family.reps b,fun R hr => ?_⟩
  rw [hs.congr (hs.norm z) b R hr,hs.congr (hs.norm z₀) b R hr]
  exact (he _ (trans_mem _ _ _ _ _)).symm

end
end DualSupport
end

section
/- Integrality over the initial spherical algebra yields a recurrence
for each operator, even after several successive constant terms. -/
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData RestrictedProduct
open SatakeSection (Reps)
open scoped Classical
open DuSat
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}
    {A : Data F n r} {C : Sites V n} {ι : k ≃+* ℂ} {v : Place F}
    {B : Subalgebra ℂ (Z k r → ℂ)} {z : Z k r} {f : C.Ad → ℂ}
    {b : C.H v} {R : Finset (C.H v)}

set_option maxHeartbeats 800000 in
theorem SphAt.locally_finite (h : SphAt A C ι v B z f) (hs : At A C ι v)
    (hR : Reps (C.K v) b R) :
    ∃ Y : Submodule ℂ (C.Ad → ℂ), FiniteDimensional ℂ Y ∧ f ∈ Y ∧
      ∀ y ∈ Y, SphAt A C ι v B z y ∧ op C v R y ∈ Y := by
  obtain ⟨l,hl,he⟩ := h.eigen
  let t := trans A C ι v b
  let y := fun i : ℕ => l (t^i)
  let T := opL C v R
  have ht : t ∈ alg A C ι v := trans_mem _ _ _ _ _
  obtain ⟨q,hq,heq⟩ := hs.integral_of h.integral ht
  have h₀ : y 0 = f := by rw [show y 0 = l (t^0) from rfl,pow_zero,at_one hs hl]
  have hsucc (i : ℕ) : T (y i) = y (i+1) := by
    change opL C v R (l (t^i)) = l (t^(i+1))
    rw [opL_apply,pow_succ']
    exact (action hs h.fixed hl hR (pow_mem ht i)).symm
  have hsp (i : ℕ) : SphAt A C ι v B z (y i) := by
    induction i with
    | zero => rwa [h₀]
    | succ i ih => rw [←hsucc]; exact (opL_apply C v R _).symm ▸ ih.hecke hs hR
  have he' (i : ℕ) (a : B) : l (a • t^i) = a.val z • y i := by
    induction i with
    | zero =>
      rw [h₀,pow_zero,Algebra.smul_def,mul_one]
      exact he a.val a.property
    | succ i ih =>
      rw [pow_succ',←mul_smul_comm,action hs h.fixed hl hR,ih,←opL_apply,map_smul]
      · exact congrArg (a.val z • ·) (hsucc i)
      rw [Algebra.smul_def]
      exact mul_mem (h.sub a.property) (pow_mem ht _)
  let D := q.natDegree
  let Y := Submodule.span ℂ (y '' (Finset.range D : Set ℕ))
  have hy (i : ℕ) (hi : i < D) : y i ∈ Y :=
    Submodule.subset_span (Set.mem_image_of_mem y (Finset.mem_range.mpr hi))
  have hD : y D ∈ Y := by
    change Polynomial.aeval t q = 0 at heq
    rw [Polynomial.aeval_eq_sum_range,Finset.sum_range_succ,hq.coeff_natDegree,one_smul] at heq
    have hm := congrArg l heq
    rw [map_add,map_sum,map_zero,add_eq_zero_iff_neg_eq] at hm
    change l (t ^ q.natDegree) ∈ Y
    rw [←hm]
    exact Y.neg_mem (Submodule.sum_mem _ fun i hi => by
      rw [he']
      exact Y.smul_mem _ (hy _ (Finset.mem_range.mp hi)))
  have hy' (i : ℕ) (hi : i ≤ D) : y i ∈ Y := by
    rcases hi.eq_or_lt with hi|hi
    · exact hi.symm ▸ hD
    exact hy i hi
  refine ⟨Y,FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image y),
    h₀ ▸ hy' 0 (Nat.zero_le _),fun g hg => ?_⟩
  rw [←opL_apply]
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact ⟨hsp i,(hsucc i).symm ▸ hy' _ (Finset.mem_range.mp hi)⟩
  | zero => rw [map_zero]; exact ⟨h.zero,Y.zero_mem⟩
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact ⟨h₁.1.add h₂.1,Y.add_mem h₁.2 h₂.2⟩
  | smul c _ _ hc => rw [map_smul]; exact ⟨hc.1.smul c,Y.smul_mem c hc.2⟩

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

variable {A : Data F n r} {C : Sites V n}
    {u : Fin n → Lattice r} {τ : W F n} {L : Subgroup (GM n k)}

open DuSat Conjectures.LanglandsBridges
variable {ι : k ≃+* ℂ} {U : Set (Place F)} {z : Place F → Z k r}
    {B : Place F → Subalgebra ℂ (Z k r → ℂ)}
    {f : C.Ad → ℂ} {N : Submodule ℂ (C.Ad → ℂ)} {v : Place F}
variable (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

include p in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1700000 in
theorem Auto.sat [IsAlgClosed k] (ι : k ≃+* ℂ) (hp : Pinned A u τ L) (hc : Valid A C)
    (hf : Auto A C f N) (hv : v ∈ C.good A f N) :
    ∃ z : Z k r, C.sat A ι f N v z := by
  let _ : CharP F p := CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F)
    p (Fact.out : p.Prime).ne_zero
  let _ : IsDiscreteValuationRing v.val := v.property
  let _ : Finite (IsLocalRing.ResidueField v.val) := C3.FrobWork.residue_finite F (ZMod p) v
  obtain ⟨hqs,hi,hv⟩ := hv
  obtain ⟨hu,hR,iw,hsol,hcomm⟩ :=
    V4LocalSphericalCharacterRealization p n r F k ι v.val A.S A.w u A.D A.h
      A.G L (V v) A.σ τ hp.dim hp.equations hp.modelG hp.modelL hp.regular hp.openKer
      hp.fixed hp.stable hp.pinL hp.pinG (hc.comap v) hi (C.H v) (C.K v)
      (Sites.good_local hc v hqs) (hc.level v)
  obtain ⟨d,χ,hd,h1,hbi,hmul,he⟩ :=
    V4RestrictedQuotientSphericalSchur (Place F) (fun w => ↥(C.H w)) C.K v
      (fun w => (hc.topology p hp w).2) f N hf.le hf.nonzero hf.stable hf.irred
      hf.adm hv hR hcomm
  obtain ⟨z,hz⟩ := hsol d χ hd h1 hbi hmul
  refine ⟨z,hu,fun t ht => ⟨iw t ht,?_⟩⟩
  obtain ⟨φ,hφ,hs⟩ := hz t ht
  refine ⟨φ,hφ,fun b => ⟨hR b,fun R hr y hy hy' => ?_⟩⟩
  rw [hs b R hr]
  exact he b R hr y hy hy'

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1700000 in
lemma Active.good (ha : Active A C ι U B z f) :
    U ⊆ C.good A f ⊥ := by
  intro v hv
  have hs := ha.sphere v hv
  refine ⟨hs.qs,hs.inertia,f,?_,?_,?_⟩
  · exact Submodule.subset_span ⟨1,funext fun x => congrArg f (mul_one x)⟩
  · exact ha.nonzero
  intro b hb
  rw [hs.fixed b hb,sub_self]
  exact zero_mem _

include p in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1700000 in
theorem Active.end_packet [IsAlgClosed k] (hp : Pinned A u τ L) (hc : Valid A C)
    (hU : Uᶜ.Finite) (hf : Auto A C f ⊥) (hcus : C.cusp A f)
    (ha : Active A C ι U B z f) :
    ∃ U₀ z₀, Packet ι u V τ True L U₀ z₀ ∧ U ⊆ U₀ ∧
      ∀ v ∈ U, ∀ a ∈ B v, a (z₀ v) = a (z v) := by
  have hh (v : Place F) : ∃ z₀, v ∈ C.good A f ⊥ → C.sat A ι f ⊥ v z₀ := by
    by_cases hv : v ∈ C.good A f ⊥
    · obtain ⟨z₀,hz₀⟩ := hf.sat p ι hp hc hv
      exact ⟨z₀,fun _ => hz₀⟩
    exact ⟨1,fun h => (hv h).elim⟩
  choose z₀ hz₀ using hh
  refine ⟨C.good A f ⊥,z₀,
    ⟨A,C,f,⊥,hp,hc,hf,rfl,hU.subset (Set.compl_subset_compl.mpr ha.good),hz₀,
      fun _ => ⟨rfl,hcus⟩⟩,ha.good,?_⟩
  intro v hv
  have hs := ha.sphere v hv
  exact hs.agree_sat (DuSat.at_of p ι hp hc hs.qs hs.inertia) ha.nonzero (hz₀ v (ha.good hv))

end
end DualSupport
end

section
namespace DualSupport.Places
noncomputable section
open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.C3 hiding Place
open InnerTransport.Pure InnerTransport.Pure.Reduction GRSingle Filter
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

variable [AlgebraicCurve.IsCurveOver k F]

theorem prod_formula (x : F) (hx : x ≠ 0) :
    (∑ᶠ v : Place F, (Order.curve v k).ord x * (Order.curve v k).deg) = 0 := by
  have : AlgebraicCurve.HasPrincipalDivisors k F := inferInstance
  obtain ⟨D,hD,hd⟩ := this.exists_divisor x hx
  rw [←hd,AlgebraicCurve.Divisor.degree_eq_sum]
  have he : (∑ᶠ v : Place F, (Order.curve v k).ord x * (Order.curve v k).deg) =
      ∑ᶠ w : AlgebraicCurve.Place k F, D w * w.deg := by
    rw [← finsum_comp_equiv (Scalar.curveEquiv k F)]
    simp_rw [hD]
    rfl
  rw [he]
  apply finsum_eq_sum_of_support_subset
  exact fun _ h => Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp h).1

include k in
theorem infinitely_many_places (w : Place F) : Infinite (Place F) := by
  constructor
  intro hf
  let : Fintype (Place F) := Fintype.ofFinite _
  let W := fun v : Place F => Order.curve v k
  obtain ⟨u,hu⟩ := (W w).exists_ord_eq_one
  let t := u⁻¹
  have ht : (W w).ord t = -1 := by rw [show t = u⁻¹ from rfl,(W w).ord_inv,hu]
  have hn : t ≠ 0 := fun e => by rw [e,(W w).ord_zero] at ht; omega
  let q := fun v : Place F => Nat.card k ^ (W v).deg
  have hq (v) : 1 < q v := by
    have hk : 1 < Nat.card k := by
      let : Fintype k := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact one_lt_pow₀ hk (Scalar.deg_pos _).ne'
  let f := fun v => t ^ (q v) - t
  have neg (v) (hv : (W v).ord t < 0) (a) : (W v).ord (f a) < 0 := by
    have he : (W v).ord (t ^ q a) < (W v).ord t := by
      rw [←zpow_natCast,(W v).ord_zpow]
      simpa only [one_mul] using mul_lt_mul_of_neg_right (show (1 : ℤ) < q a by exact_mod_cast hq a) hv
    have hz : (W v).ord (-t) = (W v).ord t := by
      simp [AlgebraicCurve.Place.ord]
    unfold f
    rw [sub_eq_add_neg,(W v).ord_add_eq_of_lt (pow_ne_zero _ hn) (neg_ne_zero.mpr hn)
      (by rw [hz]; exact he)]
    exact he.trans hv
  have hfn (a) : f a ≠ 0 := by
    have h := neg w (by omega) a
    intro e
    rw [e,(W w).ord_zero] at h
    omega
  let b := ∏ a, f a
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hfn i)
  have prod (v) (S : Finset (Place F)) :
      (W v).ord (∏ a ∈ S, f a) = ∑ a ∈ S, (W v).ord (f a) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,
        (W v).ord_mul (hfn a) (Finset.prod_ne_zero_iff.mpr (fun i _ => hfn i)),ih]
  have hneg (v) (hv : (W v).ord t < 0) : (W v).ord (1+b) < 0 := by
    have h : (W v).ord b < 0 := by
      unfold b
      rw [prod]
      exact Finset.sum_neg (fun a _ => neg v hv a) ⟨v,Finset.mem_univ _⟩
    rw [add_comm,(W v).ord_add_eq_of_lt hb one_ne_zero (by rw [(W v).ord_one];exact h)]
    exact h
  have hpos (v) (hv : 0 ≤ (W v).ord t) : (W v).ord (1+b) = 0 := by
    have hmem := (W v).mem_toValuationSubring_of_ord_nonneg hv
    have hh : 0 < (W v).ord b := by
      unfold b
      rw [prod]
      refine Finset.sum_pos' (fun a _ => (W v).ord_nonneg_of_mem ?_) ⟨v,Finset.mem_univ _,?_⟩
      · exact sub_mem (pow_mem hmem _) hmem
      · exact (Scalar.residue_order (W v) t hmem).resolve_left (hfn v)
    rw [(W v).ord_add_eq_of_lt one_ne_zero hb (by rw [(W v).ord_one];exact hh),(W v).ord_one]
  have haw := hneg w (by omega)
  have hne : 1+b ≠ 0 := fun e => by rw [e,(W w).ord_zero] at haw; omega
  have H := prod_formula k _ hne
  rw [finsum_eq_sum_of_fintype] at H
  apply (ne_of_lt (a:=∑ v, (W v).ord (1+b) * (W v).deg) (b:=0) ?_) H
  refine Finset.sum_neg' ?_ ⟨w,Finset.mem_univ _,mul_neg_of_neg_of_pos haw
    (by exact_mod_cast Scalar.deg_pos _)⟩
  intro v _
  apply mul_nonpos_of_nonpos_of_nonneg _ (Int.natCast_nonneg _)
  exact (lt_or_ge ((W v).ord t) 0).elim (fun h => (hneg v h).le) (fun h => (hpos v h).le)

theorem cofinite_nonempty (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (U : Set (Place F)) (hU : Uᶜ.Finite) : U.Nonempty := by
  let k := ZMod p
  let : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨t,ht,hf,hs⟩ := Parameter.coordinate k F
  obtain ⟨w⟩ := Parameter.exists_place_of_coordinate k F t ht hf hs
  have := AlgebraicCurve.isCurveOver_of_transcendental ht hf hs
  have : Infinite (Place F) := infinitely_many_places k w
  exact Filter.nonempty_of_mem (Filter.mem_cofinite.mpr hU)

end
end DualSupport.Places
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open SatakeData SatakeSection Filter
open scoped Classical
variable {F k : Type} [Field F] [Field k] {n r : ℕ}
variable {V : Place F → ValuationSubring (TMA.B F)}

def Target : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] [Field k] [IsAlgClosed k] (ι : k ≃+* ℂ)
    (n r : ℕ) (u : Fin n → Lattice r) (V : Place F → ValuationSubring (TMA.B F)) (τ : W F n)
    (L : Subgroup (GM n k)) (U : Set (Place F)) (z : Place F → Fin r → kˣ),
    Packet ι u V τ False L U z →
    ∃ L₀ U₀ z₀, Packet ι u V τ True L₀ U₀ z₀ ∧ L₀ ≤ L ∧ U ⊆ U₀ ∧ Match u V τ L U z z₀

set_option maxHeartbeats 1200000 in
theorem of_target (hh : Target) : (by
  classical
  exact
∀ (p l n r:ℕ) [Fact p.Prime] [Fact l.Prime]
  (F k:Type) [Field F] [Algebra (RatFunc (ZMod p)) F]
  [FunctionField (ZMod p) F] [NormedField k] [NormedAlgebra (Padic l) k]
  [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι:k ≃+* ℂ),
  let I:=Fin n
  let J:=Fin r
  let X:=J→ ℤ
  let M:=fun R:Type=>Matrix I I R
  let pr:=fun a b:X=>∑ i,a i*b i
  let ev:=fun {R:Type} [Field R] (t:J→ Rˣ) (x:X)=>∏ i,t i^x i
  let T:=fun {R:Type} [Field R] (w:I→ X) (t:J→ Rˣ)=>
  Matrix.diagonal fun i=>(ev t (w i)).val
  let Z:=Bool×I×I
  let cd:=fun {R:Type} (a b:M R) (i:Z)=>
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
  let pin:=fun {R:Type} [Field R] (H:Subgroup (M R)ˣ) (m:I→ X) a (t:M R)=>t≠0∧
  (∀ i j,t i j≠0→ m i - m j=a)∧
∀ f:MvPolynomial Z R,(∀ x∈H,MvPolynomial.eval (cd x.val x.inv) f=0)→
  (MvPolynomial.eval₂ (Polynomial.C:R→+* Polynomial R)
  (fun i=>Polynomial.C (cd (1:M R) 1 i) +
  (Polynomial.X:Polynomial R)*Polynomial.C (cd t (-t) i)) f).coeff 1=0
  let md:=fun (R:Type) [Field R] (G:Subgroup (M R)ˣ)
  (w:I→ X) (D:Finset (X×X))=>
  let vn:=fun f:MvPolynomial Z R=>
∀ g∈G,MvPolynomial.eval (cd g.val g.inv) f=0
  let rt:=fun a:X=>a≠0∧∃ A,pin G w a A
  (∀ f h,vn (f*h)→ vn f∨vn h)∧
  (∀ g:(M R)ˣ,(∀ f,vn f→ MvPolynomial.eval (cd g.val g.inv) f=0)→ g∈G)∧
  (∀ N:Subgroup G,N.Normal→ (∀ g∈N,(g.val.val-1)^n=0)→ N=⊥)∧
  (∀ a:X,∃ e:I→ ℤ,∀ j,a j=∑ i,e i*w i j)∧
  (∀ t:(J→ Rˣ),∃ g∈G,g.val=T w t)∧
  (∀ g∈G,(∀ t:(J→ Rˣ),Commute g.val (T w t))→∃ t,g.val=T w t)∧
  (∀ a b:X,(a,b)∈D↔rt a∧pr a b=2∧
∃ g∈G,∀ t:(J→ Rˣ),g.val*T w t*g.inv=
  T w (fun i=>t i / ev t a^b i))
  let B:=AlgebraicClosure F
  let Γ:=B ≃ₐ[F] B
  let P:={v:ValuationSubring F // IsDiscreteValuationRing v}
  let q:=fun v:P=>Nat.card (IsLocalRing.ResidueField v.val)
∀ (u:I→ X) (V:P→ ValuationSubring B) (τ:Γ→* Equiv.Perm I),
  let act:=fun (g:Γ) (a:M k)=>Matrix.of fun i j=>a (τ g⁻¹ i) (τ g⁻¹ j)
  let packet:=fun (cp:Prop) (L:Subgroup (M k)ˣ) (U₀:Set P) (z:P→ J→ kˣ) =>
  ∃ (S:Set (MvPolynomial Z ℤ)) (w:I→ X) (D:Finset (X×X)) (h:X)
    (G:Subgroup (M B)ˣ) (d:Γ→ G) (σ:Γ→* Equiv.Perm I),
  let E:=fun v:P=>(V v).valuation.Completion
  let O:=fun v:P=>(Valued.v (R:=E v)).valuationSubring
  let inc:=fun v (x:B)=>(↑(WithVal.toVal (V v).valuation x):E v)
  let tw:=fun (a:G) (g:Γ) (x:M B)=>a.val.val*(Matrix.of fun i j=>
  g (x (σ g⁻¹ i) (σ g⁻¹ j)))*a.val.inv
  let sep:=fun x:M B=>∀ i j,IsSeparable F (x i j)
  let ds:=fun (e:Γ→ G) x=>sep x∧∀ g,tw (e g) g x=x
  let lc:=fun e v=>closure {a:M (E v) | ∃ b,ds e b∧∀ i j,a i j=inc v (b i j)}
  let C:=fun g=>σ g=1
  let eqs:=fun {R:Type} [Field R] (g:(M R)ˣ)=>
∀ f∈S,MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f=0
  let dg:=fun (a:X) i=>pr (w i) a
  let pos:=D.filter fun d=>0 < pr d.1 h
  let fix:=fun a=>∀ g i,dg a (σ g i)=dg a i
  let si:=fun d:X×X=>d∈pos∧∀ a∈pos,∀ b∈pos,d.1≠a.1 + b.1
  p≠l∧ 0 < n∧ (∀ g,g∈G↔eqs g)∧
  md B G w D∧ md k L u (D.image Prod.swap)∧
  (∀ d∈D,pr d.1 h≠0)∧
  IsOpen (σ.ker:Set Γ)∧ fix h∧
  (∀ g:Γ,(C g↔τ g=1)∧
  (∀ x∈G,∃ y∈G,∀ i j,y.val (σ g i) (σ g j)=x.val i j)∧
  (∀ x∈L,∃ y∈L,y.val=act g x.val)∧
  (∀ i j,pr (w (σ g i)) (u (τ g j))=pr (w i) (u j))∧
  ((∀ i,w (σ g i)=w i)→ C g))∧
  (∀ d,si d→∀ t,pin L u d.2 t→∀ g,
  (∀ i,pr (w (σ g i)) d.2=pr (w i) d.2)→ act g t=t)∧
  (∀ d,si d→∀ t,pin G w d.1 t→∀ g,
  (∀ i,pr d.1 (u (τ g i))=pr d.1 (u i))→∀ i j,t (σ g i) (σ g j)=t i j)∧
  IsLocallyConstant d∧
  (∀ g x,x∈G→ sep x.val→ sep (tw (d g) g x.val))∧
  (∀ g h,∀ x∈G,tw (d (g*h)) (g*h) x.val=tw (d g) g (tw (d h) h x.val))∧
  (∀ v,(V v).comap (algebraMap F B)=v.val)∧
∃ (j:∀ v,(M (E v))ˣ) (H:∀ v,Subgroup (M (E v))ˣ) (K:∀ v,Subgroup ↥(H v)),
  let qs:=fun v (a:(M (E v))ˣ)=>eqs a∧∀ x:(M (E v))ˣ,eqs x→
  (a.inv*x.val*a.val∈lc d v↔x.val∈lc (fun _=>1) v)
  (∀ v,eqs (j v)∧((∃ a,qs v a)→ qs v (j v)))∧
  (∀ᶠ v in Filter.cofinite,∀ a b,(j v).val a b∈O v∧(j v).inv a b∈O v)∧
  (∀ v g,g∈H v↔eqs g∧(j v).inv*g.val*(j v).val∈lc d v)∧
  (∀ v,∀ g:H v,g∈K v↔∀ a b,g.val.val a b∈O v∧g.val.inv a b∈O v)∧
  let A:=RestrictedProduct (fun v=>↥(H v)) (fun v=>(K v:Set (H v))) Filter.cofinite
  let rat:=fun x:A=>∃ y,ds d y∧∀ v,
  (x v).val.val=(j v).val*(Matrix.of fun a b=>inc v (y a b))*(j v).inv
  let tr:=fun (a:A) (f:A→ ℂ) (x:A)=>f (x*a)
  let span:=fun f=>Submodule.span ℂ (Set.range fun a=>tr a f)
∃ (f:A→ ℂ) (N:Submodule ℂ (A→ ℂ)),
  let U:={v:P | qs v (j v)∧(∀ g∈(V v).inertiaSubgroup F,C g.val)∧
∃ z∈span f,z∉N∧∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N}
  N≤ span f∧ f∉N∧ (∀ g∈N,∀ a,tr a g∈N)∧ (∀ b,rat b→∀ x,f (b*x)=f x)∧
  (∀ g∈span f,IsLocallyConstant (fun a=>tr a g)∧(g∉N→ span g ⊔ N=span f))∧
  (∀ J:Subgroup A,IsOpen (J:Set A)→∃ Y:Submodule ℂ (A→ ℂ),
  FiniteDimensional ℂ Y∧∀ g∈span f,(∀ j∈J,tr j g=g)→ g∈Y)∧
  U = U₀ ∧ Uᶜ.Finite ∧ (∀ v∈U,
  let base:=closure (Set.range fun x:F=>inc v (algebraMap F B x))
  let unif:=fun t:E v=>t∈base∧t≠0∧(∀ x∈base,
  (x∈O v∧(x=0∨x⁻¹∉O v))↔∃ y∈base,y∈O v∧x=t*y)
  (∃ t,unif t)∧∀ t,unif t→
  let upper:=fun (b:H v) (e:X)=>∀ i j,dg h i≤dg h j→
  b.val.val i j=if i=j then t^dg e i else 0
  (∀ x:H v,∃ b e,upper b e∧∃ a∈K v,x=b*a)∧
∃ φ:H v→ ℂ,
  (∀ b e,upper b e→
∀ a∈K v,φ (b*a)=(∏ i,ι (z v i).val^e i) *
  (Real.sqrt (q v:ℝ):ℂ)^(-(∑ d∈pos,pr d.1 e)))∧
∀ b:H v,
  let reps:=fun R:Finset (H v)=>
  (∀ a∈R,a∈DoubleCoset.doubleCoset b (K v) (K v))∧
∀ a:H v,a∈DoubleCoset.doubleCoset b (K v) (K v)→
∃! y:↥R,y.val⁻¹*a∈K v
  (∃ R,reps R)∧∀ R,reps R→
∀ z∈span f,(∀ b∈K v,tr (RestrictedProduct.mulSingle K v b) z-z∈N)→
  (∑ y∈R,tr (RestrictedProduct.mulSingle K v y) z) - (∑ y∈R,φ y) • z∈N)∧
  let ch:=fun (b:X) (a:G) (t:Fˣ)=>a.val.val *
  (Matrix.diagonal fun i=>(algebraMap F B t.val)^dg b i) * a.val.inv
  let rad:=fun (b:X) (a:G) (x:A)=>∀ v:P,
  let y:=(j v).val * (Matrix.of fun i j=>inc v (a.val.val i j))
  let yi:=(Matrix.of fun i j=>inc v (a.val.inv i j)) * (j v).inv
  ∀ i j,dg b i ≤ dg b j→(yi*(x v).val.val*y) i j=(1:M (E v)) i j
  (cp→N=⊥ ∧ ∀ b:X,(∃ e∈D,pr e.1 b ≠ 0)→∀ a:G,
  sep a.val.val→(∀ t:Fˣ,ds d (ch b a t))→∀ x:A,∃ R:Finset A,
  R.Nonempty ∧ (∀ y∈R,rad b a y) ∧ ∀ z:A,rad b a z→(∑ y∈R,f (y*z*x))=0)
  ∀ L U z,packet False L U z→
  ∃ L₀ U₀ z₀,packet True L₀ U₀ z₀ ∧ L₀ ≤ L ∧ U ⊆ U₀ ∧
  ∀ v∈U,∀ g:(V v).decompositionSubgroup F,
    (∀ x:V v,(V v).valuation ((g⁻¹).val x.val - x.val ^ q v) < 1) →
    ∃ a:L,T u (z₀ v)=a.val.val * T u (z v) * act g.val a.val.inv) := by

  classical
  intro p l n r _ _ F k _ _ _ _ _ _ _ ι I J X M pr ev T Z cd pin md B Γ P q u V τ act packet L U z input
  have ede : (inferInstance : DecidableEq {v : ValuationSubring F // IsDiscreteValuationRing v}) =
      (inferInstance : DecidableEq (Place F)) := Subsingleton.elim _ _
  dsimp only [inferInstance] at ede
  unfold packet at input ⊢
  rw [ede] at input ⊢
  obtain ⟨S,w,D,h,G,d,σ,hn,hg,heq,hm,hu,
    hr,ho,hf,hs,hpl,hpg,hd,hsep,hlaw,hv,j,H,K,hj,hji,hH,hK,f,N,
    hle,hne,hst,hrat,hirr,hadm,hU,hfin,hsat,_⟩ := input
  let A' : Data F n r := ⟨S,w,D,h,G,d,σ⟩
  let C : Sites V n := ⟨j,H,K⟩
  have hp : Packet ι u V τ False L U z := by
    refine ⟨A',C,f,N,⟨hg,heq,hm,hu,hr,ho,hf,hs,hpl,hpg,hd,hsep,hlaw⟩,
      ⟨hv,hj,hji,hH,hK⟩,⟨hle,hne,hst,hrat,hirr,hadm⟩,hU,?_,?_,fun h => h.elim⟩
    · rw [←hU];exact hfin
    · rw [←hU];exact hsat
  obtain ⟨L₀,U₀,z₀,⟨A₀,C₀,f₀,N₀,hp,hc,ha,he,hf,hs,hcu⟩,hle,hsub,hmatch⟩ :=
    hh p F k ι n r u V τ L U z hp
  refine ⟨L₀,U₀,z₀,?_,hle,hsub,hmatch⟩
  refine ⟨A₀.S,A₀.w,A₀.D,A₀.h,A₀.G,A₀.d,A₀.σ,hn,hp.dim,hp.equations,hp.modelG,hp.modelL,
    hp.regular,hp.openKer,hp.fixed,hp.stable,hp.pinL,hp.pinG,hp.locallyConstant,hp.sep,hp.law,
    hc.comap,C₀.j,C₀.H,C₀.K,hc.chart,hc.integral,hc.subgroup,hc.level,f₀,N₀,ha.le,ha.nonzero,
    ha.stable,ha.left,ha.irred,ha.adm,he,?_,?_,hcu⟩
  · rw [←he] at hf;exact hf
  · rw [←he] at hs;exact hs

end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan
open scoped Classical

variable {F : Type} [Field F] {n r : ℕ} {V : Place F → ValuationSubring (TMA.B F)}
namespace Sites
variable (C : Sites V n) (A : Data F n r)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem rat_one : C.rat A 1 := by
  refine ⟨1,(A.ds_iff _).mpr (TMA.fone _ _),fun v => ?_⟩
  rw [map_one,mul_one,Units.val_inv]
  rfl

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem rat_mul {x y : C.Ad} (hx : C.rat A x) (hy : C.rat A y) : C.rat A (x*y) := by
  obtain ⟨u,hu,hx⟩ := hx
  obtain ⟨w,hw,hy⟩ := hy
  refine ⟨u*w,(A.ds_iff _).mpr
    (TMA.fmul _ _ ((A.ds_iff _).mp hu) ((A.ds_iff _).mp hw)),fun v => ?_⟩
  change (x v).val.val * (y v).val.val = _
  rw [hx,hy,map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (C.j v).inv,Units.inv_val,one_mul]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
theorem rat_inv {x : C.Ad} (hx : C.rat A x) : C.rat A x⁻¹ := by
  obtain ⟨u,hu,hx⟩ := hx
  have det (v : Place F) : u.det ≠ 0 := by
    have h : ((C.j v)⁻¹ * (x v).val * C.j v).val = (TMA.coeV (V v)).mapMatrix u := by
      rw [Units.val_mul,Units.val_mul,hx]
      exact TMA.undo (C.j v)⁻¹ _
    apply (TMA.minv (TMA.coeV (V v)) u _).1
    rw [←h]
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Units.isUnit _)).ne_zero
  by_cases has : Nonempty (Place F)
  · have hdet := det has.some
    refine ⟨u⁻¹, (A.ds_iff _).mpr (TMA.finv _ _ ((A.ds_iff _).mp hu) hdet),fun v => ?_⟩
    apply (x v).val.isUnit.mul_right_inj.mp
    change (x v).val.val * (x v).val.inv = _
    rw [Units.val_inv,hx]
    simp only [mul_assoc]
    rw [←mul_assoc (C.j v).inv,Units.inv_val,one_mul]
    rw [← mul_assoc ((TMA.coeV (V v)).mapMatrix u), ← map_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),map_one,one_mul,Units.val_inv]
  · have h : x⁻¹ = 1 := RestrictedProduct.ext _ _ fun v => (has ⟨v⟩).elim
    rw [h]
    exact C.rat_one A

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
def rational : Subgroup C.Ad where
  carrier := {x | C.rat A x}
  one_mem' := C.rat_one A
  mul_mem' := C.rat_mul A
  inv_mem' := C.rat_inv A

end Sites
end
end DualSupport
end

section
namespace DualSupport
noncomputable section
open ResearchSupport.Defs.Ramanujan SatakeData SatakeSection
open scoped Classical

variable {F : Type} [Field F] {n r : ℕ}
    {V : Place F → ValuationSubring (TMA.B F)}

namespace Sites
variable (C : Sites V n) (A : Data F n r) (b : Lattice r) (a : A.G)

def frame (v : Place F) : GM n (TMA.E (V v)) :=
  C.j v * Units.map (TMA.coeV (V v)).mapMatrix.toMonoidHom a.val

def radMatrix (v : Place F) : C.Ad →* GM n (TMA.E (V v)) where
  toFun x := (MulAut.conj (C.frame A a v)⁻¹) (x v).val
  map_one' := by change MulAut.conj _ 1 = _; exact map_one _
  map_mul' x y := map_mul _ (x v).val (y v).val

theorem rad_iff_depth (x : C.Ad) :
    C.rad A b a x ↔ ∀ v, RadA.depth (grade A.w b) 1 (C.radMatrix A a v x) := by
  constructor
  · intro hx v i j hij
    rw [RadA.dif,Matrix.sub_apply,sub_eq_zero]
    have he := hx v i j (by omega)
    simpa only [radMatrix,MonoidHom.coe_mk,OneHom.coe_mk,MulAut.conj_apply,inv_inv,
      mul_inv_rev,Units.val_mul] using! he
  · intro hx v _ _ i j hij
    have he := hx v i j (by omega)
    rw [RadA.dif,Matrix.sub_apply,sub_eq_zero] at he
    simpa only [radMatrix,MonoidHom.coe_mk,OneHom.coe_mk,MulAut.conj_apply,inv_inv,
      mul_inv_rev,Units.val_mul] using! he

def radical : Subgroup C.Ad where
  carrier := {x | C.rad A b a x}
  one_mem' := (C.rad_iff_depth A b a _).mpr fun v => by rw [map_one]; exact RadA.depth.one _ _
  mul_mem' {x y} hx hy := (C.rad_iff_depth A b a _).mpr fun v => by
    rw [map_mul]
    exact ((C.rad_iff_depth A b a x).mp hx v).mul ((C.rad_iff_depth A b a y).mp hy v)
  inv_mem' {x} hx := (C.rad_iff_depth A b a _).mpr fun v => by
    rw [map_inv]
    exact ((C.rad_iff_depth A b a x).mp hx v).inv (by decide)

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem rad_finite (p : ℕ) [Fact p.Prime] [CharP F p]
    (s : Finset (C.radical A b a)) :
    ∃ H : Subgroup (C.radical A b a), Finite H ∧ ∀ x ∈ s, x ∈ H := by
  let : ∀ v, CharP (TMA.E (V v)) p := fun v =>
    CharP.of_ringHom_of_ne_zero (TMA.emb (V v)) p (Fact.out : p.Prime).ne_zero
  let : ∀ v, Algebra (ZMod p) (TMA.E (V v)) := fun v => ZMod.algebra _ _
  let ρ : C.radical A b a →* (∀ v, M n (TMA.E (V v))) :=
    { toFun := fun x v => (C.radMatrix A a v x.val).val
      map_one' := by funext v; change (C.radMatrix A a v 1).val = 1; rw [map_one]; rfl
      map_mul' := by
        intro x y
        funext v
        exact congrArg Units.val (map_mul (C.radMatrix A a v) x.val y.val) }
  have hi : Function.Injective ρ := by
    intro x y h
    apply Subtype.ext
    apply RestrictedProduct.ext
    intro v
    exact Subtype.ext ((MulAut.conj (C.frame A a v)⁻¹).injective (Units.ext (congrFun h v)))
  refine ⟨Subgroup.closure (s : Set (C.radical A b a)), ?_, fun _ h => Subgroup.subset_closure h⟩
  apply Set.finite_coe_iff.mpr
  apply RadA.finGen p ρ hi _ s.finite_toSet (RadA.bound (grade A.w b))
  intro l hl
  funext v
  apply RadA.up.finish (w := grade A.w b) (d := l.length) _ hl
  clear hl
  induction l with
  | nil =>
    change RadA.up (grade A.w b) 0 (1 : M n (TMA.E (V v)))
    intro i j h
    exact Matrix.one_apply_ne (by intro eq; subst i; omega)
  | cons x xs ih =>
    simp only [List.length_cons,List.map_cons,List.prod_cons,Pi.mul_apply]
    rw [Nat.add_comm]
    exact RadA.up.mul ((C.rad_iff_depth A b a _).mp x.val.property v) ih

end Sites

/-- A finite right translate average which is constant stays so on every
    finite subgroup containing all the sampling points. -/
theorem average_larger {U : Type} [Group U] (R : Finset U) (H : Subgroup U) [Fintype H]
    (hne : R.Nonempty) (hsub : ∀ y ∈ R, y ∈ H) (f : U → ℂ) (c : ℂ)
    (he : ∀ z : U, (∑ y ∈ R, f (y*z)) = R.card • c) :
    ∀ z : U, (∑ y : H, f (y.val*z)) = Fintype.card H • c := by
  intro z
  have eq (y : U) (hy : y ∈ R) :
      (∑ t : H, f (y * (t.val * z))) = ∑ t : H, f (t.val * z) := by
    simp only [← mul_assoc]
    exact Equiv.sum_comp (Equiv.mulLeft (⟨y,hsub y hy⟩ : H)) (fun t : H => f (t.val*z))
  have all : (∑ y ∈ R, ∑ t : H, f (y * (t.val * z))) = ∑ _ : H, R.card • c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => he _
  rw [Finset.sum_congr rfl eq, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      smul_comm (Fintype.card H) R.card c] at all
  simp only [nsmul_eq_mul] at all ⊢
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hne.card_ne_zero) all

end
end DualSupport
end
