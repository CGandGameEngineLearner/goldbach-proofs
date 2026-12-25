import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvJetsComplete.M02cGreen
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
Finite-stage transfer interface (`ball`, `slice`, `polys`, `Record`,
`FiniteAPI`, `Table`, `Transmit`), wired directly onto
`Conjectures.Bsd.ClosureShaAvArenaV2` (`ArenaV`, `SwitchV`, `ArchKitV`,
`CoordV`, `PadV`, `pIndex`, `pLvl`, `pdF`, `pΓ`, `pGrid`, `formalTauV`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Jets/{Interpolation,Track}.lean
  OAI/NumberTheory/ShaAV/SF/Jets/{FiniteAPI,Table,Transmit}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical Polynomial

/-! ## Integral polynomials over a local slice and `Record` -/

section PolysAndRecord

variable {B : Type*} [CommRing B]

def polys (R : Subring B) : Subring B[X] := liftsRing R.subtype

namespace polys
variable {R : Subring B} {f g : B[X]}

lemma mem : f ∈ polys R ↔ ∀ n, f.coeff n ∈ R := by
  simp [polys, ← lifts_iff_liftsRing, lifts_iff_coeff_lifts]

lemma cf (h : f ∈ polys R) : ∀ n, f.coeff n ∈ R := mem.mp h

lemma c {a} (ha : a ∈ R) : C a ∈ polys R := by
  rw [mem]
  intro n; rw [coeff_C]; split <;> simp_all

lemma x : X ∈ polys R := X_mem_lifts _

lemma lift : f ∈ polys R ↔ ∃ f' : R[X], f'.map R.subtype = f := mem_lifts _

lemma comp (hf : f ∈ polys R) (hg : g ∈ polys R) : f.comp g ∈ polys R := by
  obtain ⟨a, rfl⟩ := lift.mp hf
  obtain ⟨b, rfl⟩ := lift.mp hg
  exact lift.mpr ⟨a.comp b, by rw [map_comp]⟩

lemma eval (hf : f ∈ polys R) {a} (ha : a ∈ R) : f.eval a ∈ R := by
  simpa using cf (comp hf (c ha)) 0

lemma tail (hf : f ∈ polys R) {a} (ha : a ∈ R) :
    ∃ g ∈ polys R, ∀ b, f.eval b - f.eval a = (b - a) * g.eval b := by
  refine ⟨f /ₘ (X - C a), ?_, ?_⟩
  · obtain ⟨f', rfl⟩ := lift.mp hf
    refine lift.mpr ⟨f' /ₘ (X - C ⟨a, ha⟩), ?_⟩
    rw [map_divByMonic _ (monic_X_sub_C _)]
    simp
  intro b
  have h := congrArg (Polynomial.eval b) (modByMonic_add_div f (X - C a))
  simp [modByMonic_X_sub_C_eq_C_eval] at h
  rw [← h]; abel

end polys

def ball {p : Nat.Primes} (e : ℂ ≃+* Cp p) : Subring ℂ :=
  (Pl.cpInt p).toSubring.comap e

def slice (K : Amb) {p : Nat.Primes} (e : ℂ ≃+* Cp p) : Subring ℂ :=
  K.toSubring ⊓ ball e

/-- Up to truncation, a common polynomial in `Y` with integral coefficients in `K`. -/
def Record (K : Amb) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {I : Type*} (Y : I → ℂ[X]) {k : ℕ} (x : I → Jet k ℂ) : Prop :=
  ∃ g ∈ polys (slice K e), ∀ i, x i = Jet.trunc k (g.comp (Y i))

end PolysAndRecord

namespace Raw

section
variable {I J : Type}

/-- A finite matrix's coefficient field. -/
def Based (K : Amb) (M : Matrix I I ℂ) : Prop :=
  ∀ x y, M x y ∈ K

/-- Joint logarithmic height bound. -/
def Cost (M : Matrix I J ℂ) (c : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ c ∧
    ∀ w x y, w.v (M x y) ≤ Real.exp (f w)

/-- Series growth, log-linear in probe degree and packet scale. -/
def SeriesCost (j : ℕ) (M : Matrix I J (PowerSeries ℂ)) (c : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ c ∧
    ∀ w x y (n : ℕ), w.v (PowerSeries.coeff n (M x y)) ≤ Real.exp ((j + (n : ℝ)) * f w)

/-- Series growth with specified slope function (for clearing denominators). -/
def SlopedCost (j : ℕ) (slope : World → ℝ) (M : Matrix I J (PowerSeries ℂ)) (c : ℝ) : Prop :=
  WFinite slope ∧ (∀ w, 0 ≤ slope w) ∧
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f + asum slope ≤ c ∧
    ∀ w x y (n : ℕ), w.v (PowerSeries.coeff n (M x y)) ≤ Real.exp (j * f w + n * slope w)

/-- Joint record of a power-series matrix at each finite probe length. -/
def Records (K : Amb) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {T : Type} (Y : T → Polynomial ℂ) (M : T → Matrix I I (PowerSeries ℂ)) : Prop :=
  ∀ k x y, Record K e Y (fun t => Jet.psCut k (M t x y))

/-- Coordinates supporting local automorphisms, including the determinant condition. -/
structure LocalGL [Fintype I] [DecidableEq I] {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    (M : Matrix I I ℂ) : Prop where
  entry : letI : Fact p.val.Prime := ⟨p.property⟩; ∀ x y, ‖e (M x y)‖ ≤ 1
  det : letI : Fact p.val.Prime := ⟨p.property⟩; ‖e M.det‖ = 1

end

/-- A slot-index flag is chosen when replicating. -/
def FitsPad (g j : ℕ) {I : Type} [Fintype I]
    (wt : I → ℝ) (edge : ℝ) (fek : Prop) (ε : ℝ) : Prop :=
  ∃ n : ℕ, (1 - ε) * Fintype.card (PadV g j) ≤ (n : ℝ) * Fintype.card I ∧
    ∃ f : Fin n × I ↪ PadV g j, fek →
      (∀ s x y (m : ℕ), 0 < m → wt y ≤ wt x + m →
        (f (s, y)).2.val ≤ (f (s, x)).2.val + m) ∧
      (∀ s x (m : ℕ), edge ≤ wt x + m → j ≤ (f (s, x)).2.val + m)

/-- Packet slots at a particular scale. -/
structure Shape where
  I : Type
  [ft : Fintype I]
  [dec : DecidableEq I]
  wt : I → ℝ
  edge : ℝ

instance (s : Shape) : Fintype s.I := s.ft
instance (s : Shape) : DecidableEq s.I := s.dec

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

/-- Packet-independent data: sites and paths at grid level `d`. -/
structure Domain (A : ArenaV u K) (d : ℕ) where
  Site : A.Zone → Prop
  tor : pΓ u → A.Zone
  tor_zero : tor 0 = A.zero.zero
  site_tor : ∀ t, Site (tor t)
  site_z : ∀ {M : Type} (S : SwitchV A M) i, pLvl u i = d → ∀ σ, Site (S.z i σ)
  Path : Type
  still : Path
  axis : Fin u.dim → Path

variable {A : ArenaV u K} {d : ℕ} [NeZero d] {D : Domain A d}

abbrev Slot (u : ParamV) (d : ℕ) (I : Type) := pGrid u d × I
abbrev Spur (u : ParamV) (d : ℕ) (I : Type) (k : ℕ) := Slot u d I × Fin k

/-- Raw matrices of a fixed size, over all arcs at once. -/
structure Pack (D : Domain A d) (shape : Shape) where
  eval : A.Zone → D.Path → Matrix (Slot u d shape.I) (Slot u d shape.I) (PowerSeries ℂ)
  center : A.Zone → Matrix (Slot u d shape.I) (Slot u d shape.I) ℂ

variable {s : Shape}

def Pack.forward (P : Pack D s) (z : A.Zone) (a : D.Path) (k : ℕ) :
    Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ :=
  Jet.press k (P.eval z a)

/-- The allowed center price per unit packet scale. -/
def charge (u : ParamV) : pIndex u → ℝ
  | none => u.X ^ 33
  | some _ => (u.D : ℝ) ^ 2 / u.P ^ (Param.C + 200 * Param.A)

/-- Basic correctness and costs uniform across sites. -/
structure Static (j : ℕ) (P : Pack D s) : Prop where
  based : ∀ z, D.Site z → ∀ a x y n, PowerSeries.coeff n (P.eval z a x y) ∈ K
  center : ∀ z, D.Site z → ∀ a x y,
    PowerSeries.constantCoeff (P.eval z a x y) = P.center z x y
  still : ∀ z, D.Site z → ∀ x y, P.eval z D.still x y = PowerSeries.C (P.center z x y)
  identity : P.center A.zero.zero = 1
  gl : ∀ z, D.Site z → ∀ q, q = A.p ∨ A.Hot q →
    ∀ e : ℂ ≃+* Cp q, LocalGL e (P.center z)
  price : ∀ {M : Type} (S : SwitchV A M) i, pLvl u i = d →
    ∀ σ, Cost (P.center (S.z i σ)) (j * charge u i)

/-- Off-block localization modulo a low-rank matrix plus exponentially small error. -/
def Localized (A : ArenaV u K) {ι : Type} [Fintype ι]
    (j : ℕ) (rev : ι → ℕ) (point : ι → pGrid u d)
    (t : Xtor u.dim) (ε τ R : ℝ) (M : Matrix ι ι ℂ) : Prop :=
  ∀ v : Arch K, ∃ e : AutC, (∀ x : K, e x = v x) ∧
    ∀ a : ℝ, 0 ≤ a →
    (∀ x y, ‖e (M x y)‖ ≤ Real.exp (((j : ℝ) + rev y - rev x) * a)) →
    ∃ src dst : pGrid u d → pGrid u u.D,
      (t = 0 → src = dst) ∧
      (∀ g : pGrid u d, dist (A.lens v g.val) (src g : Xtor u.dim) ≤ R) ∧
      (∀ g : pGrid u d, dist (A.lens v (g.val + t)) (dst g : Xtor u.dim) ≤ R) ∧
      ∃ F : Matrix ι ι ℂ,
        (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
          ∀ x y, ‖(if dst (point x) = src (point y) then 0 else e (M x y)) - F x y‖ ≤
            Real.exp (((j : ℝ) + rev y - rev x) * a - τ)

structure TestLoc (j : ℕ) (P : Pack D s) (factor : ℝ) : Prop where
  tor : d < u.D → ∀ t, Localized A j (fun _ => 0) Prod.fst (A.iso t).val
    (factor / u.L ^ 30) (j * u.L ^ 3505) (u.L ^ 2000 / d) (P.center (D.tor t))
  formal : d = u.D → ∀ e (k : ℕ), (k : ℝ) ≤ formalTauV u j →
    Localized A j (fun x : Spur u d s.I k => x.2.val) (fun x => x.1.1) 0
      (factor / u.P ^ (160 * Param.A)) (formalTauV u j * u.L ^ 5)
      (1 / u.P ^ (2000 * Param.A)) (P.forward A.zero.zero (D.axis e) k)

/-- A surrounding matrix. Preserves site label; upper triangular on probe. -/
structure Margin (K : Amb) {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    (M : Matrix (Spur u d I k) (Spur u d I k) ℂ) (b : ℝ) : Prop where
  based : Based K M
  cost : Cost M b
  unit : IsUnit M
  edge : ∀ x y, M x y ≠ 0 → x.1.1 = y.1.1 ∧ x.2 ≤ y.2

/-- Ordinary probe step (`a → b`). -/
def Step (P : Pack D s) (z : A.Zone) (a b : D.Path) (e : Fin u.dim) (j : ℕ) (c : ℝ) : Prop :=
  ∀ k : ℕ, ∃ L R : Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ,
    Margin K L (((j : ℝ) + k) * c) ∧ Margin K R (((j : ℝ) + k) * c) ∧
    ((P.forward z b k - L * P.forward A.zero.zero (D.axis e) k * R * P.forward z a k).rank : ℝ)
      ≤ (1 / u.P ^ (20 * Param.A)) * Fintype.card (Spur u d s.I k)

/-- Exact Fekete probe comparison modulo filtered overflow. -/
def Overlap (P : Pack D s) (z : A.Zone) (a : D.Path) (j : ℕ) (c : ℝ) : Prop :=
  let wt := s.wt
  ∀ k, ∃ M : Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ,
    Based K M ∧ Cost M (((j : ℝ) + k) * c) ∧
    (∀ x y, M x y ≠ 0 → x = y ∨
      (x.1.1 = y.1.1 ∧ x.2 < y.2 ∧ wt y.1.2 + x.2.val ≤ wt x.1.2 + y.2.val)) ∧
    ∀ x y, (P.forward z a k - M * P.forward z D.still k) x y ≠ 0 →
      x.2 ≤ y.2 ∧ s.edge + x.2.val ≤ wt x.1.2 + y.2.val

/-- Static and growth conditions. -/
structure SolCost {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  static : ∀ᶠ j in atTop, Static j (P j)
  tor : d < u.D → ∀ᶠ (j : ℕ) in atTop, ∀ v, Cost ((P j).center (D.tor v)) (j * u.L ^ 900)
  formal : d = u.D → ∃ slope : World → ℝ, ∀ᶠ j in atTop,
    ∀ e, SlopedCost j slope ((P j).eval A.zero.zero (D.axis e)) (u.L ^ 2 / 4)
  growth : ∀ z, D.Site z → ∀ a, ∃ c : ℝ, ∀ᶠ j in atTop, SeriesCost j ((P j).eval z a) c

/-- Comparison chains fixed independently of scale. -/
structure SolPath {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  walk : d = u.D → ∀ z, D.Site z → ∀ a, ∃ b : ℕ → D.Path, b 0 = D.still ∧
    b (2 * u.dim) = a ∧ ∀ i < 2 * u.dim, b i = b (i + 1) ∨ ∃ e c,
      ∀ᶠ j in atTop, Step (P j) z (b i) (b (i + 1)) e j c
  overlap : d = pdF u → ∀ z, D.Site z → ∀ a, ∃ c,
    ∀ᶠ j in atTop, Overlap (P j) z a j c

/-- Local bridge paths fixed independently of scale. -/
structure SolBridge {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop where
  ram : ∀ {M : Type} (S : SwitchV A M) i, pLvl u i = d → ∀ q, A.Hot q →
    ∀ (w : FinEmb K q) (τ : Gal(K/ℚ)),
    ∃ e : ℂ ≃+* Cp q, (∀ x : K, e x = w (τ x)) ∧
      ∃ a : Circle w τ → D.Path,
        ((∀ σ : Circle w τ, S.z i σ.val = S.z i τ) → ∀ σ, a σ = D.still) ∧
        ∀ᶠ j in atTop, Records K e (fun σ : Circle w τ => rowVar (A.h σ.val))
          (fun σ => (P j).eval (S.z i σ.val) (a σ))
  meet : ∀ {M : Type} (S : SwitchV A M) i, pLvl u i = d →
    ∀ w σ t, S.Hit w σ t →
    ∃ e : ℂ ≃+* Cp A.p, (∀ x : K, e x = w (σ x)) ∧
      ∃ a b : D.Path, ∀ᶠ j in atTop,
        Records K e (pairNode A.p)
          (pair ((P j).eval (S.z i σ) a) ((P j).eval (D.tor (t i)) b))

/-- A scale-indexed family meeting the structural conditions. -/
structure Solid {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop
    extends SolCost P, SolPath P, SolBridge P

/-- The hypotheses for one grid level. -/
structure Correct {t : ℕ → Shape} (P : ∀ j, Pack D (t j)) : Prop extends Solid P where
  fit : ∀ ε, 0 < ε → ∀ᶠ j in atTop,
    FitsPad u.dim j (t j).wt (t j).edge (d = pdF u) ε
  perm : d = u.D → ∀ᶠ j in atTop, ∀ v x y, (P j).center (D.tor v) x y ≠ 0 →
    y.1.val = x.1.val + (A.iso v).val
  loc : ∀ᶠ j in atTop, TestLoc j (P j) (1 / 2)

/-- Finite-stage input for all levels. -/
def Theory (A : ArenaV u K) : Prop :=
  ∀ d [NeZero d], d ∣ u.D →
    ∃ (D : Domain A d) (t : ℕ → Shape) (P : ∀ j, Pack D (t j)), Correct P

/-! ## Padded tables and calibration interfaces (SF.Jets.Table) -/

/-- Standard pad shape. -/
abbrev board (u : ParamV) (j : ℕ) : Shape where
  I := PadV u.dim j
  wt i := i.2.val
  edge := j

/-- A padded family. -/
structure Table (A : ArenaV u K) (d : ℕ) [NeZero d] extends Domain A d where
  packet (j : ℕ) : Pack toDomain (board u j)
  solid : Solid packet
  loc : ∀ᶠ (j : ℕ) in atTop, TestLoc j (packet j) 1
  perm : d = u.D → ∀ ε, 0 < ε → ∀ᶠ (j : ℕ) in atTop,
    ∃ bad : Finset (CoordV u d j),
      (bad.card : ℝ) ≤ ε * Fintype.card (CoordV u d j) ∧
      ∀ t x y, y ∉ bad → (packet j).center (tor t) x y ≠ 0 →
        y.1.val = x.1.val + (A.iso t).val

abbrev LeafV (u : ParamV) (d j k : ℕ) := CoordV u d j × Fin k

def Table.stem (T : Table A d) (z : A.Zone) (j : ℕ) :
    Matrix (CoordV u d j) (CoordV u d j) K :=
  copy K ((T.packet j).center z)

def Table.forward (T : Table A d) (z : A.Zone) (a : T.Path) (j k : ℕ) :
    Matrix (LeafV u d j k) (LeafV u d j k) K :=
  copy K ((T.packet j).forward z a k)

structure Scaling {ι : Type} [Fintype ι] [DecidableEq ι] (b : ℝ) (M : Matrix ι ι K) : Prop where
  unit : IsUnit M
  tag : Tag M b
  diag : M.IsDiag

structure Calibrated (T : Table A d) (J : ArchKitV A) : Prop where
  tor : d < u.D → ∃ c : ℝ, ∀ᶠ (j : ℕ) in atTop, ∀ t,
    ∃ L R, Scaling (j * c) L ∧ Scaling (j * c) R ∧
      T.stem (T.tor t) j = L * J.tor d j t * R
  formal : d = u.D → ∃ c : ℝ, ∀ᶠ (j : ℕ) in atTop, ∀ (k : ℕ) e,
    ∃ L R, Scaling (((j : ℝ) + k) * c) L ∧ Scaling (((j : ℝ) + k) * c) R ∧
      T.forward A.zero.zero (T.axis e) j k = L * J.formal d j k e * R

/-- One table per grid level. -/
abbrev Directory (A : ArenaV u K) := ∀ d [NeZero d], d ∣ u.D → Table A d

def Directory.Matches (B : Directory A) (J : ArchKitV A) : Prop :=
  ∀ (d : ℕ) [NeZero d] (hd : d ∣ u.D), Calibrated (B d hd) J

/-- The finite families required for the transfer construction. -/
structure Factory (A : ArenaV u K) where
  table (i : pIndex u) : Table A (pLvl u i)
  arch : ArchKitV A
  calibrated : ∀ i, Calibrated (table i) arch

def Directory.factory (B : Directory A) (J : ArchKitV A) (h : B.Matches J) : Factory A where
  table i := B _ (pLvl_dvd u i)
  arch := J
  calibrated i := h _ (pLvl_dvd u i)

/-! ## Forward matrices over the coefficient field (SF.Jets.Transmit) -/

theorem Cost.tag {ι : Type} {M : Matrix ι ι K} {N : Matrix ι ι ℂ} {c : ℝ}
    (h : Cost N c) (hc : Copy M N) : Tag M c := by
  rw [← hc.map_eq] at h; exact h

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}
    {M : Matrix ι ι (PowerSeries ℂ)} {c : ℝ}

/-- Graded bound on a finite probe. -/
lemma SeriesCost.probe (h : SeriesCost j M c) (k : ℕ) :
    ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ c ∧
      ∀ w x y, w.v (Jet.press k M x y) ≤
        Real.exp (((j : ℝ) + y.2.val - x.2.val) * f w) := by
  obtain ⟨f, hf, h0, hc, h⟩ := h
  refine ⟨f, hf, h0, hc, fun w x y => ?_⟩
  rw [Jet.press_coeff]
  split
  · simpa [Nat.cast_sub ‹x.2 ≤ y.2›, ← add_sub_assoc] using
      h w x.1 y.1 (y.2.val - x.2.val)
  · simp [Real.exp_nonneg]

lemma SeriesCost.probe_cost (h : SeriesCost j M c) (k : ℕ) :
    Cost (Jet.press k M) (((j : ℝ) + k) * c) := by
  have hjk : 0 ≤ (j : ℝ) + k := by positivity
  obtain ⟨f, hf, h0, hc, h⟩ := h.probe k
  refine ⟨_, Gr.wf_const_mul hf _, fun w => mul_nonneg hjk (h0 w), ?_, fun w x y => ?_⟩
  · rw [Gr.asum_const_mul]
    gcongr
  · apply (h w x y).trans
    have hy : (y.2.val : ℝ) ≤ k := by exact_mod_cast y.2.isLt.le
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) (h0 w)

end

namespace Table

variable (T : Table A d) {z : A.Zone} {j : ℕ}

lemma zero : T.Site A.zero.zero := T.tor_zero ▸ T.site_tor 0

abbrev Running (j : ℕ) := Static j (T.packet j)

lemma runs : ∀ᶠ j in atTop, T.Running j := T.solid.static

namespace Running
variable {T} (h : T.Running j) (hz : T.Site z)
include h hz

lemma stem_copy : Copy (T.stem z j) ((T.packet j).center z) :=
  copy_of_mem fun x y => by
    rw [← h.center _ hz T.still, ← PowerSeries.coeff_zero_eq_constantCoeff]
    exact h.based _ hz ..

lemma center_unit : IsUnit ((T.packet j).center z) := by
  letI : Fact A.p.val.Prime := ⟨A.p.property⟩
  obtain ⟨v⟩ : Nonempty (FinEmb K A.p) := inferInstance
  obtain ⟨e, -⟩ := Gr.extendFinite v
  have hd := (h.gl _ hz A.p (.inl rfl) e).det
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro he
  simp [he] at hd

lemma stem_unit : IsUnit (T.stem z j) := (h.stem_copy hz).unit (h.center_unit hz)

omit hz in
lemma stem_zero : T.stem A.zero.zero j = 1 := by
  have hc := h.stem_copy T.zero
  rw [h.identity] at hc
  exact hc.unique Copy.one

variable (a : T.Path) (k : ℕ)

lemma forward_copy : Copy (T.forward z a j k) ((T.packet j).forward z a k) :=
  copy_of_mem fun x y => by
    rw [Pack.forward, Jet.press_coeff]
    split
    · exact h.based _ hz ..
    · exact zero_mem _

lemma eval_unit : IsUnit ((T.packet j).eval z a) := by
  rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff,
    RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det]
  rw [show PowerSeries.constantCoeff.mapMatrix _ = _ from Matrix.ext (h.center _ hz a)]
  exact h.center_unit hz

lemma forward_unit : IsUnit (T.forward z a j k) :=
  (h.forward_copy hz a k).unit ((h.eval_unit hz a).map (Jet.press k))

lemma forward_tri (x y) (hne : T.forward z a j k x y ≠ 0) : x.2 ≤ y.2 := by
  by_contra hx
  apply hne
  apply Subtype.ext
  rw [h.forward_copy hz _ _ _ _, Pack.forward, Jet.press_coeff, if_neg hx]
  rfl

lemma forward_still (x y) :
    T.forward z T.still j k x y = if x.2 = y.2 then T.stem z j x.1 y.1 else 0 := by
  apply Subtype.ext
  rw [h.forward_copy hz _ _ _ _, Pack.forward, Jet.press_coeff, h.still _ hz,
    PowerSeries.coeff_C, ← h.stem_copy hz _ _]
  split_ifs <;> first | rfl | omega

omit hz in
lemma stem_tag {M : Type} (S : SwitchV A M) (i : pIndex u) (hi : pLvl u i = d) (σ) :
    Tag (T.stem (S.z i σ) j) (j * charge u i) :=
  (h.price S i hi σ).tag (h.stem_copy (T.site_z S i hi σ))

end Running

lemma forward_tag (hz : T.Site z) (a : T.Path) :
    ∃ c : ℝ, ∀ᶠ j in atTop, ∀ k, Tag (T.forward z a j k) (((j : ℝ) + k) * c) := by
  obtain ⟨c, h⟩ := T.solid.growth z hz a
  use c
  filter_upwards [T.runs, h] with j hj h k
  exact (h.probe_cost k).tag (hj.forward_copy hz a k)

end Table
end Raw

end Conjectures.Bsd.ShaAvJetsComplete
