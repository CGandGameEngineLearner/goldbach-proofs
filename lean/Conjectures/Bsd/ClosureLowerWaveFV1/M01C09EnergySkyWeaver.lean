import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC07C08
import Conjectures.Bsd.ClosureExportRadcomZFacts2

/-!
Wave-F C09 pure signature-only reserve module (carrier 349).
Verbatim interface signatures for `C09/{Energy,Volume,Star,Matrix,Stage}`
directly over canonical merged `SeedC07`, `SeedC08`, `SeedC04`, and `SeedC03` types.
Uses open frequency interval `Set.Ioo w.left w.right` (fixing the closed-interval
`sky_wave_endpoint` defect in `ClosureExportRadcomMegaC09C10`).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Set Topology MeasureTheory
open scoped BigOperators Classical Quaternion RealInnerProductSpace

namespace Conjectures.Bsd.LowerWaveFV1

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (Box)
open Conjectures.Bsd.SeedC07 (QGroup Z kappa logPrime EvalBase Rotation)
open Conjectures.Bsd.SeedC08 (Profile)

/-! ### C09.Energy: open-interval wave and packet signatures (`C09/Energy/{Packet,Wave,Biscale}`) -/

structure Wave where
  q : ℍ
  b : ℝ
  left : ℝ
  right : ℝ
  amp : 8 * ‖q‖ ≤ b
  len : left + 1 < right

namespace Wave

variable {G : QGroup} (w : Wave)

def L : ℝ := w.right - w.left

def δ : ℝ := w.b / Real.sqrt w.L

def I : Set ℝ := Set.Ioo w.left w.right

def harmonic (x : G) : ℝ := w.b + 4 * ⟪(x : ℍ), w.q⟫

def density (z : Z G) : ℝ := Real.exp (-z.t / 2) * w.harmonic z.g / w.L

def mass : ℝ := 2 * (Real.exp (-w.left / 2) - Real.exp (-w.right / 2)) * w.b / w.L

instance : Star Wave where
  star a := ⟨star a.q, a.b, -a.right, -a.left,
    by simpa using a.amp, by linarith [a.len]⟩

def comass : ℝ := (star w).mass

def oppo : Wave :=
  { w with q := -w.q, amp := by simpa only [norm_neg] using w.amp }

def scale (c : ℝ) (u : Wave) : Wave :=
  { u with q := (max 0 c) • u.q
           b := (max 0 c) * u.b
           amp := by
             rw [norm_smul, Real.norm_of_nonneg (le_max_left ..), mul_left_comm]
             exact mul_le_mul_of_nonneg_left u.amp (le_max_left ..) }

def rt (y : Z G) (u : Wave) : Wave where
  q := u.q * (Real.exp (y.t / 2) • (y.g : ℍ))
  b := Real.exp (y.t / 2) * u.b
  left := u.left + y.t
  right := u.right + y.t
  amp := by
    rw [norm_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, QGroup.norm_coe,
      mul_one, ← mul_assoc, mul_comm _ (Real.exp _)]
    exact mul_le_mul_of_nonneg_left u.amp (Real.exp_pos _).le
  len := by linarith [u.len]

def biscale (x y : ℝ) (u : Wave) : Wave where
  q := Real.exp ((x + y) / 2) • u.q
  b := Real.exp ((x + y) / 2) * u.b
  left := u.left + (x - y)
  right := u.right + (x - y)
  amp := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
    exact mul_le_mul_of_nonneg_left u.amp (Real.exp_pos _).le
  len := by linarith [u.len]

/-- Open-interval wave profile over canonical `SeedC08.Profile`. -/
def profile (H : QGroup) (u : Wave) : Profile H where
  toFun := (Z.t ⁻¹' u.I).indicator u.density
  nonneg z := by
    apply indicator_nonneg
    intro z _
    have hb : 0 ≤ u.b := (by positivity : 0 ≤ 8 * ‖u.q‖).trans u.amp
    have hL : 0 < u.L := by unfold L; linarith [u.len]
    have hh : 0 ≤ u.harmonic z.g := by
      have h := abs_le.mp (abs_real_inner_le_norm (z.g : ℍ) u.q)
      rw [QGroup.norm_coe, one_mul] at h
      unfold harmonic
      linarith [u.amp, hb]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le hh) hL.le
  measurable := by
    have hcont : Continuous (u.density (G := H)) := by
      unfold density harmonic
      exact ((Real.continuous_exp.comp (SeedC07.Z.continuous_t.neg.div_const 2)).mul
        (continuous_const.add (continuous_const.mul
          (continuous_inner.comp ((continuous_subtype_val.comp SeedC07.Z.continuous_g).prodMk continuous_const))))).div_const _
    exact hcont.measurable.indicator (SeedC07.Z.measurable_t isOpen_Ioo.measurableSet)
  bddAbove := by
    have hcont : Continuous (u.density (G := H)) := by
      unfold density harmonic
      exact ((Real.continuous_exp.comp (SeedC07.Z.continuous_t.neg.div_const 2)).mul
        (continuous_const.add (continuous_const.mul
          (continuous_inner.comp ((continuous_subtype_val.comp SeedC07.Z.continuous_g).prodMk continuous_const))))).div_const _
    have hcmp : IsCompact (Z.t (G := H) ⁻¹' Set.Icc u.left u.right) := by
      have he : Z.t (G := H) ⁻¹' Set.Icc u.left u.right =
          (SeedC07.Z.equivProd (G := H)).symm '' (Set.Icc u.left u.right ×ˢ (Set.univ : Set H)) := by
        ext z
        constructor
        · intro hz; exact ⟨(z.t, z.g), ⟨hz, Set.mem_univ _⟩, rfl⟩
        · rintro ⟨⟨t, g⟩, ⟨ht, _⟩, rfl⟩; exact ht
      rw [he]
      exact (isCompact_Icc.prod isCompact_univ).image (SeedC07.Z.equivProd (G := H)).symm.continuous
    obtain ⟨M, hM⟩ := hcmp.bddAbove_image hcont.continuousOn
    refine SeedC08.Profile.bddAbove_of_le (max 0 M) fun z => ?_
    by_cases hz : z ∈ Z.t ⁻¹' u.I
    · rw [indicator_of_mem hz]
      exact le_sup_of_le_right (hM ⟨z, Ioo_subset_Icc_self hz, rfl⟩)
    · rw [indicator_of_notMem hz]; exact le_max_left ..
  hasCompactSupport := by
    have hcmp : IsCompact (Z.t (G := H) ⁻¹' Set.Icc u.left u.right) := by
      have he : Z.t (G := H) ⁻¹' Set.Icc u.left u.right =
          (SeedC07.Z.equivProd (G := H)).symm '' (Set.Icc u.left u.right ×ˢ (Set.univ : Set H)) := by
        ext z
        constructor
        · intro hz; exact ⟨(z.t, z.g), ⟨hz, Set.mem_univ _⟩, rfl⟩
        · rintro ⟨⟨t, g⟩, ⟨ht, _⟩, rfl⟩; exact ht
      rw [he]
      exact (isCompact_Icc.prod isCompact_univ).image (SeedC07.Z.equivProd (G := H)).symm.continuous
    exact .of_support_subset_isCompact hcmp
      (support_indicator_subset.trans (preimage_mono Ioo_subset_Icc_self))

end Wave

/-- Formal finite sum of waves (`C09/Energy/Packet`). -/
abbrev Packet := Multiset Wave

namespace Packet

def fold {M : Type*} [AddCommMonoid M] (f : Wave → M) (p : Packet) : M :=
  (Multiset.map f p).sum

instance : Star Packet where
  star := fold fun w => ({star w} : Packet)

instance : InvolutiveStar Wave where
  star_involutive a := by
    cases a with
    | mk q b l r amp len =>
      change (⟨star (star q), b, -(-l), -(-r), _, _⟩ : Wave) = ⟨q, b, l, r, amp, len⟩
      simp

instance : StarAddMonoid Packet where
  star_add p t := by
    change (Multiset.map (fun w => ({star w} : Packet)) (p + t)).sum =
      (Multiset.map (fun w => ({star w} : Packet)) p).sum +
      (Multiset.map (fun w => ({star w} : Packet)) t).sum
    rw [Multiset.map_add, Multiset.sum_add]
  star_involutive p := by
    refine Multiset.induction_on p rfl ?_
    intro w s ih
    have hstep : ∀ x : Wave, star ({x} : Packet) = ({star x} : Packet) := by
      intro x; change (Multiset.map (fun w => ({star w} : Packet)) {x}).sum = _; simp
    have hadd : ∀ a b : Packet, star (a + b) = star a + star b := by
      intro a b
      change (Multiset.map (fun w => ({star w} : Packet)) (a + b)).sum =
        (Multiset.map (fun w => ({star w} : Packet)) a).sum +
        (Multiset.map (fun w => ({star w} : Packet)) b).sum
      rw [Multiset.map_add, Multiset.sum_add]
    rw [← Multiset.singleton_add w s, hadd, hstep, hadd, hstep, star_star, ih]

def q : Packet → ℍ := fold Wave.q
def b : Packet → ℝ := fold Wave.b
def δ : Packet → ℝ := fold Wave.δ
def mass : Packet → ℝ := fold Wave.mass
def comass : Packet → ℝ := fold Wave.comass

def profile (G : QGroup) : Packet → Profile G := fold (Wave.profile G)

def biscale (x y : ℝ) : Packet → Packet :=
  fold fun w => ({w.biscale x y} : Multiset Wave)

end Packet

/-! ### C09.Volume: index helpers and directed edges (`C09/Volume/Edges`) -/

section Edges

variable {ι κ M N α : Type}

def atOne [Zero α] (i : ι) (x : α) : ι → α := fun j => if j = i then x else 0

def vaug (k : ι → α) (x : α) : ι ⊕ Unit → α := Sum.elim k (fun _ => x)

def verase (k : ι → α) (i : ι) : {j // j ≠ i} → α := k ∘ Subtype.val

/-- Directed edge data with involution reversal (`C09/Volume/Edges`). -/
structure Edges (ι M : Type) [AddCommMonoid M] [StarAddMonoid M] where
  toFun : ι → ι → M
  diag : ∀ i, toFun i i = 0
  flip : ∀ i j, star (toFun i j) = toFun j i

namespace Edges

variable [AddCommMonoid M] [StarAddMonoid M]

instance : CoeFun (Edges ι M) (fun _ => ι → ι → M) := ⟨toFun⟩

def zeroEdge : Edges ι M := ⟨fun _ _ => 0, fun _ => rfl, fun _ _ => star_zero M⟩

def addEdge (E F : Edges ι M) : Edges ι M :=
  ⟨fun i j => E i j + F i j,
   fun i => by rw [E.diag, F.diag, add_zero],
   fun i j => by rw [star_add, E.flip, F.flip]⟩

def erase (E : Edges ι M) (i : ι) : Edges {j // j ≠ i} M :=
  ⟨fun j k => E j.1 k.1, fun j => E.diag j.1, fun j k => E.flip j.1 k.1⟩

def submatrix (E : Edges ι M) (f : κ → ι) : Edges κ M :=
  ⟨fun i j => E (f i) (f j), fun i => E.diag (f i), fun i j => E.flip (f i) (f j)⟩

def block (E : Edges ι M) (F : Edges κ M) : Edges (ι ⊕ κ) M where
  toFun
    | .inl i, .inl j => E i j
    | .inr i, .inr j => F i j
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
  diag
    | .inl i => E.diag i
    | .inr j => F.diag j
  flip
    | .inl i, .inl j => E.flip i j
    | .inr i, .inr j => F.flip i j
    | .inl _, .inr _ => star_zero M
    | .inr _, .inl _ => star_zero M

def single (x y : ι) (m : M) : Edges ι M where
  toFun i j :=
    if i = x ∧ j = y ∧ x ≠ y then m
    else if i = y ∧ j = x ∧ x ≠ y then star m
    else 0
  diag i := by
    by_cases h : i = x ∧ i = y ∧ x ≠ y
    · exact (h.2.2 (h.1.symm.trans h.2.1)).elim
    · rw [ite_eq_right h]
      by_cases h2 : i = y ∧ i = x ∧ x ≠ y
      · exact (h2.2.2 (h2.2.1.symm.trans h2.1)).elim
      · exact ite_eq_right h2
  flip i j := by
    by_cases h1 : i = x ∧ j = y ∧ x ≠ y
    · rw [ite_eq_left h1, ite_eq_right (fun h : j = x ∧ i = y ∧ x ≠ y => h1.2.2 (h1.1.symm.trans h.2.1)),
        ite_eq_left ⟨h1.2.1, h1.1, h1.2.2⟩]
    · rw [ite_eq_right h1]
      by_cases h2 : i = y ∧ j = x ∧ x ≠ y
      · rw [ite_eq_left h2, ite_eq_left ⟨h2.2.1, h2.1, h2.2.2⟩, star_star]
      · rw [ite_eq_right h2, ite_eq_right (fun h : j = x ∧ i = y ∧ x ≠ y => h2 ⟨h.2.1, h.1, h.2.2⟩),
          ite_eq_right (fun h : j = y ∧ i = x ∧ x ≠ y => h1 ⟨h.2.1, h.1, h.2.2⟩), star_zero]

def aug (E : Edges ι M) (p : ι → M) : Edges (ι ⊕ Unit) M where
  toFun
    | .inl i, .inl j => E i j
    | .inl i, .inr () => p i
    | .inr (), .inl j => star (p j)
    | .inr (), .inr () => 0
  diag
    | .inl i => E.diag i
    | .inr () => rfl
  flip
    | .inl i, .inl j => E.flip i j
    | .inl _, .inr () => rfl
    | .inr (), .inl j => star_star (p j)
    | .inr (), .inr () => star_zero M

def All (P : M → Prop) (E : Edges ι M) : Prop := ∀ i j, P (E i j)

def fee (B : Edges ι Packet) (i : ι) : ℝ := ∑ᶠ j, (B j i).mass

def rescale (B : Edges ι Packet) (r : ι → ℝ) : Edges ι Packet where
  toFun i j := (B i j).biscale (r i) (r j)
  diag i := by
    change Packet.biscale (r i) (r i) (B i i) = 0
    rw [B.diag i]; rfl
  flip i j := by
    change star (Packet.biscale (r i) (r j) (B i j)) = Packet.biscale (r j) (r i) (B j i)
    rw [← B.flip i j]
    have hbis : ∀ (x y : ℝ) (u : Wave),
        star (u.biscale x y) = (star u).biscale y x := by
      intro x y u
      cases u with
      | mk q b l r amp len =>
        change (⟨star (Real.exp ((x + y) / 2) • q), Real.exp ((x + y) / 2) * b,
          -(r + (x - y)), -(l + (x - y)), _, _⟩ : Wave) =
          ⟨Real.exp ((y + x) / 2) • star q, Real.exp ((y + x) / 2) * b,
            -r + (y - x), -l + (y - x), _, _⟩
        have he : (x + y) / 2 = (y + x) / 2 := by ring
        have h1 : -(r + (x - y)) = -r + (y - x) := by ring
        have h2 : -(l + (x - y)) = -l + (y - x) := by ring
        simp only [he, h1, h2, star_smul, star_trivial]
    refine Multiset.induction_on (B i j) rfl ?_
    intro w s ih
    rw [← Multiset.singleton_add w s]
    have hst : ∀ a b : Packet, star (a + b) = star a + star b := star_add
    have hbp : ∀ (x y : ℝ) (a b : Packet),
        Packet.biscale x y (a + b) = Packet.biscale x y a + Packet.biscale x y b := by
      intro x y a b
      unfold Packet.biscale Packet.fold
      rw [Multiset.map_add, Multiset.sum_add]
    have hsw : ∀ x : Wave, star ({x} : Packet) = ({star x} : Packet) := by
      intro x; change (Multiset.map (fun u => ({star u} : Packet)) {x}).sum = _; simp
    have hbs : ∀ (x y : ℝ) (u : Wave),
        Packet.biscale x y ({u} : Packet) = ({u.biscale x y} : Packet) := by
      intro x y u; unfold Packet.biscale Packet.fold; simp
    rw [hbp, hst, hbs, hsw, hbis, hst, hsw, hbp, hbs, ih]

end Edges

end Edges

/-- Profile carrier with involution metadata (signature-only over `SeedC08.Profile`). -/
structure ProfileEdges (ι : Type) (G : QGroup) where
  toFun : ι → ι → Profile G
  diag : ∀ i, toFun i i = 0

namespace ProfileEdges

variable {ι κ : Type} {G : QGroup}

instance : CoeFun (ProfileEdges ι G) (fun _ => ι → ι → Profile G) := ⟨toFun⟩

def zeroEdge : ProfileEdges ι G := ⟨fun _ _ => 0, fun _ => rfl⟩

def addEdge (E F : ProfileEdges ι G) : ProfileEdges ι G :=
  ⟨fun i j => E i j + F i j, fun i => by rw [E.diag, F.diag, add_zero]⟩

def erase (E : ProfileEdges ι G) (i : ι) : ProfileEdges {j // j ≠ i} G :=
  ⟨fun j k => E j.1 k.1, fun j => E.diag j.1⟩

def submatrix (E : ProfileEdges ι G) (f : κ → ι) : ProfileEdges κ G :=
  ⟨fun i j => E (f i) (f j), fun i => E.diag (f i)⟩

def block (E : ProfileEdges ι G) (F : ProfileEdges κ G) : ProfileEdges (ι ⊕ κ) G where
  toFun
    | .inl i, .inl j => E i j
    | .inr i, .inr j => F i j
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
  diag
    | .inl i => E.diag i
    | .inr j => F.diag j

def aug (E : ProfileEdges ι G) (p : ι → Profile G) : ProfileEdges (ι ⊕ Unit) G where
  toFun
    | .inl i, .inl j => E i j
    | .inl i, .inr () => p i
    | .inr (), .inl j => p j
    | .inr (), .inr () => 0
  diag
    | .inl i => E.diag i
    | .inr () => rfl

def cost (E : ProfileEdges ι G) (i : ι) : ℝ := ∑ᶠ j, (E j i).mass

def All (P : Profile G → Prop) (E : ProfileEdges ι G) : Prop := ∀ i j, P (E i j)

def Lsc (E : ProfileEdges ι G) : Prop := E.All Profile.Lsc

def ofPackets (B : Edges ι Packet) (G : QGroup) : ProfileEdges ι G where
  toFun i j := (B i j).profile G
  diag i := by rw [B.diag i]; rfl

end ProfileEdges

/-! ### C09.Energy: price, charge, collision, scaling, and packet bounds (`C09/Energy/{Input,Statement,Tasks}`) -/

abbrev Price (G : QGroup) := ℝ → Profile G → EReal

abbrev Charge (G : QGroup) := Box → Profile G → EReal

def overlap {G : QGroup} (P Q : Profile G) (x : Z G) : ℝ :=
  ∫ z, z.R * P z * Q (z * x) ∂kappa G

def savings {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (P Q : Profile G) (p : B.good) : ℝ :=
  logPrime p * ∑ j ∈ Finset.Icc 1 2,
    ∫ ω, overlap P Q ((R.α ⟨p, ω⟩) ^ (j : ℕ)) ∂(B.μ p)

structure CollisionLaw {B : EvalBase} {G : QGroup}
    (R : Rotation B G) (h : Price G) (c : Charge G) : Prop where
  ae {P Q : Profile G} (heq : P =ᵐ[kappa G] Q) {w : ℝ} (hw : 0 < w) :
    h w P = h w Q
  zero {w : ℝ} (hw : 0 < w) : h w 0 = 0
  limit {P : Profile G} (hP : P.Lsc) {A : Box} (hA : P ≤ A.profile) :
    Tendsto (fun w => h w P - ↑(w * P.comass : ℝ)) atTop (𝓝 (c A P))
  lsc (A : Box) : LowerSemicontinuous (c A)
  lattice (A : Box) (P Q : Profile G) :
    c A (P ⊔ Q) + c A (P ⊓ Q) ≤ c A P + c A Q
  box (A : Box) : c A A.profile ≠ ⊤
  bump {U : Set (Z G)} (hU : U ∈ 𝓝 (1 : Z G)) :
    ∃ P : Profile G, P.Lsc ∧ P.support ⊆ U ∧ 0 < P 1 ∧
      ∃ A : Box, P ≤ A.profile ∧ c A P ≠ ⊤
  collision {P Q : Profile G} (hP : P.Lsc) (hQ : Q.Lsc) (hd : P ⊓ Q = 0)
      {A : Box} (ha : Q ≤ A.profile) (hq : c A Q ≠ ⊤)
      {w : ℝ} (hw : (P + Q).mass < w) (hfin : h w P ≠ ⊤)
      (T : Finset B.good) :
    h w (P + Q) ≤
      h w P + ↑(w * Q.comass : ℝ) + c A Q - ↑(∑ p ∈ T, savings R P Q p)

structure ScalingLaw {G : QGroup} (h : Price G) : Prop where
  lower {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) :
    ↑((w - P.mass) * P.comass : ℝ) ≤ h w P
  rt {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) (y : Z G) :
    h w (P.weight (fun _ => Real.exp (-y.t / 2)) continuous_const (fun _ => (Real.exp_pos _).le)) =
      ↑y.R * h w P
  scale {P : Profile G} (hP : P.Lsc) {w : ℝ} (hw : P.mass < w) {r : ℝ} (hr : 0 < r) :
    h (r * w) (P.scale r) = ↑(r ^ 2 : ℝ) * h w P

def PacketBound {G : QGroup} (a : ℕ) (h : Price G) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Packet) ⦃t : ℝ⦄, 0 < t →
    let d := h (t + p.mass) (p.profile G)
    d ≠ ⊥ ∧ d ≠ ⊤ ∧
      d.toReal - t * p.comass - a * ‖p.q‖ ^ 2 ∈ Set.Icc 0 (C * p.δ ^ 2)

/-- Analytic ramp law placeholder parametrized over trace and order (`C09/Energy/Ramps`). -/
structure RampLaw (tr : Nat.Primes → ℤ) (a : ℕ) : Prop where
  order_pos : 0 < a
  hasse (p : Nat.Primes) : |(tr p : ℝ)| ≤ 2 * Real.sqrt p.val

def EnergyStatement : Prop :=
  ∀ ⦃tr : Nat.Primes → ℤ⦄ ⦃a : ℕ⦄ ⦃G : QGroup⦄ ⦃B : EvalBase.{0}⦄
    ⦃R : Rotation B G⦄ ⦃h : Price G⦄ ⦃c : Charge G⦄,
    RampLaw tr a → G.Full → R.Trace tr →
    CollisionLaw R h c → ScalingLaw h → PacketBound a h

/-- Public Task 1 target: C09 energy analytic input and Lsc-profile transfer. -/
def C09EnergyTransferTheory : Prop :=
  (∀ {G : QGroup} {h : Price G} {k : Price G} {a : ℕ},
    (∀ w, ∀ {P : Profile G}, P.Lsc → h w P = k w P) →
    (ScalingLaw h → PacketBound a h) →
    ScalingLaw k → PacketBound a k) ∧
  EnergyStatement

/-! ### C09.Volume / C09.Matrix: Sky, Basic, Layered, Laws, MatrixLaw (`C09/Volume/Sky`, `C09/Matrix/MatrixLaw`) -/

structure Sky (G : QGroup) (a : ℕ) where
  vol {ι : Type} [Finite ι] : ProfileEdges ι G → (ι → ℝ) → ℝ
  regular : Profile G → Prop
  price : ℝ → Profile G → ℝ
  layer : ℝ → Profile G → Profile G → Measure ℝ
  C : ℝ

namespace Sky

variable {G : QGroup} {a : ℕ} (S : Sky G a)

def energy (p : Packet) (t : ℝ) : ℝ :=
  S.price (t + p.mass) (p.profile G) - t * p.comass

def raw {ι : Type} [Finite ι] (E : ProfileEdges ι G) (w : ι → ℝ) : ℝ :=
  S.vol E (w - E.cost)

def v {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) : ℝ :=
  S.vol (ProfileEdges.ofPackets B G) k

def probeLoss {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
    (p : ι → Packet) (t : ℝ) : ℝ :=
  t * S.v B k - S.v (B.aug p) (vaug k t)

/-- Faithful Sky.Basic using open-interval `Wave.profile` (non-vacuous!). -/
class Basic : Prop where
  full' : G.Full
  pos' : 0 < a
  C_nonneg' : 0 ≤ S.C
  nonneg {ι : Type} [Finite ι] (E : ProfileEdges ι G) (k : ι → ℝ) :
    0 ≤ S.vol E k
  bound {ι : Type} [Fintype ι] {E : ProfileEdges ι G} (h : E.Lsc) (k : ι → ℝ) :
    S.vol E k ≤ ∏ i, max (k i) 0
  zero {ι : Type} [Fintype ι] (k : ι → ℝ) :
    S.vol (ProfileEdges.zeroEdge) k = ∏ i, max (k i) 0
  secant {ι : Type} [Finite ι] {E : ProfileEdges ι G} (h : E.Lsc) (k : ι → ℝ) (i : ι)
      {s : ℝ} (hs : 0 ≤ s) :
    S.vol E (k + atOne i s) - S.vol E k ∈
      Set.Icc 0 (s * S.vol (E.erase i) (verase k i))
  convex {ι : Type} [Finite ι] {E : ProfileEdges ι G} (h : E.Lsc) (k : ι → ℝ) (i : ι) :
    ConvexOn ℝ Set.univ (fun s => S.vol E (k + atOne i s))
  reindex {ι κ : Type} [Finite ι] [Finite κ] {E : ProfileEdges ι G} (h : E.Lsc)
      (f : κ ≃ ι) (k : ι → ℝ) :
    S.vol (E.submatrix f) (k ∘ f) = S.vol E k
  block {ι κ : Type} [Finite ι] [Finite κ]
      {E : ProfileEdges ι G} {F : ProfileEdges κ G} (h : E.Lsc) (h' : F.Lsc)
      (k : ι → ℝ) (l : κ → ℝ) :
    S.vol (E.block F) (Sum.elim k l) = S.vol E k * S.vol F l
  raw_le {ι : Type} [Finite ι] {E F : ProfileEdges ι G}
      (h : E.Lsc) (h' : F.Lsc) (hle : ∀ i j, E i j ≤ F i j) (w : ι → ℝ) :
    S.raw F w ≤ S.raw E w
  scale {ι : Type} [Fintype ι] (B : Edges ι Packet) (k r : ι → ℝ) :
    S.v (B.rescale r) (fun i => Real.exp (r i) * k i) =
      Real.exp (∑ i, r i) * S.v B k
  energy_est (p : Packet) {t : ℝ} (ht : 0 < t) :
    S.energy p t - a * ‖p.q‖ ^ 2 ∈ Set.Icc 0 (S.C * p.δ ^ 2)
  regular_lsc {P : Profile G} (h : S.regular P) : P.Lsc
  regular_profile (p : Packet) : S.regular (p.profile G)
  layer_law {P Q : Profile G} (h : S.regular P) (h' : S.regular Q) (hle : P ≤ Q)
      {w : ℝ} (hw : Q.mass < w) :
    IsFiniteMeasure (S.layer w P Q) ∧
    (S.layer w P Q).real Set.univ = Q.mass - P.mass ∧
    Integrable id (S.layer w P Q) ∧
    (∫ x, x ∂S.layer w P Q) = S.price w Q - S.price w P

class Layered : Prop where
  project {ι : Type} [Finite ι] (i : ι)
      (E F : ProfileEdges ι G)
      (hE : E.All S.regular) (hF : F.Lsc) (hEF : (E.addEdge F).All S.regular)
      (hoff : F.erase i = ProfileEdges.zeroEdge)
      (p p' : ι → Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i))
      (hsame : ∀ j, j ≠ i → p' j = p j)
      (hle : p i ≤ p' i)
      (hrect : ∀ j, j ≠ i → (p j).Rect (F i j) (p' i - p i))
      (w : ι → ℝ) {W : ℝ} (hW : (p' i).mass < W) :
    S.raw (E.aug p) (vaug w W) - S.raw (E.aug p') (vaug w W) ≤
      ∫ x, S.raw (E.addEdge F) (w + atOne i x) ∂S.layer W (p i) (p' i)
  width {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ)
      {x y : ι} (hne : x ≠ y) (hy : 0 < k y)
      (p : Packet) {t : ℝ} (ht : 0 < t) :
    S.v B (k - atOne x (S.energy p t / t)) / k y ≤
      S.v (B.addEdge (Edges.single x y p)) (k + atOne y t) / (k y + t)

class Laws : Prop extends Basic S, Layered S where
  probeDouble {ι : Type} [Fintype ι] (B : Edges ι Packet) (k : ι → ℝ)
      (p q : ι → Packet) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let w := s + ∑ i, (p i).mass
    let u := t + ∑ i, (q i).mass
    u * S.v (B.aug p) (vaug k s) + w * S.v (B.aug q) (vaug k t) -
        w * u * S.v B k ≤
      S.v ((B.aug p).aug (vaug q 0)) (vaug (vaug k s) t)
  three {ι : Type} [Finite ι] (B : Edges ι Packet) (k : ι → ℝ) (hk : ∀ i, 0 < k i)
      (x y : ι) (hne : x ≠ y) (hcover : ∀ i, i = x ∨ i = y)
      (p : ι → Packet) {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    let k' := k + fun i => (p i).comass
    let k'' := verase (k + fun i => (B x i).mass) x
    k y * (S.v (B.aug p) (vaug (k + atOne x s) T) - S.v (B.aug p) (vaug k T)) ≤
      (S.v B (k' + atOne x s) - S.v B k') *
        S.v ((B.erase x).aug (verase p x)) (vaug k'' T)

/-- Spread fiber cardinality (`C09/Matrix/Expand`). -/
def fiberSize {L J : Type} (f : L → J) (j : J) : ℕ := Nat.card {l // f l = j}

/-- Matrix volume data attached to a `Sky` (`C09/Matrix/{Expand,SpreadVol,MatrixLaw}`). -/
structure MatrixData (S : Sky G a) where
  center {J : Type} [Finite J] : Edges J Packet → (J → J → ℍ) → ℝ
  spreadVol {J K : Type} [Finite J] [Finite K] : Edges K Packet → (J ⊕ K → J ⊕ K → ℍ) → ℝ
  expandMat {J K L : Type} [Finite J] [Finite K] [Finite L] :
    (L → J) → (J ⊕ K → J ⊕ K → ℍ) → (L ⊕ K → L ⊕ K → ℍ)

class MatrixLaw (S : Sky G a) (M : MatrixData S) : Prop extends Basic S where
  center_nonneg {J : Type} [Finite J] (B : Edges J Packet) (D : J → J → ℍ) :
    0 ≤ M.center B D
  spreadVol_nonneg {J K : Type} [Finite J] [Finite K]
      (B : Edges K Packet) (D : J ⊕ K → J ⊕ K → ℍ) :
    0 ≤ M.spreadVol B D
  center_repeat {J K L : Type} [Finite J] [Finite K] [Finite L]
      (B : Edges K Packet) (D : J ⊕ K → J ⊕ K → ℍ)
      (f : L → J) (hf : ∀ j, fiberSize f j = a) :
    M.center (Edges.block (Edges.zeroEdge) B) (fun i j => D (Sum.map f id i) (Sum.map f id j)) =
      (a.factorial : ℝ) ^ Nat.card J * M.spreadVol B D
  spreadVol_reindex {J K J' K' : Type} [Finite J] [Finite K] [Finite J'] [Finite K']
      (B : Edges K Packet) (D : J ⊕ K → J ⊕ K → ℍ)
      (f : J' ≃ J) (g : K' ≃ K) :
    M.spreadVol (B.submatrix g) (fun i j => D (Sum.map f g i) (Sum.map f g j)) = M.spreadVol B D
  spreadVol_no_spread {J K : Type} [IsEmpty J] [Finite K]
      (B : Edges K Packet) (D : J ⊕ K → J ⊕ K → ℍ) :
    M.spreadVol B D = M.center B (fun i j => D (.inr i) (.inr j))

end Sky

/-! ### C09.Star: Weaver and Link interface (`C09/Star/{Link,Service}`) -/

structure WeaverSpec (W : Coh) (G : QGroup) where
  cloth : Type → Type
  masked : Prop
  ready : Prop
  shaded : Prop
  normal : Prop
  width {ι : Type} [Finite ι] : cloth ι → ι → ℝ
  secLen {ι : Type} [Finite ι] : cloth ι → ProfileEdges ι G → ℝ

structure WeaverLink {W : Coh} {G : QGroup} {a : ℕ}
    (L : WeaverSpec W G) (S : Sky G a) : Prop where
  normal : L.normal
  ready : L.ready
  shaded : L.shaded
  len_sec {ι : Type} [Finite ι] (c : L.cloth ι)
      {E : ProfileEdges ι G} (h : E.Lsc) :
    L.secLen c E = S.raw E (L.width c)

/-- Public Task 2 target: Weaver existence yielding masked Weaver + non-vacuous `Sky.Basic`. -/
class WeaverService : Prop where
  exists_link {W : Coh} [W.Core] {G : QGroup} (hG : G.Full)
      {h : Price G} {a : ℕ} (ha : 0 < a) (hb : PacketBound a h) :
    ∃ (L : WeaverSpec W G) (S : Sky G a), WeaverLink L S ∧ L.masked ∧ S.Basic

/-- Public Task 3 target: C09 Sky raw volume laws from Weaver link. -/
class SkyLawService : Prop where
  proveLaws {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
      {L : WeaverSpec W G} {S : Sky G a} [S.Basic]
      (h : WeaverLink L S) : S.Laws

/-- Public Task 4 target: C09 Sky matrix volume laws from raw volume laws. -/
class SkyMatrixService : Prop where
  proveMatrix {G : QGroup} {a : ℕ} (S : Sky G a) [S.Laws] :
    ∃ M : Sky.MatrixData S, Sky.MatrixLaw S M

/-- C09 Stage reduction spec (`C09/Stage`). -/
def C09StageSpec : Prop :=
  C09EnergyTransferTheory → WeaverService → SkyLawService → SkyMatrixService →
    ∀ {W : Coh} [W.Core] {G : QGroup}, G.Full →
      ∀ {h : Price G} {a : ℕ}, 0 < a → PacketBound a h →
        ∃ (L : WeaverSpec W G) (S : Sky G a) (M : Sky.MatrixData S),
          WeaverLink L S ∧ L.masked ∧ S.Laws ∧ Sky.MatrixLaw S M

end Conjectures.Bsd.LowerWaveFV1
