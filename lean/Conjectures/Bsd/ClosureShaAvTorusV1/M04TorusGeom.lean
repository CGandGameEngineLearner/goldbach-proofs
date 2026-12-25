import Conjectures.Bsd.ClosureShaAvTorusV1.M01TorusCore
import Conjectures.Bsd.ClosureShaAvTorusV1.M02GreenPvAv
import Conjectures.Bsd.ClosureShaAvTorusV1.M03PvProperParams

/-!
Conjugation, archimedean transport, complex topology, and analytic addition
lemmas wired directly onto `Conjectures.Bsd.ClosureShaAvCoarseV1` and
`Conjectures.Bsd.ShaAvCoarseShiftLaw`. Zero shadow definitions of `World`,
`Torus`, `TorusKit`, `ArchTorusKit`, `PV`, or `AV`.

Attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Torus/{Conj,Transport,Euclidean,Add}.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTorusV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw

local instance instCoeAVPV4 : Coe AV PV := ⟨AV.toPV⟩

/-! ### Thin World/chord helpers wired directly to ClosureShaAvCoarseV1 & ShaAvCoarseShiftLaw -/
section
noncomputable section

namespace WorldH

lemma loss_inf (g : ℂ ≃+* ℂ) (r : ℝ) : (World.inf g).loss r = r := rfl

lemma sup_one_eq_norm {ι : Type*} [Fintype ι] (x : ι → ℂ) : (World.inf 1).sup x = ‖x‖ := by
  cases isEmpty_or_nonempty ι
  · simp [W.sup_of_isEmpty, Subsingleton.elim x 0]
  · apply le_antisymm
    · refine W.sup_le_of_nonempty _ fun i => ?_
      change ‖x i‖ ≤ ‖x‖
      exact norm_le_pi_norm x i
    · rw [pi_norm_le_iff_of_nonneg (W.sup_nonneg _ _)]
      intro i
      exact W.le_sup (World.inf 1) x i

lemma wedge_le_sub_inf {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    (World.inf 1).wedge x y ≤ (World.inf 1).loss 2 * (World.inf 1).sup (x - y) * (World.inf 1).sup y := by
  have he : (World.inf 1).wedge x y = (World.inf 1).wedge (x - y) y := by
    apply W.sup_congr
    intro p; simp only [Pi.sub_apply]; congr 1; ring
  rw [he, loss_inf]
  refine W.sup_le _ (by positivity [W.sup_nonneg (World.inf 1) (x - y), W.sup_nonneg (World.inf 1) y]) ?_
  rintro ⟨i, j⟩
  change ‖(x - y) i * y j - (x - y) j * y i‖ ≤ 2 * (World.inf 1).sup (x - y) * (World.inf 1).sup y
  calc ‖(x - y) i * y j - (x - y) j * y i‖
      ≤ ‖(x - y) i * y j‖ + ‖(x - y) j * y i‖ := norm_sub_le _ _
    _ = ‖(x - y) i‖ * ‖y j‖ + ‖(x - y) j‖ * ‖y i‖ := by simp [norm_mul]
    _ ≤ (World.inf 1).sup (x - y) * (World.inf 1).sup y + (World.inf 1).sup (x - y) * (World.inf 1).sup y := by
        apply add_le_add <;> exact mul_le_mul (W.le_sup (World.inf 1) _ _) (W.le_sup (World.inf 1) _ _) (norm_nonneg _) (W.sup_nonneg _ _)
    _ = 2 * (World.inf 1).sup (x - y) * (World.inf 1).sup y := by ring

end WorldH

namespace PV

variable (X : PV)

lemma chord_self (w : World) (x : X) : X.chord w x x = 0 := by
  have hw : w.wedge (X.coord x) (X.coord x) = 0 := by
    apply le_antisymm
    · exact W.sup_le w le_rfl fun p => by simp [mul_comm]
    · exact W.sup_nonneg w _
  rw [SAV.PV.chord, hw, zero_div]

lemma chord_eq_zero (w : World) {x y : X} : X.chord w x y = 0 ↔ x = y := by
  have hd : X.size w x * X.size w y ≠ 0 := (mul_pos (PVX.size_pos X w x) (PVX.size_pos X w y)).ne'
  rw [SAV.PV.chord, div_eq_zero_iff, or_iff_left hd, W.wedge_eq_zero]
  constructor
  · intro h
    have hx : X.coord x (X.lead x) = 1 := (X.normalized x).choose_spec.1
    have hy : X.coord y (X.lead y) = 1 := (X.normalized y).choose_spec.1
    have hx0 : ∀ j, @LT.lt X.ι X.ord.toLT j (X.lead x) → X.coord x j = 0 := (X.normalized x).choose_spec.2
    have hy0 : ∀ j, @LT.lt X.ι X.ord.toLT j (X.lead y) → X.coord y j = 0 := (X.normalized y).choose_spec.2
    have hprop : ∀ i, X.coord x (X.lead y) * X.coord y i = X.coord x i := fun i => by
      have := h i (X.lead y); rw [hy, mul_one] at this; linear_combination -this
    have hpos : X.coord x (X.lead y) ≠ 0 := by
      intro hz
      have := hprop (X.lead x)
      rw [hz, zero_mul] at this
      exact one_ne_zero (hx.symm.trans this.symm)
    letI : LinearOrder X.ι := X.ord
    have hle1 : X.lead x ≤ X.lead y := by
      by_contra hlt; push_neg at hlt; exact hpos (hx0 _ hlt)
    have hle2 : X.lead y ≤ X.lead x := by
      by_contra hlt; push_neg at hlt
      have h0 : X.coord y (X.lead x) = 0 := hy0 _ hlt
      have h1 := h (X.lead x) (X.lead y)
      rw [hx, one_mul, hy, h0, mul_zero] at h1
      exact one_ne_zero h1
    have heq : X.lead x = X.lead y := le_antisymm hle1 hle2
    apply X.coord_injective
    funext i
    have := hprop i
    rw [← heq, hx, one_mul] at this
    exact this.symm
  · rintro rfl i j; ring

lemma chord_pos (w : World) {x y : X} : 0 < X.chord w x y ↔ x ≠ y := by
  constructor
  · intro h he; subst he; simp [chord_self] at h
  · intro h; exact lt_of_le_of_ne (PVX.chord_nonneg X w x y) (fun hz => h ((chord_eq_zero X w).mp hz.symm))

lemma one_le_sup_aff (w : World) {x : X} {i : X.ι} (hx : X.coord x i ≠ 0) :
    1 ≤ w.sup (PVX.aff X x i) := by
  rw [PVX.sup_aff, one_le_div (w.v.pos hx)]
  exact PVX.le_size X w x i

lemma aff_sub_le_of_bounds (w : World) {x y : X} {i : X.ι} {B : ℝ}
    (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0)
    (hxB : w.sup (PVX.aff X x i) ≤ B) (hyB : w.sup (PVX.aff X y i) ≤ B) :
    w.sup (PVX.aff X x i - PVX.aff X y i) ≤ B ^ 2 * X.chord w x y := by
  have h1 := PVX.aff_sub_le X w hx hy
  have hc := PVX.chord_nonneg X w x y
  have hsx := W.sup_nonneg w (PVX.aff X x i)
  have hsy := W.sup_nonneg w (PVX.aff X y i)
  calc w.sup (PVX.aff X x i - PVX.aff X y i)
      ≤ X.chord w x y * w.sup (PVX.aff X x i) * w.sup (PVX.aff X y i) := h1
    _ = X.chord w x y * (w.sup (PVX.aff X x i) * w.sup (PVX.aff X y i)) := by ring
    _ ≤ X.chord w x y * (B * B) := mul_le_mul_of_nonneg_left (mul_le_mul hxB hyB hsy (hsx.trans hxB)) hc
    _ = B ^ 2 * X.chord w x y := by ring

lemma chord_le_aff_ne {x y : X} {i : X.ι} (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0) :
    X.chord (.inf 1) x y ≤ (World.inf 1).loss 2 * (World.inf 1).sup (PVX.aff X x i - PVX.aff X y i) := by
  have hx1 : 1 ≤ (World.inf 1).sup (PVX.aff X x i) := one_le_sup_aff X _ hx
  have hy1 : 1 ≤ (World.inf 1).sup (PVX.aff X y i) := one_le_sup_aff X _ hy
  have hw := WorldH.wedge_le_sub_inf (PVX.aff X x i) (PVX.aff X y i)
  rw [PVX.wedge_aff] at hw
  have h1 : X.chord (.inf 1) x y * (World.inf 1).sup (PVX.aff X x i) ≤
      (World.inf 1).loss 2 * (World.inf 1).sup (PVX.aff X x i - PVX.aff X y i) :=
    le_of_mul_le_mul_right hw (zero_lt_one.trans_le hy1)
  exact (le_mul_of_one_le_right (PVX.chord_nonneg X _ _ _) hx1).trans h1

end PV

namespace AV

theorem torsion_card_of_kit [hT : TorusKit] (X : AV) (n : ℕ) (hn : 0 < n) :
    Nat.card (X.torsion n) = n ^ (2 * X.g) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have e : X.torsion n ≃+ (Fin (2 * X.g) → ZMod n) :=
    Torus.torsionEquiv (TorusKit.torus X).choose n hn
  rw [Nat.card_congr e.toEquiv]
  simp [Nat.card_eq_fintype_card]

end AV

end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Conj -/
/-!
# Coordinate conjugation

Applied to place the archimedean estimates in standard complex absolute value.
The underlying points are unchanged; only the presentation is conjugated.
-/

section
noncomputable section


open Conjectures.Bsd.ShaAvTorusV1.Gal

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

theorem Normalized.map_aut {ι : Type} [LinearOrder ι] {v : ι → ℂ} (h : Normalized v)
    (e : AutC) : Normalized (e ∘ v) := by
  obtain ⟨i,h1,h0⟩ := h
  exact ⟨i, by simp [h1], fun j hj => by simp [h0 j hj]⟩

variable (X Y : PV) (e : AutC)

/-- Change projective coordinates by a field automorphism. -/
abbrev conj : PV where
  pts := X
  ι := X.ι
  fin := X.fin
  ord := X.ord
  coord x := e ∘ X.coord x
  coord_injective := by
    intro x y h
    exact X.coord_injective (funext fun i => e.injective (congr_fun h i))
  normalized x := Normalized.map_aut (X.normalized x) e
  cut {u} hu h := by
    let v := e.symm ∘ u
    have hv : Normalized v := Normalized.map_aut hu e.symm
    have he : e.toRingHom ∘ v = u := funext fun i => e.apply_symm_apply _
    have hvan (d : ℕ) (P : MvPolynomial X.ι ℂ) (hd : P.IsHomogeneous d)
        (hX : ∀ x, P.eval (X.coord x) = 0) : P.eval v = 0 := by
      apply e.toRingHom.injective
      rw [MvPolynomial.map_eval, he, map_zero]
      apply h d _ (hd.map _)
      intro x
      exact (MvPolynomial.map_eval e.toRingHom _ _).symm.trans (by rw [hX, map_zero])
    obtain ⟨x,hx⟩ := X.cut hv hvan
    exact ⟨x, hx.symm ▸ he⟩

theorem conj_form {d : ℕ} {f : X → ℂ} :
    e ∘ f ∈ ((PV.conj X) e).forms d ↔ f ∈ X.forms d := by
  constructor
  · rintro ⟨P,hP,h⟩
    change P.IsHomogeneous d at hP
    refine ⟨_, hP.map e.symm.toRingHom, ?_⟩
    funext x
    have hx := congr_fun h x
    change MvPolynomial.aeval (e ∘ X.coord x) P = e (f x) at hx
    change MvPolynomial.aeval (X.coord x) (MvPolynomial.map e.symm.toRingHom P) = f x
    rw [MvPolynomial.aeval_eq_eval] at hx ⊢
    have hc : e.symm.toRingHom ∘ (e ∘ X.coord x) = X.coord x :=
      funext fun _ => e.symm_apply_apply _
    rw [← hc, ← MvPolynomial.map_eval, hx]
    exact e.symm_apply_apply _
  · rintro ⟨P,hP,rfl⟩
    change P.IsHomogeneous d at hP
    refine ⟨_, hP.map e.toRingHom, ?_⟩
    funext x
    change MvPolynomial.aeval (e.toRingHom ∘ X.coord x) (MvPolynomial.map e.toRingHom P) =
      e.toRingHom (MvPolynomial.aeval (X.coord x) P)
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval, MvPolynomial.map_eval]

theorem conj_top : ((PV.conj X) e).top = X.top := by
  unfold top
  apply congrArg TopologicalSpace.generateFrom
  have hs (f : X → ℂ) : Function.support (e ∘ f) = Function.support f :=
    Set.ext fun _ => not_congr (map_eq_zero e)
  apply Set.ext
  intro s
  constructor
  · rintro ⟨d,f,hf,rfl⟩
    let g := e.symm ∘ f
    have he : e ∘ g = f := funext fun _ => e.apply_symm_apply _
    exact ⟨d,g,((PV.conj_form X) e).mp (by rwa [he]), he ▸ hs g⟩
  · rintro ⟨d,f,hf,rfl⟩
    exact ⟨d,e ∘ f,((PV.conj_form X) e).mpr hf,(hs f).symm⟩

theorem conj_reg {f : X → Y} (hf : X.Reg Y f) : ((PV.conj X) e).Reg ((PV.conj Y) e) f := by
  intro x
  obtain ⟨d,g,hg,h⟩ := hf x
  refine ⟨d,e ∘ g, (map_ne_zero e).mpr hg, fun i => ?_⟩
  have he : (e ∘ g) * (((PV.conj Y) e).var i ∘ f) = e ∘ (g * (Y.var i ∘ f)) :=
    funext fun _ => (map_mul e _ _).symm
  rw [he]
  exact ((PV.conj_form X) e).mpr (h i)

/-- Transport forms since coordinate definitions agree by multiplicativity. -/
theorem conj_prod_forms (d : ℕ) :
    (((PV.conj X) e).prod ((PV.conj Y) e)).forms d = (PV.conj (X.prod Y) e).forms d := by
  have he : (((PV.conj X) e).prod ((PV.conj Y) e)).coord = (PV.conj (X.prod Y) e).coord :=
    funext fun _ => funext fun _ => (map_mul e _ _).symm
  unfold forms ev
  rw [he]
  rfl

end PV

/-- Conjugate abelian variety (same underlying group). -/
abbrev AV.conj (X : AV) (e : AutC) : AV where
  toPV := (PV.conj X.toPV) e
  add := X.add
  irred := by
    unfold PV.Irred
    rw [(PV.conj_top X.toPV)]
    exact X.irred
  reg_add := by
    intro x
    obtain ⟨d,g,hg,h⟩ := PV.conj_reg _ _ e X.reg_add x
    refine ⟨d,g,hg,fun i => ?_⟩
    rw [PV.conj_prod_forms]
    exact h i
  reg_neg := PV.conj_reg _ _ e X.reg_neg

end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Transport -/
/-!
# Uniform constants at archimedean worlds

There are only finitely many coordinate-conjugate presentations to
consider, up to reindexing by automorphisms.
-/

section
noncomputable section

namespace Torus



/-- Uniformization at the identity world, without arithmetic hypotheses. -/
def BaseUniform : Prop :=
  ∀ X : AV, ∃ t : X ≃+ Torus X.g,
    @Continuous _ _ _ X.toPV.top t.symm ∧
    ∃ C > (0 : ℝ), ∀ x y : X,
      dist (t x) (t y) ≤ C * X.chord (.inf 1) x y ∧
      X.chord (.inf 1) x y ≤ C * dist (t x) (t y)

theorem BaseUniform.kit (h : BaseUniform) : TorusKit where
  torus X := by obtain ⟨t,ht,_⟩ := h X; exact ⟨t,ht⟩

private theorem chord_transport (X : PV) (e e' : AutC) (x y x' y' : X)
    (hx : ∀ i, e (X.coord x i) = e' (X.coord x' i))
    (hy : ∀ i, e (X.coord y i) = e' (X.coord y' i)) :
    X.chord (.inf e) x y = ((PV.conj X) e').chord (.inf 1) x' y' := by
  let w := World.inf e
  let w' := World.inf 1
  have hsx : X.size w x = ((PV.conj X) e').size w' x' :=
    W.sup_congr w w' (fun i => congrArg norm (hx i))
  have hsy : X.size w y = ((PV.conj X) e').size w' y' :=
    W.sup_congr w w' (fun i => congrArg norm (hy i))
  unfold PV.chord World.wedge
  rw [hsx, hsy]
  apply congrArg (· / _)
  apply W.sup_congr
  rintro ⟨i,j⟩
  change ‖e (X.coord x i * X.coord y j - X.coord x j * X.coord y i)‖ = _
  rw [map_sub, map_mul, map_mul, hx, hx, hy, hy]
  rfl

private theorem g_conj [TorusKit] (X : AV) (e : AutC) : (AV.conj X e).g = X.g := by
  have : (2 : ℕ) ^ (2 * (AV.conj X e).g) = 2 ^ (2 * X.g) :=
    (AV.torsion_card_of_kit (AV.conj X e) 2 (by decide)).symm.trans (AV.torsion_card_of_kit X 2 (by decide))
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective this)

/-- Transport the comparison through coordinates, with only finitely many conjugates
needed up to Galois action since the variety is defined over a number field. -/
theorem BaseUniform.archKit (h : BaseUniform) : ArchTorusKit where
  torus X halg := by
    letI := h.kit
    obtain ⟨F,hF,hX⟩ := halg.exists_defined
    let res (e : AutC) : F →ₐ[ℚ] ℂ := e.toRingHom.toRatAlgHom.comp F.val
    choose rep hr using (fun i : Set.range res => i.property)
    have H (i : Set.range res) :
        ∃ t : X ≃+ Torus X.g, ∃ C > (0 : ℝ), ∀ x y : X,
          let d := (AV.conj X (rep i)).chord (.inf 1) x y
          dist (t x) (t y) ≤ C * d ∧ d ≤ C * dist (t x) (t y) := by
      rw [← g_conj X (rep i)]
      obtain ⟨t,_,ht⟩ := h (AV.conj X (rep i))
      exact ⟨t,ht⟩
    choose t C hC ht using H
    obtain ⟨i₀,hi₀⟩ := Finite.exists_max C
    refine ⟨C i₀, hC i₀, fun e => ?_⟩
    let i : Set.range res := ⟨_,e,rfl⟩
    let g : AutC := (rep i)⁻¹ * e
    have hg : Fixes g F := by
      intro z hz
      have hze : rep i z = e z := DFunLike.congr_fun (hr i) ⟨z,hz⟩
      change (rep i).symm (e z) = z
      rw [← hze, RingEquiv.symm_apply_apply]
    have hs := hX hg
    refine ⟨(AV.Stable.actEquiv hs).trans (t i), fun x y => ?_⟩
    have hc (z : X) (j) : e (X.coord z j) = rep i (X.coord (X.act g z) j) := by
      rw [hs.coord_act]
      exact ((rep i).apply_symm_apply _).symm
    rw [chord_transport _ _ _ _ _ _ _ (hc x) (hc y)]
    obtain ⟨ha,hb⟩ := ht i (X.act g x) (X.act g y)
    have hd := nonneg_of_mul_nonneg_right ((dist_nonneg).trans ha) (hC i)
    exact ⟨ha.trans (mul_le_mul_of_nonneg_right (hi₀ i) hd),
      hb.trans (mul_le_mul_of_nonneg_right (hi₀ i) dist_nonneg)⟩

end Torus
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Euclidean -/
/-!
# Complex topology on projective varieties

Defined via affine charts. Chordal distance is continuous, and locally
bi-Lipschitz-comparable with sup distance in a chart.
-/

section
noncomputable section

open Filter Topology TopologicalSpace


namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

variable (X : PV)

/-- Usual Euclidean topology on complex points. -/
def euclidean : TopologicalSpace X :=
  generateFrom {s | ∃ (i : X.ι) (u : Set (X.ι → ℂ)),
    IsOpen u ∧ s = {x | X.coord x i ≠ 0 ∧ (PV.aff X) x i ∈ u}}

local instance (X : PV) : TopologicalSpace X := (PV.euclidean X)

variable {x : X} {i : X.ι}

private theorem euclid_basic (i : X.ι) {s : Set (X.ι → ℂ)} (hs : IsOpen s) :
    IsOpen {x : X | X.coord x i ≠ 0 ∧ (PV.aff X) x i ∈ s} :=
  isOpen_generateFrom_of_mem ⟨i, s, hs, rfl⟩

theorem euclid_eventually_ne (hx : X.coord x i ≠ 0) :
    ∀ᶠ y in 𝓝 x, X.coord y i ≠ 0 := by
  filter_upwards [((PV.euclid_basic X) i isOpen_univ).mem_nhds (x := x) ⟨hx,trivial⟩] with y hy using hy.1

theorem euclid_aff (hx : X.coord x i ≠ 0) :
    Tendsto (fun y => (PV.aff X) y i) (𝓝 x) (𝓝 ((PV.aff X) x i)) := by
  refine tendsto_nhds.mpr fun s hs hx' => ?_
  filter_upwards [((PV.euclid_basic X) i hs).mem_nhds (x := x) ⟨hx,hx'⟩] with y hy using hy.2

variable {α : Type*} {l : Filter α}

theorem euclid_of_rep {f : α → X} {c : α → ℂ} {b : ℂ}
    (hb : b ≠ 0)
    (h : Tendsto (fun a => c a • X.coord (f a)) l (𝓝 (b • X.coord x))) :
    Tendsto f l (𝓝 x) := by
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro _ ⟨i,s,hs,rfl⟩ ⟨hi,hx⟩
  replace h (j) : Tendsto (fun a => c a * X.coord (f a) j) l (𝓝 (b * X.coord x j)) :=
    tendsto_pi_nhds.mp h j
  have hne := (h i).eventually_ne (mul_ne_zero hb hi)
  have ht : Tendsto (fun a => (PV.aff X) (f a) i) l (𝓝 ((PV.aff X) x i)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hj := (h j).div (h i) (mul_ne_zero hb hi)
    rw [mul_div_mul_left _ _ hb] at hj
    refine hj.congr' ?_
    filter_upwards [hne] with a ha using mul_div_mul_left _ _ (mul_ne_zero_iff.mp ha).1
  filter_upwards [hne,ht.eventually (hs.mem_nhds hx)] with a ha ha'
    using ⟨(mul_ne_zero_iff.mp ha).2,ha'⟩

theorem euclid_of_aff {f : α → X} (hx : X.coord x i ≠ 0)
    (h : Tendsto (fun a => (PV.aff X) (f a) i) l (𝓝 ((PV.aff X) x i))) :
    Tendsto f l (𝓝 x) := by
  have heq : ∀ y : X, PV.aff X y i = (X.coord y i)⁻¹ • X.coord y := fun y => funext fun _ => div_eq_inv_mul ..
  simp only [heq] at h
  exact (PV.euclid_of_rep X) (inv_ne_zero hx) h

theorem euclidean_le : (PV.euclidean X) ≤ X.top := by
  apply le_generateFrom
  rintro s ⟨d,f,hf,rfl⟩
  obtain ⟨P,hP,rfl⟩ := (PV.mem_forms X).mp hf
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change X.ev P x ≠ 0 at hx
  rw [ev_apply] at hx
  have ha : (PV.aff X) x (X.lead x) = X.coord x := by
    funext j; simp [PV.aff, (X.normalized x).choose_spec.1]
  have ht := (P.continuous_eval.tendsto _).comp
    ((PV.euclid_aff X) (show X.coord x (X.lead x) ≠ 0 by
      rw [SAV.PV.lead, (X.normalized x).choose_spec.1]; exact one_ne_zero))
  rw [ha] at ht
  filter_upwards [ht.eventually_ne hx] with y hy
  change P.eval ((PV.aff X) y (X.lead x)) ≠ 0 at hy
  have hy_eq : PV.aff X y (X.lead x) = (X.coord y (X.lead x))⁻¹ • X.coord y := funext fun _ => div_eq_inv_mul ..
  rw [hy_eq, hP.eval_smul] at hy
  change X.ev P y ≠ 0
  rw [ev_apply]
  exact (mul_ne_zero_iff.mp hy).2

/-- Compactness via projection from normalized representatives of sup norm 1. -/
theorem euclid_compact : CompactSpace X where
  isCompact_univ := by
    refine isCompact_iff_ultrafilter_le_nhds.mpr fun u _ => ?_
    let r (y : X) := (‖X.coord y‖ : ℂ)⁻¹
    let v (y : X) := r y • X.coord y
    have hv (y : X) : v y ∈ Metric.sphere 0 1 := by
      have : ‖X.coord y‖ ≠ 0 := norm_ne_zero_iff.mpr (PV.Normalized.ne_zero (X.normalized y))
      simp [v, norm_smul, r, this]
    obtain ⟨w, hw, ht⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds (u.map v)
      (le_principal_iff.mpr (show ∀ᶠ y in (u : Filter X), v y ∈ Metric.sphere 0 1 from
        Eventually.of_forall hv))
    change Tendsto v u (𝓝 w) at ht
    have hw' : w ≠ 0 := by rintro rfl; simp at hw
    have cut (d : ℕ) (P : MvPolynomial X.ι ℂ) (hP : P.IsHomogeneous d)
        (hvan : ∀ y, P.eval (X.coord y) = 0) : P.eval w = 0 :=
      (isClosed_eq P.continuous_eval continuous_const).mem_of_tendsto ht
        (Eventually.of_forall fun y => by
          change P.eval (r y • X.coord y) = 0
          rw [hP.eval_smul, hvan, mul_zero])
    obtain ⟨y,c,rfl⟩ := (PV.cut_smul X) hw' cut
    have hc : c ≠ 0 := by rintro rfl; simp at hw'
    exact ⟨y, trivial, tendsto_id'.mp ((PV.euclid_of_rep X) hc ht)⟩



theorem euclid_chord : Continuous (fun z : X × X => X.chord (World.inf 1) z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro z
  let i := X.lead z.1
  let j := X.lead z.2
  let a (t : X × X) := (PV.aff X) t.1 i
  let b (t : X × X) := (PV.aff X) t.2 j
  have hi : X.coord z.1 i ≠ 0 := by simp [i]
  have hj : X.coord z.2 j ≠ 0 := by simp [j]
  have ha : ContinuousAt a z := ((PV.euclid_aff X) hi).comp continuous_fst.continuousAt
  have hb : ContinuousAt b z := ((PV.euclid_aff X) hj).comp continuous_snd.continuousAt
  have hw : ContinuousAt (fun t => (World.inf 1).wedge (a t) (b t)) z := by
    simp only [World.wedge, WorldH.sup_one_eq_norm]
    apply ContinuousAt.norm
    apply tendsto_pi_nhds.mpr
    intro p
    replace ha := tendsto_pi_nhds.mp ha
    replace hb := tendsto_pi_nhds.mp hb
    exact ((ha p.1).mul (hb p.2)).sub ((ha p.2).mul (hb p.1))
  have hd : ContinuousAt (fun t => (World.inf 1).sup (a t) * (World.inf 1).sup (b t)) z := by
    simp only [WorldH.sup_one_eq_norm]
    exact ha.norm.mul hb.norm
  have hd' : (World.inf 1).sup (a z) * (World.inf 1).sup (b z) ≠ 0 :=
    mul_ne_zero (zero_lt_one.trans_le ((PV.one_le_sup_aff X) (World.inf 1) hi)).ne'
      (zero_lt_one.trans_le ((PV.one_le_sup_aff X) (World.inf 1) hj)).ne'
  refine (hw.div hd hd').congr ?_
  filter_upwards [hd.eventually_ne hd'] with t ht
  exact (div_eq_iff ht).mpr (((PVX.wedge_aff X) (World.inf 1) _ _ _ _).trans (mul_assoc ..))

theorem euclid_t2 : T2Space X := by
  have he : Set.diagonal X = {z | X.chord (World.inf 1) z.1 z.2 = 0} :=
    Set.ext fun _ => ((PV.chord_eq_zero X) (World.inf 1)).symm
  rw [t2_iff_isClosed_diagonal, he]
  exact isClosed_eq (PV.euclid_chord X) continuous_const

open Asymptotics

theorem theta_aff (hx : X.coord x i ≠ 0) {f g : α → X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 x)) :
    (fun a => X.chord (World.inf 1) (f a) (g a)) =Θ[l] (fun a => (PV.aff X) (f a) i - (PV.aff X) (g a) i) := by
  constructor
  · refine isBigO_iff.mpr ⟨(World.inf 1).loss 2, ?_⟩
    filter_upwards [hf.eventually ((PV.euclid_eventually_ne X) hx), hg.eventually ((PV.euclid_eventually_ne X) hx)] with a ha hb
    rw [Real.norm_of_nonneg ((PVX.chord_nonneg X) (World.inf 1) (f a) (g a)), ← WorldH.sup_one_eq_norm]
    exact (PV.chord_le_aff_ne X) ha hb
  · let B := ‖(PV.aff X) x i‖ + 1
    have hb : ∀ᶠ y in 𝓝 x, X.coord y i ≠ 0 ∧ (World.inf 1).sup ((PV.aff X) y i) ≤ B := by
      simp only [WorldH.sup_one_eq_norm]
      exact ((PV.euclid_eventually_ne X) hx).and
        (((PV.euclid_aff X) hx).norm.eventually (ge_mem_nhds (lt_add_one _)))
    refine isBigO_iff.mpr ⟨B ^ 2, ?_⟩
    filter_upwards [hf.eventually hb, hg.eventually hb] with a ha ha'
    rw [Real.norm_of_nonneg (PVX.chord_nonneg X (World.inf 1) (f a) (g a)), ← WorldH.sup_one_eq_norm]
    exact (PV.aff_sub_le_of_bounds X) (World.inf 1) ha.1 ha'.1 ha.2 ha'.2

end PV
end
end


/-! ### Verbatim source: OAI/NumberTheory/ShaAV/Torus/Add -/
/-!
# Analyticity of regular maps

Local expression by an analytic function on the ambient affine space.
As consequences the Euclidean group is topological, and translations
are locally bi-Lipschitz.
-/

section
noncomputable section

open Filter Topology Asymptotics




local instance (X : PV) : TopologicalSpace X := (PV.euclidean X)

namespace PV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

variable {X Y : PV} {f : X → Y}

/-- A regular map in affine charts is the restriction of an analytic function. -/
theorem Reg.analytic_aff (hf : X.Reg Y f) {i : X.ι} {j : Y.ι} {x : X}
    (hi : X.coord x i ≠ 0) (hj : Y.coord (f x) j ≠ 0) :
    ∃ F : (X.ι → ℂ) → Y.ι → ℂ, AnalyticAt ℂ F ((PV.aff X) x i) ∧
      ∀ᶠ y in 𝓝 x, F ((PV.aff X) y i) = (PV.aff Y) (f y) j := by
  obtain ⟨d,g,hg,h⟩ := hf x
  choose P hP he using fun k => (PV.mem_forms X).mp (h k)
  have he' (y : X) (k : Y.ι) :
      (P k).eval ((PV.aff X) y i) =
        ((X.coord y i)⁻¹ ^ d * g y) * Y.coord (f y) k := by
    have hy_eq : PV.aff X y i = (X.coord y i)⁻¹ • X.coord y := funext fun _ => div_eq_inv_mul ..
    rw [hy_eq, (hP k).eval_smul, ← ev_apply, he, mul_assoc]
    rfl
  have hn : (P j).eval ((PV.aff X) x i) ≠ 0 := by
    rw [he']
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hi)) hg) hj
  have ha (k) : AnalyticAt ℂ (fun v => (P k).eval v) ((PV.aff X) x i) :=
    AnalyticOnNhd.eval_mvPolynomial (P k) _ trivial
  refine ⟨fun v k => (P k).eval v / (P j).eval v,
    AnalyticAt.pi fun k => (ha k).div (ha j) hn, ?_⟩
  have ht : Tendsto (fun y => (P j).eval ((PV.aff X) y i)) (𝓝 x)
      (𝓝 ((P j).eval ((PV.aff X) x i))) :=
    (ha j).continuousAt.tendsto.comp ((PV.euclid_aff X) hi)
  filter_upwards [ht.eventually_ne hn] with y hy
  funext k
  rw [he', he']
  rw [he'] at hy
  exact mul_div_mul_left _ _ (mul_ne_zero_iff.mp hy).1

theorem Reg.euclid_tendsto (hf : X.Reg Y f) (x : X) :
    Tendsto f (𝓝 x) (𝓝 (f x)) := by
  have hi : X.coord x (X.lead x) ≠ 0 := by simp
  have hj : Y.coord (f x) (Y.lead (f x)) ≠ 0 := by simp
  obtain ⟨F,hF,he⟩ := Reg.analytic_aff hf hi hj
  have ht := hF.continuousAt.tendsto.comp ((PV.euclid_aff X) hi)
  rw [he.self_of_nhds] at ht
  exact (PV.euclid_of_aff Y) hj (ht.congr' he)

variable (X Y)

private def tensor (p : (X.ι → ℂ) × (Y.ι → ℂ)) (i : (X.prod Y).ι) : ℂ :=
  p.1 (ofLex i).1 * p.2 (ofLex i).2

private theorem analytic_tensor (p) : AnalyticAt ℂ (tensor X Y) p := by
  have h1 : AnalyticAt ℂ Prod.fst p := analyticAt_fst
  have h2 : AnalyticAt ℂ Prod.snd p := analyticAt_snd
  exact AnalyticAt.pi fun i =>
    (analyticAt_pi_iff.mp h1 (ofLex i).1).mul (analyticAt_pi_iff.mp h2 (ofLex i).2)

private theorem tensor_aff (x : X) (y : Y) (i : X.ι) (j : Y.ι) :
    tensor X Y ((PV.aff X) x i, (PV.aff Y) y j) = PV.aff (SAV.PV.prod X Y) (x,y) (toLex (i,j)) :=
  funext fun _ => div_mul_div_comm ..

theorem euclid_prod (x : X) (y : Y) :
    Tendsto id (𝓝 (x,y)) (@nhds _ (PV.euclidean (SAV.PV.prod X Y)) (x,y)) := by
  have hi : X.coord x (X.lead x) ≠ 0 := by rw [SAV.PV.lead, (X.normalized x).choose_spec.1]; exact one_ne_zero
  have hj : Y.coord y (Y.lead y) ≠ 0 := by rw [SAV.PV.lead, (Y.normalized y).choose_spec.1]; exact one_ne_zero
  have hp : (X.prod Y).coord (x,y) (toLex (X.lead x, Y.lead y)) ≠ 0 := mul_ne_zero hi hj
  have ht := ((PV.analytic_tensor X) Y _).continuousAt.tendsto.comp
    ((((PV.euclid_aff X) hi).comp (continuous_fst.tendsto (x,y))).prodMk_nhds
      (((PV.euclid_aff Y) hj).comp (continuous_snd.tendsto (x,y))))
  apply PV.euclid_of_aff (SAV.PV.prod X Y) hp
  simp only [Function.comp_def, tensor_aff] at ht
  exact ht

end PV

namespace AV
open Conjectures.Bsd.ShaAvCoarseV1.SAV.AV

variable (X : AV)

theorem euclid_group : IsTopologicalAddGroup X where
  continuous_add := continuous_iff_continuousAt.mpr fun ⟨x,y⟩ =>
    (PV.Reg.euclid_tendsto X.reg_add (x,y)).comp ((PV.euclid_prod X) _ x y)
  continuous_neg := continuous_iff_continuousAt.mpr (PV.Reg.euclid_tendsto X.reg_neg)

theorem analytic_add {x y : X} {i j k : X.ι}
    (hi : X.coord x i ≠ 0) (hj : X.coord y j ≠ 0) (hk : X.coord (x + y) k ≠ 0) :
    ∃ F : (X.ι → ℂ) × (X.ι → ℂ) → X.ι → ℂ,
      AnalyticAt ℂ F ((PV.aff X) x i, (PV.aff X) y j) ∧
      ∀ᶠ z in 𝓝 (x,y), F ((PV.aff X) z.1 i, (PV.aff X) z.2 j) = (PV.aff X) (z.1 + z.2) k := by
  have hp : (X.prod X).coord (x,y) (toLex (i,j)) ≠ 0 := mul_ne_zero hi hj
  obtain ⟨F,hF,he⟩ := PV.Reg.analytic_aff X.reg_add hp hk
  refine ⟨_, hF.comp_of_eq ((PV.analytic_tensor X) _ _) ((PV.tensor_aff X) _ _ _ _ _), ?_⟩
  filter_upwards [((PV.euclid_prod X) _ x y).eventually he] with z hz
  rw [Function.comp_apply, PV.tensor_aff]
  exact hz

local instance (X : AV) : IsTopologicalAddGroup X := (AV.euclid_group X)



private theorem translate_bigO {α : Type*} {l : Filter α} {f g h : α → X} {x y : X}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 x)) (hh : Tendsto h l (𝓝 y)) :
    (fun a => X.chord (World.inf 1) (f a + h a) (g a + h a)) =O[l]
      (fun a => X.chord (World.inf 1) (f a) (g a)) := by
  let i := X.lead x
  let j := X.lead y
  let k := X.lead (x + y)
  have hi : X.coord x i ≠ 0 := by simp [i]
  have hj : X.coord y j ≠ 0 := by simp [j]
  have hk : X.coord (x+y) k ≠ 0 := by simp [k]
  obtain ⟨F,hF,he⟩ := (AV.analytic_add X) hi hj hk
  refine (PV.theta_aff X.toPV hk (hf.add hh) (hg.add hh)).1.trans (IsBigO.trans ?_ (PV.theta_aff X.toPV hi hf hg).2)
  have hb := hF.hasStrictFDerivAt.isBigO_sub.comp_tendsto
    (((((PV.euclid_aff X) hi).comp hf).prodMk_nhds (((PV.euclid_aff X) hj).comp hh)).prodMk_nhds
      ((((PV.euclid_aff X) hi).comp hg).prodMk_nhds (((PV.euclid_aff X) hj).comp hh)))
  rw [← isBigO_norm_right] at hb ⊢
  refine hb.congr' ?_ ?_
  · filter_upwards [(hf.prodMk_nhds hh).eventually he, (hg.prodMk_nhds hh).eventually he]
      with a hf' hg' using congrArg₂ (· - ·) hf' hg'
  · filter_upwards with a
    simp [Prod.norm_def]

/-- Chordal distance near the diagonal is comparable to chord of difference from zero. -/
theorem theta_sub (x : X) :
    (fun z => X.chord (World.inf 1) (z.1 - z.2) 0) =Θ[𝓝 (x,x)] (fun z => X.chord (World.inf 1) z.1 z.2) := by
  have hf : Tendsto Prod.fst (𝓝 (x,x)) (𝓝 x) := continuous_fst.continuousAt
  have hg : Tendsto Prod.snd (𝓝 (x,x)) (𝓝 x) := continuous_snd.continuousAt
  have hd := hf.sub hg
  rw [sub_self] at hd
  constructor
  · simpa [sub_eq_add_neg] using (AV.translate_bigO X) hf hg hg.neg
  · simpa using (AV.translate_bigO X) hd tendsto_const_nhds hg

end AV
end
end

end Conjectures.Bsd.ShaAvTorusV1
