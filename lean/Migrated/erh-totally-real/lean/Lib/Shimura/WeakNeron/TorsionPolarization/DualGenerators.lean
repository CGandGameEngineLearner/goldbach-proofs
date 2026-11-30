import Lib.Shimura.WeakNeron.TorsionPolarization.SectionReconstruction

/-! # Sections in the coordinates supplied by generators of a twisted dual -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace New.WeakNeron.TorsionPolarization.Reconstruction
open CubePerf

variable {Y : Scheme.{0}} {η ι I : Type} {M : LineBundle Y η} {B : LineBundle Y ι}

abbrev twistCoord {P : LineBundle Y η} (s : Sec (P.mul B)) (i : η) (j : ι) {U : Y.Opens}
    (hi : U ≤ P.opens i) (hj : U ≤ B.opens j) : Γ(Y,U) := coord s (i,j) (le_inf hi hj)

theorem tr_product {P : LineBundle Y η} (i l : η) (j p : ι) {U : Y.Opens}
    (hi : U ≤ P.opens i) (hl : U ≤ P.opens l) (hj : U ≤ B.opens j) (hp : U ≤ B.opens p) :
    tr (P.mul B) (i,j) (l,p) (le_inf hi hj) (le_inf hl hp) = tr P i l hi hl * tr B j p hj hp := by
  refine eq_of_ofSection_eq fun A x hx ↦ ?_
  simp only [tr, map_mul, Pi.mul_apply, rs, PointFn.ofSection_map _ _ hx,
    ofSection_transUnit (P.mul B) (i,j) (l,p) (hx.mono (le_inf (le_inf hi hj) (le_inf hl hp))),
    ofSection_transUnit P i l (hx.mono (le_inf hi hl)), ofSection_transUnit B j p (hx.mono (le_inf hj hp))]
  rfl

theorem tr_inverse (i l : η) {U : Y.Opens} (hi : U ≤ M.opens i) (hl : U ≤ M.opens l) :
    tr M.inv i l hi hl = tr M l i hl hi := by
  refine eq_of_ofSection_eq fun A x hx ↦ ?_
  simp only [tr, rs, PointFn.ofSection_map _ _ hx,
    ofSection_transUnit M.inv i l (hx.mono (le_inf hi hl)), ofSection_transUnit M l i (hx.mono (le_inf hl hi))]
  rfl

theorem dual_transport (d : Sec (M.inv.mul B)) (i l : η) (j p : ι) {U : Y.Opens}
    (hi : U ≤ M.opens i) (hl : U ≤ M.opens l) (hj : U ≤ B.opens j) (hp : U ≤ B.opens p) :
    tr M i l hi hl * twistCoord d i j hi hj = tr B j p hj hp * twistCoord d l p hl hp := by
  have e := coord_congr d (i,j) (l,p) (le_inf hi hj) (le_inf hl hp)
  change twistCoord d i j hi hj = _ at e
  rw [tr_product (P := M.inv) i l j p hi hl hj hp, tr_inverse i l hi hl] at e
  rw [e]
  calc
    _ = (tr M i l hi hl * tr M l i hl hi) * (tr B j p hj hp * twistCoord d l p hl hp) := by ring
    _ = _ := by rw [tr_mul i l i hi hl hi,tr_self,one_mul]

/-- The product of an original section with one generator of its twisted dual,
written in the charts of the untwisted target. -/
theorem exists_product (s : Sec M) (d : Sec (M.inv.mul B)) : ∃ z : Sec B,
    ∀ i j {U : Y.Opens} (hi : U ≤ M.opens i) (hj : U ≤ B.opens j),
    coord z j hj = coord s i hi * twistCoord d i j hi hj := by
  let W (a : η × ι) := M.opens a.1 ⊓ B.opens a.2
  let v (a : η × ι) : Γ(Y,W a) := coord s a.1 (U := W a) inf_le_left * twistCoord d a.1 a.2 (U := W a) inf_le_left inf_le_right
  have hv (a : η × ι) {U : Y.Opens} (ha : U ≤ W a) :
      rs Y ha (v a) = coord s a.1 (ha.trans inf_le_left) *
        twistCoord d a.1 a.2 (ha.trans inf_le_left) (ha.trans inf_le_right) := by
    exact ((rs Y ha).map_mul _ _).trans (congrArg₂ (· * ·)
      (rs_rs _ ha (s.f a.1)) (rs_rs _ ha (d.f a)))
  have hw : ⨆ a, W a = ⊤ := (M.inv.mul B).cover
  obtain ⟨z,hz⟩ := exists_section W Prod.snd (fun _ ↦ inf_le_right) hw v (by
    intro a b U ha hb
    have hai := ha.trans inf_le_left
    have hbi := hb.trans inf_le_left
    have haj := ha.trans inf_le_right
    have hbj := hb.trans inf_le_right
    rw [hv a ha, hv b hb, coord_congr s a.1 b.1 hai hbi]
    have h := dual_transport d a.1 b.1 a.2 b.2 hai hbi haj hbj
    linear_combination coord s b.1 hbi * h)
  refine ⟨z, fun i j U hi hj ↦ ?_⟩
  exact (rs_rs _ (le_inf hi hj) _).symm.trans <|
    (congrArg (rs Y (le_inf hi hj)) (hz (i,j))).trans (hv (i,j) (le_inf hi hj))

variable (d : I → Sec (M.inv.mul B))

/-- Open chart where a specified dual generator gives a frame. -/
def domain (a : I × (η × ι)) : Y.Opens := Y.basicOpen ((d a.1).f a.2)

theorem domain_le (a : I × (η × ι)) : domain d a ≤ M.opens a.2.1 ⊓ B.opens a.2.2 :=
  Y.basicOpen_le _

theorem domain_unit (a : I × (η × ι)) :
    IsUnit (rs Y (domain_le d a) ((d a.1).f a.2)) := by
  apply isUnit_of_basicOpen
  intro y hy
  exact (mem_basicOpen_rs (domain_le d a) _ hy).2 hy

abbrev frameUnit (a : I × (η × ι)) : Γ(Y,domain d a)ˣ := (domain_unit d a).unit

variable (z : I → Sec B)

/-- Vanishing of the minors relating the target sections to the dual generators. -/
def Compatible : Prop :=
  ∀ k l i j (U : Y.Opens) (hi : U ≤ M.opens i) (hj : U ≤ B.opens j),
    coord (z k) j hj * twistCoord (d l) i j hi hj =
    coord (z l) j hj * twistCoord (d k) i j hi hj

/-- On the nonvanishing locus of the kth generator, divide the kth component by it. -/
def quotientOn (a : I × (η × ι)) : Γ(Y,domain d a) :=
  coord (z a.1) a.2.2 ((domain_le d a).trans inf_le_right) * ↑(frameUnit d a)⁻¹

theorem quotientOn_mul (hz : Compatible d z) (a : I × (η × ι)) (l : I) {U : Y.Opens}
    (ha : U ≤ domain d a) :
    rs Y ha (quotientOn d z a) * twistCoord (d l) a.2.1 a.2.2
        (ha.trans ((domain_le d a).trans inf_le_left)) (ha.trans ((domain_le d a).trans inf_le_right)) =
      coord (z l) a.2.2 (ha.trans ((domain_le d a).trans inf_le_right)) := by
  have h := hz a.1 l a.2.1 a.2.2 U (ha.trans ((domain_le d a).trans inf_le_left))
    (ha.trans ((domain_le d a).trans inf_le_right))
  have hu : rs Y ha (↑(frameUnit d a)⁻¹) * twistCoord (d a.1) a.2.1 a.2.2
      (ha.trans ((domain_le d a).trans inf_le_left)) (ha.trans ((domain_le d a).trans inf_le_right)) = 1 := by
    rw [show twistCoord (d a.1) _ _ _ _ = rs Y ha ↑(frameUnit d a) from (rs_rs _ _ _).symm,
      ← map_mul,Units.inv_mul,map_one]
  simp only [quotientOn,map_mul,coord,rs_rs]
  linear_combination rs Y ha ↑(frameUnit d a)⁻¹ * h + coord (z l) a.2.2 _ * hu

/-- Generation means that the pointwise unit loci of the original section coordinates cover. -/
def Generates : Prop := ∀ x : Y, ∃ k a, x ∈ Y.basicOpen ((d k).f a)

theorem domain_cover (hd : Generates d) : ⨆ a, domain d a = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨k,a,h⟩ := hd x
  exact Opens.mem_iSup.2 ⟨(k,a),h⟩

/-- Dividing on one nonvanishing chart gives every prescribed target coordinate
after change of trivializations. -/
theorem quotient_transport (hz : Compatible d z) (a : I × (η × ι)) (l : I) (i : η) (j : ι)
    {U : Y.Opens} (ha : U ≤ domain d a) (hi : U ≤ M.opens i) (hj : U ≤ B.opens j) :
    tr M i a.2.1 hi (ha.trans ((domain_le d a).trans inf_le_left)) * rs Y ha (quotientOn d z a) *
        twistCoord (d l) i j hi hj = coord (z l) j hj := by
  let hai := ha.trans ((domain_le d a).trans inf_le_left)
  let haj := ha.trans ((domain_le d a).trans inf_le_right)
  calc
    _ = rs Y ha (quotientOn d z a) * (tr M i a.2.1 hi hai * twistCoord (d l) i j hi hj) := by ring
    _ = _ := by
      rw [dual_transport (d l) i a.2.1 j a.2.2 hi hai hj haj,
        ← mul_left_comm, quotientOn_mul d z hz a l ha]
      exact (coord_congr (z l) j a.2.2 hj haj).symm

theorem quotientOn_glue (hz : Compatible d z) (a b : I × (η × ι)) {U : Y.Opens}
    (ha : U ≤ domain d a) (hb : U ≤ domain d b) :
    rs Y ha (quotientOn d z a) = tr M a.2.1 b.2.1 (ha.trans ((domain_le d a).trans inf_le_left))
      (hb.trans ((domain_le d b).trans inf_le_left)) * rs Y hb (quotientOn d z b) := by
  apply ((frameUnit d a).isUnit.map (rs Y ha)).mul_right_cancel
  rw [show rs Y ha ↑(frameUnit d a) = twistCoord (d a.1) a.2.1 a.2.2
    (ha.trans ((domain_le d a).trans inf_le_left)) (ha.trans ((domain_le d a).trans inf_le_right))
    from rs_rs _ _ _]
  exact (quotientOn_mul d z hz a a.1 ha).trans (quotient_transport d z hz b a.1 a.2.1 a.2.2 hb _ _).symm

theorem exists_section_of_compatible (hd : Generates d) (hz : Compatible d z) :
    ∃ s : Sec M, ∀ a, coord s a.2.1 ((domain_le d a).trans inf_le_left) = quotientOn d z a := by
  exact exists_section (domain d) (fun a ↦ a.2.1) (fun a ↦ (domain_le d a).trans inf_le_left)
    (domain_cover d hd) _ fun a b _ ha hb ↦ quotientOn_glue d z hz a b ha hb

/-- All chart coordinates of the recovered section multiply back to the original sections. -/
theorem recovered_product (hd : Generates d) (hz : Compatible d z) {s : Sec M}
    (hs : ∀ a, coord s a.2.1 ((domain_le d a).trans inf_le_left) = quotientOn d z a)
    (l : I) (i : η) (j : ι) {U : Y.Opens} (hi : U ≤ M.opens i) (hj : U ≤ B.opens j) :
    coord s i hi * twistCoord (d l) i j hi hj = coord (z l) j hj := by
  apply eq_of_cover (domain d) (domain_cover d hd)
  intro a
  let ha : U ⊓ domain d a ≤ domain d a := inf_le_right
  let hsi := (domain_le d a).trans inf_le_left
  have eqs := (rs_rs hsi ha _).symm.trans (congrArg (rs Y ha) (hs a))
  rw [map_mul,show rs Y inf_le_left (coord s i hi) = _ from rs_rs hi inf_le_left _,
    show rs Y inf_le_left (twistCoord (d l) i j hi hj) = _ from rs_rs _ inf_le_left _,
    show rs Y inf_le_left (coord (z l) j hj) = _ from rs_rs hj inf_le_left _]
  rw [show rs Y (inf_le_left.trans hi) (s.f i) = _ from
    coord_congr s i a.2.1 (inf_le_left.trans hi) (ha.trans hsi)]
  change _ * (rs Y (ha.trans hsi) (s.f a.2.1)) * _ = _
  rw [eqs]
  exact quotient_transport d z hz a l i j ha _ _

/-- Multiplication by the generators represents a section by the given tuple. -/
def Represents (s : Sec M) : Prop :=
  ∀ (l : I) (i : η) (j : ι) (U : Y.Opens) (hi : U ≤ M.opens i) (hj : U ≤ B.opens j),
    coord s i hi * twistCoord (d l) i j hi hj = coord (z l) j hj

theorem Represents.compatible {s : Sec M} (h : Represents d z s) : Compatible d z := by
  intro k l i j U hi hj
  rw [← h k i j U hi hj,← h l i j U hi hj]
  ring

theorem Represents.eq_quotient {s : Sec M} (h : Represents d z s) (a : I × (η × ι)) :
    coord s a.2.1 ((domain_le d a).trans inf_le_left) = quotientOn d z a := by
  apply (frameUnit d a).isUnit.mul_right_cancel
  exact (h a.1 a.2.1 a.2.2 (domain d a) ((domain_le d a).trans inf_le_left)
    ((domain_le d a).trans inf_le_right)).trans (by rw [quotientOn,mul_assoc,Units.inv_mul,mul_one])

theorem Represents.unique (hd : Generates d) {s t : Sec M} (hs : Represents d z s)
    (ht : Represents d z t) : s = t :=
  sec_ext _ _ _ (domain_cover d hd) (fun a ↦ (hs.eq_quotient d z a).trans (ht.eq_quotient d z a).symm)

theorem exists_represented (hd : Generates d) (hz : Compatible d z) : ∃ s : Sec M, Represents d z s := by
  obtain ⟨s,hs⟩ := exists_section_of_compatible d z hd hz
  exact ⟨s,fun l i j _ hi hj ↦ recovered_product d z hd hz hs l i j hi hj⟩

theorem exists_representation (s : Sec M) : ∃ z : I → Sec B, Represents d z s := by
  choose z hz using fun l ↦ exists_product s (d l)
  exact ⟨z,fun l i j _ hi hj ↦ (hz l i j hi hj).symm⟩

theorem Represents.tuple_unique {s : Sec M} {w : I → Sec B} (hz : Represents d z s)
    (hw : Represents d w s) : z = w := by
  funext l
  apply sec_ext (fun a : η × ι ↦ (M.mul B).opens a) Prod.snd (fun _ ↦ inf_le_right) (M.mul B).cover
  intro a
  exact (hz l a.1 a.2 _ inf_le_left inf_le_right).symm.trans (hw l a.1 a.2 _ inf_le_left inf_le_right)

end New.WeakNeron.TorsionPolarization.Reconstruction
