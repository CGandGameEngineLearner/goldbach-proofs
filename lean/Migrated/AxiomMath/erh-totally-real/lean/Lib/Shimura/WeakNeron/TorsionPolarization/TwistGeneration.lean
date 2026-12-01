import Lib.Shimura.WeakNeron.TorsionPolarization.AffineRationalFrame
import Lib.Shimura.WeakNeron.TorsionPolarization.ProjectiveCoordinates

/-! # Global generators of sufficiently high twists on the integral projective family

A local frame at a given point extends to its affine projective chart after clearing
denominators. Multiplication by a high power of that homogeneous coordinate then
clears the poles across all the other projective charts simultaneously. -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open scoped Topology
namespace New.WeakNeron.TorsionPolarization
open RationalUnits CubePerf

variable {X : Scheme.{0}} [IsIntegral X] {ι κ R : Type} [CommRing R]
    {f : X ⟶ Spec (.of R)} {H : LineBundle X ι}

private lemma germ_projectiveRatio (hH : H.IsLinearSystem) (a i : ι)
    (ha : genericPoint X ∈ H.opens a) :
    X.presheaf.germ _ _ ha (projectiveRatio hH a i) = genericTransition H a i :=
  (PointFn.ofSection_fromSpecStalk ha _).symm.trans
    (ofSection_projectiveRatio hH a i (PointFn.landsIn_fromSpecStalk ha))

omit [IsIntegral X] in

private lemma mem_diag_twist (M : LineBundle X κ) (b : κ) (a : ι) (n : ℕ)
    {y : X} (hb : y ∈ M.opens b) (ha : y ∈ H.opens a) :
    y ∈ (M.mul (H.pow n)).opens (b, fun _ ↦ a) :=
  ⟨hb, by
    change y ∈ (↑(⨅ _ : Fin n, H.opens a) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.2 fun _ ↦ ha⟩

private lemma diag_transition (M : LineBundle X κ) (b j : κ) (a i : ι) (n : ℕ) :
    genericTransition (M.mul (H.pow n)) (b,fun _ ↦ a) (j,fun _ ↦ i) =
      genericTransition M b j * genericTransition H a i ^ n := by
  simp [genericTransition,LineBundle.mul,LineBundle.pow]

variable [Finite ι]

/-- A neighborhood of each point has a generator at every sufficiently high power.
The neighborhood is fixed before the power is chosen. -/
private theorem exists_twist_generator_near (hH : H.IsProjEmbedding f) (M : LineBundle X κ) (x : X) :
    ∃ (W : X.Opens) (_ : x ∈ W) (N : ℕ), ∀ n ≥ N,
      ∃ (s : Sec (M.mul (H.pow n))) (w : κ × (Fin n → ι)), W ≤ X.basicOpen (s.f w) := by
  classical
  obtain ⟨j,hj⟩ := M.isOpenCover.exists_mem x
  obtain ⟨i,hi⟩ := H.isOpenCover.exists_mem x
  obtain ⟨hUi,-⟩ := hH.exists_affine_chart i
  obtain ⟨c,W,hx,hW,hc,hunit,reg⟩ := exists_affineRationalFrame M hUi hi hj
  let r (b : κ) := c * genericTransition M b j
  have coc (b d : κ) (hb : genericPoint X ∈ M.opens b) (hd : genericPoint X ∈ M.opens d) :
      genericTransition M b d * r d = r b := by
    dsimp [r]
    rw [← genericTransition_mul M hb hd (genericPoint_mem hj)]
    ring
  have clear (a : ι) : ∃ N : ℕ, ∀ y ∈ H.opens a, ∀ n ≥ N, ∀ b, y ∈ M.opens b →
      genericTransition H a i ^ n * r b ∈ localSubring y := by
    by_cases ha : genericPoint X ∈ H.opens a
    · let t := projectiveRatio hH.isLinearSystem a i
      have ht : X.basicOpen t = H.opens a ⊓ H.opens i := basicOpen_projectiveRatio _ _ _
      obtain ⟨haff,-⟩ := hH.exists_affine_chart a
      have hclear := exists_pow_mul_rationalCoefficients M haff t
        (show genericPoint X ∈ X.basicOpen t from ht ▸ ⟨ha,genericPoint_mem hi⟩) r coc
        (fun y hy b hb ↦ reg y (show y ∈ H.opens a ⊓ H.opens i from ht ▸ hy).2 b hb)
      simpa only [t,germ_projectiveRatio] using hclear
    · exact ⟨0,fun _ h ↦ (ha (genericPoint_mem h)).elim⟩
  choose N hN using clear
  let _ := Fintype.ofFinite ι
  refine ⟨W,hx,Finset.univ.sup N,fun n hn ↦ ?_⟩
  let T := M.mul (H.pow n)
  let w : κ × (Fin n → ι) := (j,fun _ ↦ i)
  have hw : x ∈ T.opens w := mem_diag_twist M j i n hj hi
  let coeff (d : κ × (Fin n → ι)) := c * genericTransition T d w
  have hloc (d : κ × (Fin n → ι)) (y : X) (hy : y ∈ T.opens d) :
      coeff d ∈ localSubring y := by
    obtain ⟨a,ha⟩ := H.isOpenCover.exists_mem y
    let e : κ × (Fin n → ι) := (d.1,fun _ ↦ a)
    have he : y ∈ T.opens e := mem_diag_twist M _ _ _ hy.1 ha
    have h := hN a y ha n ((Finset.le_sup (f := N) (Finset.mem_univ a)).trans hn) d.1 hy.1
    have eqn : coeff d = genericTransition T d e * (genericTransition H a i ^ n * r d.1) := by
      dsimp only [coeff,r]
      rw [← genericTransition_mul T (genericPoint_mem hy) (genericPoint_mem he) (genericPoint_mem hw)]
      rw [show genericTransition T e w = _ from diag_transition M d.1 j a i n]
      ring
    exact eqn ▸ (localSubring y).mul_mem (genericTransition_mem T hy he) h
  obtain ⟨s,hs⟩ := exists_sec_of_rational_coefficients T coeff hloc fun a b h ↦ by
    rw [← genericTransition_eq_germ T h]
    dsimp only [coeff]
    rw [← genericTransition_mul T h.1 h.2 (genericPoint_mem hw)]
    ring
  refine ⟨s,w,fun y hy ↦ ?_⟩
  have hyw : y ∈ T.opens w := mem_diag_twist M j i n (hW hy).2 (hW hy).1
  have e : X.presheaf.germ _ _ (genericPoint_mem hyw) (s.f w) = c := by
    rw [hs]
    change c * genericTransition T w w = c
    rw [genericTransition_self T (genericPoint_mem hw),mul_one]
  exact mem_basicOpen_of_inverse_regular hyw _ (e ▸ hc) (e ▸ (hunit y hy).2)

/-- Finitely many global sections generate every sufficiently high twist of any line
bundle on the given integral projective scheme, with generation on the actual charts. -/
theorem eventually_twist_generated (hH : H.IsProjEmbedding f) (M : LineBundle X κ) :
    ∀ᶠ n : ℕ in atTop, ∃ (t : ℕ) (u : Fin t → Sec (M.mul (H.pow n))),
      ∀ x : X, ∃ (i : Fin t) (a : κ × (Fin n → ι)), x ∈ X.basicOpen ((u i).f a) := by
  classical
  have : IsProper f := hH.isProper
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  choose W hx N gen using exists_twist_generator_near hH M
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (W x : Set X))
    (fun x ↦ (W x).isOpen) (fun x _ ↦ Set.mem_iUnion.2 ⟨x,hx x⟩)
  filter_upwards [eventually_ge_atTop (F.sup N)] with n hn
  choose u a hu using fun z : F ↦ gen z n ((Finset.le_sup z.2).trans hn)
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  refine ⟨F.card,fun i ↦ u (e i),fun x ↦ ?_⟩
  obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_univ x))
  exact ⟨e.symm ⟨z,hz⟩,a ⟨z,hz⟩,by simpa using hu ⟨z,hz⟩ hxz⟩

end New.WeakNeron.TorsionPolarization
