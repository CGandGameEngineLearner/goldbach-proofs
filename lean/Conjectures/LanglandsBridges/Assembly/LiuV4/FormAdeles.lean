import Conjectures.LanglandsBridges.Assembly.LiuV4.FormProduct
namespace LiuGlobalTransfer.Form
open TMA EnvB Extension Filter
open ResearchSupport.Defs.Ramanujan (Place)
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
variable {F : Type} [Field F] {m n : ℕ}
  {σ : G F →* Equiv.Perm (Fin n)}
  {H : Subgroup (U (Fin m) (B F))} {Q : Subgroup (U (Fin n) (B F))}
  {S : Set (MvPolynomial (ICv.Z (Fin n)) ℤ)}
noncomputable abbrev Original (V : Place F → ValuationSubring (B F)) (h : ClosedModel H) :=
  fun v => localGroup (coeV (V v)) h
abbrev Restricted {P : Type} (A : P → Type) [∀ v, Group (A v)] (K : ∀ v, Subgroup (A v)) :=
  RestrictedProduct A (fun v => (K v : Set (A v))) cofinite

theorem adelicForms (p : ℕ) [Fact p.Prime] [CharP F p]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (ho : IsOpen (σ.ker : Set (G F))) (hH : ClosedModel H) (hQ : ClosedModel Q)
    (hq : ∀ x, x ∈ Q ↔ ICv.good S x) (st : stable Q σ)
    (t : H ≃* Q) (hf : SepPoly F t) (hb : SepPoly F t.symm)
    (d : G F → Q) (ld : IsLocallyConstant d)
    (hs : SAct Q (fun g => (d g).val) σ) (hm : Multi Q (fun g => (d g).val) σ)
    (eq : ∀ g : G F, ∀ x : H, ∃ y : H, (∀ i j, y.val.val i j = g (x.val.val i j)) ∧
      (t y).val.val = tw (fun g => (d g).val) σ g (t x).val.val)
    (V : Place F → ValuationSubring (B F)) (hv : ∀ v, (V v).comap (algebraMap F (B F)) = v.val)
    (j : ∀ v, U (Fin n) (E (V v))) (hj : ∀ v, ICv.good S (j v))
    (ij : ∀ᶠ v in cofinite, intPair (O (V v)) (j v))
    (D : ∀ v, Subgroup (U (Fin n) (E (V v)))) (K : ∀ v, Subgroup ↥(D v))
    (hd : ∀ v, Chart (coeV (V v)) S (fun g => (d g).val) σ (j v) (D v))
    (hk : ∀ v, ∀ x : D v, x ∈ K v ↔ intPair (O (V v)) x.val) :
    let A := Original V hH
    let C := fun v => cut (A v) (O (V v))
    let X := Restricted (fun v => ↥(A v)) C
    let Y := Restricted (fun v => ↥(D v)) K
    ∃ (u : ∀ v, A v ≃ₜ* D v) (w : X ≃ₜ* Y),
      (∀ x v, w x v = u v (x v)) ∧
      (∀ᶠ v in cofinite, ∀ x, x ∈ C v ↔ u v x ∈ K v) ∧
      (∀ v (x : H) (a : A v), a.val = ICv.mp (coeV (V v)) x.val ↔
        (u v a).val = j v * ICv.mp (coeV (V v)) (t x).val * (j v)⁻¹) ∧
      ∀ x : X, (∃ a : H, (∀ i j, ∃ b : F, algebraMap F (B F) b = a.val.val i j) ∧
        ∀ v, (x v).val = ICv.mp (coeV (V v)) a.val) ↔
      @RatChart F (Place F) (Fin n) _ _ _ Q (fun v => E (V v)) (fun v => inferInstance) (fun v => coeV (V v)) d σ j (fun v => (w x v).val) := by
  classical
  intro A C X Y
  obtain ⟨c,hc⟩ := getFrame p ho hq st (d := fun g => (d g).val) (ld.comp Subtype.val)
    (fun g => (d g).property) hs hm
  have fw := hf
  have bw := hb
  unfold SepPoly at fw bw
  choose f sf rf using fw
  choose b sb rb using bw
  have ff : Realizes f t := fun x => funext fun z => rf z x
  have bb : Realizes b t.symm := fun x => funext fun z => rb z x
  choose u hu using fun v => atPlace p ho hH hQ hq hc t f b ff bb sf sb
    (liftsOfTwist t eq) (coeV (V v)) (j v) (hj v) (D v) (hd v)
  have levels : ∀ᶠ v in cofinite, ∀ x, x ∈ C v ↔ u v x ∈ K v := by
    filter_upwards [ij,integralAlmost (ZMod p) V hv f,integralAlmost (ZMod p) V hv b] with v h a z x
    exact ((hu v).2 _ a z h x).trans (hk v _).symm
  obtain ⟨w,hw⟩ := productEquiv _ (fun v => ↥(A v)) (fun v => ↥(D v)) C K u levels
  refine ⟨u,w,hw,levels,fun v => (hu v).1,?_⟩
  intro x
  rw [@ratChart_iff F (Place F) (Fin n) _ _ _ σ S Q (fun v => E (V v)) (fun v => inferInstance) (fun v => coeV (V v)) hq d j (fun v => (w x v).val) hj (fun v => ((hd v _).mp (w x v).property).1)]
  have rat (a : H) := givenRational t hf hb (fun g x => tw (fun g => (d g).val) σ g x) eq a
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨t a,(rat a).mp ha,fun v => ?_⟩
    rw [hw]
    exact ((hu v).1 a (x v)).mp (he v)
  · rintro ⟨a,ha,he⟩
    obtain ⟨z,rfl⟩ := t.surjective a
    refine ⟨z,(rat z).mpr ha,fun v => ((hu v).1 z (x v)).mpr ?_⟩
    rw [← hw]
    exact he v
#print axioms adelicForms
end LiuGlobalTransfer.Form
