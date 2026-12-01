import Lib.Shimura.WeakNeron.ProperTorsion.Criterion
import Lib.Shimura.WeakNeron.ProperTorsion.ArcProper
import Lib.Shimura.WeakNeron.ProperTorsion.Arcs.Dichotomy

/-! # The loss of one torsion exponent from a nontrivial cocharacter

A quotient by a torus of positive rank has smaller dimension. Induction therefore
bounds the torsion on the quotient even when the quotient is itself nonproper.
This requires only quotients by a single cocharacter image. -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion

/-- Quotient by the torus image of a nontrivial cocharacter. The image suffices
here, so the lattice and the quotient may be chosen anew at each step. -/
def CocharacterQuotient : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Over (Spec (.of k))) [GrpObj G], SmConn G →
    (∃ f : Gm (Spec (.of k)) ⟶ G, IsMonHom f ∧ f ≠ 1) →
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (B : Over (Spec (.of k))) (_ : GrpObj B) (i : splitTorus (Spec (.of k)) X ⟶ G) (q : G ⟶ B),
      IsQuot i q ∧ 0 < Module.finrank ℤ X

theorem exists_lift_point {k : Type} [Field k] [IsAlgClosed k] {G B : Over (Spec (.of k))} (q : G ⟶ B)
    [LocallyOfFiniteType q.left] [QuasiCompact q.left] [Surjective q.left] (y : 𝟙_ (Over (Spec (.of k))) ⟶ B) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ G, x ≫ q = y := by
  let x : Spec (.of k) ⟶ B.left := y.left
  have : CompactSpace ↥(pullback q.left x) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd q.left x)
  obtain ⟨p, -⟩ := (pullback.snd q.left x).surjective (default : PrimeSpectrum k)
  obtain ⟨z, -, hz⟩ := isClosed_univ.exists_closed_singleton (X := ↥(pullback q.left x)) ⟨p, trivial⟩
  have e : (pointOfClosedPoint (pullback.snd q.left x) z hz ≫ pullback.fst q.left x) ≫ q.left = x := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp]
  refine ⟨Over.homMk (pointOfClosedPoint (pullback.snd q.left x) z hz ≫ pullback.fst q.left x) ?_, ?_⟩
  · rw [← Over.w q, ← Category.assoc]
    exact (congrArg (· ≫ B.hom) e).trans (Over.w y)
  · exact Over.OverMorphism.ext e

theorem isMonHom_id_pow {S : Scheme.{0}} (B : Over S) [GrpObj B] [IsCommMonObj B] (n : ℕ) :
    IsMonHom ((𝟙 B) ^ n : B ⟶ B) := by
  induction n with
  | zero => rw [pow_zero, Hom.one_def]; infer_instance
  | succ n ih => rw [pow_succ]; exact inferInstanceAs (IsMonHom (lift ((𝟙 B) ^ n) (𝟙 B) ≫ μ[B]))

private theorem exists_cocharacter_of_nonproper {k : Type} [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (G : Over (Spec (.of k))) [GrpObj G]
    (hG : SmConn G) (hp : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ G, ∃ x, x ^ p = y)
    (hpr : ¬ IsProper G.hom) : ∃ f : Gm (Spec (.of k)) ⟶ G, IsMonHom f ∧ f ≠ 1 := by
  obtain ⟨hc, hsm, hsep, hqc, hgc⟩ := id hG
  have : ConnectedSpace G.left := GeometricallyConnected.connectedSpace_of_subsingleton G.hom
  have : IsIntegral G.left := isIntegral_of_smooth_field_of_connectedSpace G.hom
  have ep (x : 𝟙_ (Over (Spec (.of k))) ⟶ G) : x ≫ ((𝟙 G) ^ p) = x ^ p := by
    rw [MonObj.comp_pow, Category.comp_id]
  have hf := finite_ker_of_surjective_points k G hG ((𝟙 G) ^ p) (isMonHom_id_pow G p)
    (fun y => (hp y).imp fun x h => (ep x).trans h)
  have : Finite {x : 𝟙_ (Over (Spec (.of k))) ⟶ G // x ^ p = 1} := by simpa only [ep] using hf
  by_contra hn
  apply hpr
  apply isProper_of_arcs k G hsep inferInstance hqc
  intro a ha
  by_contra he
  rcases infinite_torsion_or_cocharacter k p G hG a ha he with h | h
  · exact not_finite {x : 𝟙_ (Over (Spec (.of k))) ⟶ G // x ^ p = 1}
  · exact hn h

theorem divisible_torsion_bound (quotient : CocharacterQuotient) (degree : AbelianTorsionDegree)
    {k : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (m : ℕ)
    (hm : (m : k) ≠ 0) (g : ℕ) (G : Over (Spec (.of k))) [GrpObj G]
    (hG : SmConn G) (hg : SmoothOfRelativeDimension g G.hom)
    (hp : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ G, ∃ x, x ^ p = y)
    (s : Finset (𝟙_ (Over (Spec (.of k))) ⟶ G)) (hs : ∀ x ∈ s, x ^ m = 1) :
    s.card ≤ m ^ (2 * g) ∧ (¬ IsProper G.hom → m * s.card ≤ m ^ (2 * g)) := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => hm (by rw [h, Nat.cast_zero])
  induction g using Nat.strong_induction_on generalizing G with
  | ind g ih =>
    by_cases hpr : IsProper G.hom
    · exact ⟨degree k G hG hpr g hg m hm s hs, fun hn => (hn hpr).elim⟩
    · obtain ⟨X, _, _, _, B, _, i, q, hq, hr⟩ :=
        quotient k G hG (exists_cocharacter_of_nonproper p G hG hp hpr)
      obtain ⟨hi, hqm, hf, hsu, ha, hk, hB⟩ := id hq
      have := hB.2.1
      have := hB.2.2.2.2
      have : ConnectedSpace B.left := GeometricallyConnected.connectedSpace_of_subsingleton B.hom
      obtain ⟨a, da⟩ := exists_dim_of_preconnected B.hom (Classical.arbitrary _)
      have dim := dim_eq_add (IsLocalRing.closedPoint k) hq hg da
      have := smooth_proj hq
      have pB (y : 𝟙_ (Over (Spec (.of k))) ⟶ B) : ∃ x, x ^ p = y := by
        obtain ⟨v, rfl⟩ := exists_lift_point q y
        obtain ⟨u, rfl⟩ := hp v
        exact ⟨u ≫ q, by rw [MonObj.pow_comp]⟩
      let t := s.image (· ≫ q)
      have ht : ∀ y ∈ t, y ^ m = 1 := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [← MonObj.pow_comp, hs x hx, MonObj.one_comp]
      have hb := (ih a (by omega) B hB da pB t ht).1
      have := hG.1
      have hcard : s.card ≤ m ^ Module.finrank ℤ X * t.card := card_le_mul_card_image G X B i q hq m hm s hs
      have gain : m * s.card ≤ m ^ (2 * g) := calc
        m * s.card ≤ m * (m ^ Module.finrank ℤ X * m ^ (2 * a)) :=
          Nat.mul_le_mul_left _ (hcard.trans (Nat.mul_le_mul_left _ hb))
        _ = m ^ (1 + Module.finrank ℤ X + 2 * a) := by rw [pow_add, pow_add, pow_one, Nat.mul_assoc]
        _ ≤ m ^ (2 * g) := Nat.pow_le_pow_right hm0 (by omega)
      exact ⟨(Nat.le_mul_of_pos_left _ hm0).trans gain, fun _ => gain⟩

/-- The finite-set test with a quotient only by the image of one cocharacter at a time. -/
theorem isProper_of_many_torsion (quotient : CocharacterQuotient) (degree : AbelianTorsionDegree)
    {k : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (G : Over (Spec (.of k))) [GrpObj G] (hG : SmConn G) (g : ℕ)
    (hg : SmoothOfRelativeDimension g G.hom) (m : ℕ) (hm : (m : k) ≠ 0)
    (s : Finset (𝟙_ (Over (Spec (.of k))) ⟶ G))
    (hs : ∀ x ∈ s, x ^ m = 1) (hcard : m ^ (2 * g) < m * s.card) : IsProper G.hom := by
  classical
  obtain ⟨N, _, ν, hN, hνmon, hνci, hpdiv, hlift, -, hdim⟩ := exists_divisiblePart k p G hG
  obtain ⟨g', hg', hiso⟩ := hdim g hg
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hcop : m.Coprime p := by
    have hnd : ¬ p ∣ m := fun h => hm ((CharP.cast_eq_zero_iff k p m).mpr h)
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).mpr hnd)

  have hmono : Mono ν.left := inferInstance
  have hinj : ∀ y y' : 𝟙_ (Over (Spec (.of k))) ⟶ N, y ≫ ν = y' ≫ ν → y = y' := by
    intro y y' h
    ext1
    exact (cancel_mono ν.left).mp (by simpa using congrArg CommaMorphism.left h)

  have hlift' : ∀ x ∈ s, ∃ y : 𝟙_ (Over (Spec (.of k))) ⟶ N, y ≫ ν = x ∧ y ^ m = 1 := by
    intro x hx
    obtain ⟨y, hy⟩ := hlift x m hcop hm0 (hs x hx)
    refine ⟨y, hy, hinj _ _ ?_⟩
    rw [MonObj.pow_comp, hy, hs x hx, MonObj.one_comp]
  choose! f hf1 hf2 using hlift'
  have hfinj : Set.InjOn f s := by
    intro x hx x' hx' h; rw [← hf1 x hx, ← hf1 x' hx', h]
  obtain ⟨hb, hp⟩ := divisible_torsion_bound quotient degree p m hm g' N hN hg' hpdiv
    (s.image f) (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hf2 x hx)
  rw [Finset.card_image_of_injOn hfinj] at hb hp
  have hpt : Nonempty (𝟙_ (Over (Spec (.of k)))).left := by
    change Nonempty (Spec (.of k))
    infer_instance
  have hne : Nonempty N.left := ⟨(1 : 𝟙_ (Over (Spec (.of k))) ⟶ N).left hpt.some⟩
  have hgle : g' ≤ g := relDim_le_of_isClosedImmersion k N G ν hνci hne g g' hg hg'

  have hgg : g ≤ g' := by
    by_contra! h
    apply hcard.not_ge
    calc m * s.card ≤ m * m ^ (2 * g') := Nat.mul_le_mul_left _ hb
      _ = m ^ (2 * g' + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ m ^ (2 * g) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm0) (by omega)
  have : IsProper N.hom := by
    by_contra hn
    exact hcard.not_ge ((hp hn).trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm0) (by omega)))
  have : IsIso ν.left := by
    have := hiso hgg
    exact Functor.map_isIso (Over.forget (Spec (.of k))) ν
  have hw : G.hom = inv ν.left ≫ N.hom := by
    rw [← Over.w ν]; simp
  rw [hw]
  infer_instance

end New.WeakNeron.ProperTorsion
