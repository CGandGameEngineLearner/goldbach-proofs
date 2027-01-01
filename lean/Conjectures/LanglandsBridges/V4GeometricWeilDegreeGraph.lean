import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.Cheb
import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.Relation
import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.Graph
import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.Constants
import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.Topology
import Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph.Detect

set_option maxHeartbeats 400000 in

theorem Conjectures.LanglandsBridges.V4GeometricWeilDegreeGraph : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := Nat.card k
    let size := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let above := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) =>
      T.comap (algebraMap F L) = v.val
    let stable := fun (L : Type) [Field L] [Algebra F L]
      (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      (∀ x : L, s x ∈ T ↔ x ∈ T)
    let geom := fun (L : Type) [Field L] [Algebra F L]
      (v : P) (T : ValuationSubring L) (s : L ≃ₐ[F] L) =>
      stable L T s ∧ ∀ x ∈ T, T.valuation ((s x) ^ size v - x) < 1
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let isConstElt := fun x : E => ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x
    let deg := fun (s : G) (n : ℕ) =>
      ∀ x : E, isConstElt x → (s x) ^ (q ^ n) = x
    let isLift := fun (v : P) (s : G) =>
      ∃ T : ValuationSubring E, above E v T ∧ geom E v T s
    let S := separableClosure F E
    let A := S ≃ₐ[F] S
    let res := AlgEquiv.restrictNormalHom (F := F) (K₁ := E) S
    let geomKer := {g : G | ∀ x, isConstElt x → g x = x}
    let weil := {g : G | ∃ j, deg g j ∨ deg g⁻¹ j}
    ∃ (b : ℕ) (W : Subgroup (A × Multiplicative ℤ)),
    let i := (MonoidHom.fst A (Multiplicative ℤ)).comp W.subtype
    let d := (MonoidHom.snd A (Multiplicative ℤ)).comp W.subtype
    let D := fun w => (d w).toAdd
    0 < b ∧
    Nat.card {x : F // ∃ r : ℕ, 0 < r ∧ x ^ (q ^ r) = x} = q ^ b ∧
    (∀ g : G, ∀ n : ℕ, deg g n ↔ ∃ w : W, i w = res g ∧ (b : ℤ) * D w = n) ∧
    (∀ g : G, g ∈ weil ↔ ∃ w : W, i w = res g) ∧
    (∀ g : G, g ∈ geomKer ↔ ∃ w : W, i w = res g ∧ D w = 0) ∧
    (∀ w : W, ∃! g : G, i w = res g) ∧
    Continuous i ∧ Function.Injective i ∧ DenseRange i ∧
    (∃ φ : W, D φ = 1) ∧
    IsOpen (d.ker : Set W) ∧ IsCompact (d.ker : Set W) ∧
    (∀ m : ℕ, 0 < m → ∃ U : Set A, IsOpen U ∧ 1 ∈ U ∧
      ∀ w : W, i w ∈ U → (m : ℤ) ∣ D w) ∧
    (∀ v : P, ∀ s : G, isLift v s → ∃ w : W,
      i w = res s ∧ 0 < D w ∧ size v = (q ^ b) ^ (D w).toNat) ∧
    ∀ r : W → G, (∀ w, i w = res (r w)) →
      (∀ x y : W, r (x*y) = r x * r y) ∧ Continuous r ∧
      ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (a : G → H),
        (∀ g ∈ weil, ∀ h ∈ weil, a (g*h) = a g * a h) →
        (Continuous (fun w => a (r w)) ↔ ContinuousOn a geomKer)) := by
  classical
  intro k F _ _ _ _ _ P q size above stable geom E G c deg isLift S A res geomKer weil
  obtain ⟨R,h0,hadd,hinv,hR⟩ := DG.relation k F
  change ∀ (s : G) (m : ℕ), R s m ↔ deg s m at hR
  obtain ⟨⟨n,hn,g,hg⟩,dense,lift⟩ := DG.cheb k F
  obtain ⟨b,hb,⟨t,ht⟩,hdiv⟩ :=
    DG.lattice R hadd hinv ⟨n,hn,g,(hR _ _).mpr hg⟩
  have dv (s : G) (m : ℕ) (hs : deg s m) : b ∣ m := by
    exact_mod_cast hdiv s _ ((hR s m).mpr hs)
  have hz (m : ℕ) (h : R 1 m) : m = 0 := by
    obtain ⟨U,_,hu,hd⟩ := DG.detect k F (m+1) (by omega)
    have dvd := hd 1 m (by rw [map_one]; exact hu) ((hR 1 m).mp h)
    by_contra hne
    exact (Nat.not_succ_le_self m) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) dvd)
  obtain ⟨W,inj,eq,mem⟩ := DG.graph res (DG.resBij F).1 R h0 hadd hinv hz b hb
  let i := (MonoidHom.fst A (Multiplicative ℤ)).comp W.subtype
  let d := (MonoidHom.snd A (Multiplicative ℤ)).comp W.subtype
  let D := fun w => (d w).toAdd
  have spec (s : G) (m : ℕ) : deg s m ↔ ∃ w : W, i w = res s ∧ (b:ℤ)*D w = m := by
    rw [← hR]
    constructor
    · intro hs
      obtain ⟨j,hj⟩ := hdiv s _ hs
      obtain ⟨w,hw,hd⟩ := (eq s j).mp (by rwa [← hj])
      exact ⟨w,hw,(congrArg (fun z : ℤ => (b:ℤ)*z) hd).trans hj.symm⟩
    · rintro ⟨w,hw,h⟩
      rw [← h]
      exact (eq _ _).mpr ⟨w,hw,rfl⟩
  have sign (s : G) (j : ℤ) (h : R s j) :
      (∃ m : ℕ, j = m ∧ deg s m) ∨ (∃ m : ℕ, -j = m ∧ deg s⁻¹ m) := by
    rcases le_total 0 j with hle|hle
    · exact Or.inl ⟨j.toNat,by omega,(hR _ _).mp (by rwa [Int.toNat_of_nonneg hle])⟩
    · exact Or.inr ⟨(-j).toNat,by omega,(hR _ _).mp
        (by rw [Int.toNat_of_nonneg (by omega : 0 ≤ -j)];exact hinv _ _ h)⟩
  have hw (s : G) : s ∈ weil ↔ ∃ w : W, i w = res s := by
    constructor
    · rintro ⟨m,hm|hm⟩
      · obtain ⟨w,h,_⟩ := (spec _ _).mp hm
        exact ⟨w,h⟩
      · obtain ⟨w,h,_⟩ := (spec _ _).mp hm
        change i w = res s⁻¹ at h
        exact ⟨w⁻¹,by rw [map_inv,h,map_inv,inv_inv]⟩
    · rintro ⟨w,h⟩
      have r := (eq s (D w)).mpr ⟨w,h,rfl⟩
      rcases sign _ _ r with ⟨m,_,e⟩|⟨m,_,e⟩
      · exact ⟨m,Or.inl e⟩
      · exact ⟨m,Or.inr e⟩
  have hk (s : G) : s ∈ geomKer ↔ ∃ w : W, i w = res s ∧ D w = 0 := by
    have h : s ∈ geomKer ↔ deg s 0 := by simp only [geomKer,Set.mem_ofPred_eq,deg,pow_zero,pow_one]
    rw [h,← hR,Nat.cast_zero]
    simpa only [mul_zero] using eq s 0
  obtain ⟨uniq,cont,den,ho,hc,univ⟩ := DG.topology k F W hw hk dense inj
  obtain ⟨φ,_,hφ⟩ := (eq t 1).mp (by simpa only [mul_one] using ht)
  refine ⟨b,W,hb,DG.constants k F b hb ⟨t,(hR t b).mp ht⟩ dv dense,
    spec,hw,hk,uniq,cont,inj,den,⟨φ,hφ⟩,ho,hc,?_,?_,univ⟩
  · intro m hm
    obtain ⟨U,hU,hu,test⟩ := DG.detect k F (b*m) (Nat.mul_pos hb hm)
    refine ⟨U ∩ (fun y : A => y⁻¹) ⁻¹' U,hU.inter (hU.preimage continuous_inv),
      ⟨hu,by simpa using hu⟩,?_⟩
    intro w h
    obtain ⟨s,hs,hr⟩ := mem w
    have h' : res s ∈ U ∧ (res s)⁻¹ ∈ U := by
      change i w = res s at hs
      rw [← hs]
      exact h
    change R s ((b:ℤ) * D w) at hr
    change (m:ℤ) ∣ D w
    apply (mul_dvd_mul_iff_left (by omega : (b:ℤ) ≠ 0)).mp
    rcases sign s _ hr with ⟨j,he,hj⟩|⟨j,he,hj⟩
    · rw [he]
      exact_mod_cast test s j h'.1 hj
    · rw [← dvd_neg,he]
      exact_mod_cast test s⁻¹ j (by rw [map_inv]; exact h'.2) hj
  · intro v s hs
    obtain ⟨m,hm,he,hdeg⟩ := lift v s hs
    obtain ⟨w,hw,hD⟩ := (spec s m).mp hdeg
    have hpos : 0 < D w := by
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos (by omega : (0:ℤ) ≤ b) h
      omega
    refine ⟨w,hw,hpos,?_⟩
    change size v = q^m at he
    change size v = (q^b)^(D w).toNat
    rw [he, ← pow_mul]
    have hh : b * (D w).toNat = m := by
      apply Int.ofNat_inj.mp
      rw [Nat.cast_mul,Int.toNat_of_nonneg hpos.le,hD]
    rw [hh]
