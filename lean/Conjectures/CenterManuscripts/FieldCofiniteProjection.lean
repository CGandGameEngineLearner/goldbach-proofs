import Mathlib

/- In any Noetherian algebra of dimension at most one, only finitely many
levels of one coordinate contain a whole component. At every other level,
the second coordinate takes only finitely many values, even when points
are evaluated in an extension field. -/
namespace ThinProjection

variable {K R : Type} [Field K] [CommRing R]

lemma exceptional (c : K →+* R) (r : R) (S : Set (Ideal R)) (fin : S.Finite)
    (pr : ∀ I ∈ S, I.IsPrime) :
    {x | ∃ I ∈ S, r - c x ∈ I}.Finite := by
  have h (I : Ideal R) (hi : I ∈ S) : {x | r - c x ∈ I}.Subsingleton := by
    have : I.IsPrime := pr I hi
    intro x hx y hy
    apply ((Ideal.Quotient.mk I).comp c).injective
    have e := Ideal.Quotient.eq_zero_iff_mem.mpr (show r - c x ∈ I from hx)
    have f := Ideal.Quotient.eq_zero_iff_mem.mpr (show r - c y ∈ I from hy)
    rw [map_sub,sub_eq_zero] at e f
    exact e.symm.trans f
  exact (fin.biUnion (fun I hi => (h I hi).finite)).subset
    fun _ ⟨I,hi,e⟩ => Set.mem_iUnion₂.mpr ⟨I,hi,e⟩

theorem sparse [Infinite K] [IsNoetherianRing R] (c : K →+* R) (p q : R)
    (hd : ringKrullDim R ≤ 1) (T : Set (K × K))
    (point : ∀ z ∈ T, ∃ I : Ideal R, I.IsPrime ∧ p - c z.1 ∈ I ∧ q - c z.2 ∈ I) :
    Tᶜ.Infinite := by
  intro hf
  have e := exceptional c p (minimalPrimes R) (minimalPrimes.finite_of_isNoetherianRing R)
    (fun _ hi => hi.1.1)
  obtain ⟨x,hx⟩ := (e.union (hf.image Prod.fst)).exists_notMem
  let J := Ideal.span {p - c x}
  have f := exceptional c q J.minimalPrimes (Ideal.finite_minimalPrimes_of_isNoetherianRing R J)
    (fun _ hi => hi.1.1)
  obtain ⟨y,hy⟩ := f.exists_notMem
  have ht : (x,y) ∈ T := by
    by_contra bad
    exact hx (Or.inr ⟨(x,y),bad,rfl⟩)
  obtain ⟨I,hi,px,qy⟩ := point _ ht
  have le : J ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr px)
  obtain ⟨P,hp,hpi⟩ := Ideal.exists_minimalPrimes_le le
  have h : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr (by simpa using hd)
  rcases Ring.krullDimLE_one_iff.mp h P hp.1.1 with v | m
  · exact hx (Or.inl ⟨P,v,hp.1.2 (Ideal.subset_span (Set.mem_singleton _))⟩)
  · exact hy ⟨I,m.eq_of_le hi.ne_top hpi ▸ hp,qy⟩

open MvPolynomial
lemma lift {L : Type} [Field L] (i : K →+* L) {n : ℕ} (u : Fin n → K)
    (p : MvPolynomial (Fin n) K) :
    eval (i ∘ u) (MvPolynomial.map i p) = i (eval u p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j h => simp [h]

end ThinProjection

theorem Conjectures.CenterManuscripts.FieldCofiniteProjection : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (F : Set (MvPolynomial (Fin n) K)) (p q : MvPolynomial (Fin n) K), let L := AlgebraicClosure K; let J := Ideal.span ((MvPolynomial.map (algebraMap K L)) '' F); let V := {u : Fin n → K | ∀ f ∈ F, MvPolynomial.eval u f = 0}; let π := fun u : Fin n → K => (MvPolynomial.eval u p, MvPolynomial.eval u q); ringKrullDim (MvPolynomial (Fin n) L ⧸ J) ≤ 1 → (Set.range (fun u : V => π u.val))ᶜ.Infinite) := by
  classical
  intro K hK nf n F p q L J V π hd
  let i := algebraMap K L
  let f := MvPolynomial.map (σ := Fin n) i
  let g := Ideal.Quotient.mk J
  let c := g.comp (MvPolynomial.C.comp i)
  apply ThinProjection.sparse c (g (f p)) (g (f q)) hd
  rintro _ ⟨⟨u,hu⟩,rfl⟩
  let e := MvPolynomial.eval (i ∘ u)
  have le : J ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    exact RingHom.mem_ker.mpr ((ThinProjection.lift i u r).trans ((congrArg i (hu r hr)).trans (map_zero _)))
  let w := Ideal.Quotient.lift J e (fun _ h => RingHom.mem_ker.mp (le h))
  have eq (r : MvPolynomial (Fin n) K) : g (f r) - c (MvPolynomial.eval u r) ∈ RingHom.ker w := by
    apply RingHom.mem_ker.mpr
    rw [map_sub,sub_eq_zero]
    change e (f r) = e (MvPolynomial.C _)
    exact (ThinProjection.lift i u r).trans (MvPolynomial.eval_C _).symm
  exact ⟨_,RingHom.ker_isPrime w,eq p,eq q⟩
