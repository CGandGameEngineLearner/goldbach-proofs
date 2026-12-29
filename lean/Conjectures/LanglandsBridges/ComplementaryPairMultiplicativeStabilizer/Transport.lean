import Conjectures.LanglandsBridges.ComplementaryPairMultiplicativeStabilizer.Coordinates

section
/- Transport matrices and the coordinate algebra in the same direction:
   a coordinate at (i,j) is renamed to the coordinate at (e i,e j). -/

noncomputable section
namespace CPMS.Reindex

variable {a b : I → H} {e : Equiv.Perm I} {k S : Type} [Field k] [CommRing S]

def mat (e : Equiv.Perm I) (S : Type) [CommRing S] : M S ≃ₐ[S] M S :=
  Matrix.reindexAlgEquiv S S e

def pairs (e : Equiv.Perm I) : Equiv.Perm (I × I) := Equiv.prodCongr e e

def pol (e : Equiv.Perm I) (k : Type) [Field k] : R k ≃ₐ[k] R k :=
  MvPolynomial.renameEquiv k (pairs e)

theorem mat_apply (e : Equiv.Perm I) (g : M S) (i j : I) : mat e S g (e i) (e j) = g i j := by
  change g (e.symm (e i)) (e.symm (e j)) = g i j
  rw [e.symm_apply_apply, e.symm_apply_apply]

theorem mat_ext {U : Type} (e : Equiv.Perm I) {g h : M U}
    (he : ∀ i j, g (e i) (e j) = h (e i) (e j)) : g = h := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  exact he i j

theorem coord_mat (e : Equiv.Perm I) (g : M S) :
    coord (mat e S g) ∘ pairs e = coord g := by
  funext p
  exact mat_apply e g p.1 p.2

theorem mat_diag (e : Equiv.Perm I) {v v' : I → S} (h : ∀ i, v' (e i) = v i) :
    mat e S (Matrix.diagonal v) = Matrix.diagonal v' := by
  apply mat_ext e
  intro i j
  simp only [mat_apply, Matrix.diagonal_apply, h, e.injective.eq_iff]

theorem mat_tor (he : ∀ i, b (e i) = a i) (r : H) (z : S) :
    mat e S (tor a r z) = tor b r z := by
  apply mat_diag
  intro i
  rw [he]

theorem mat_X (he : ∀ i, b (e i) = a i) (r : H) (z : k) :
    mat e k (X k a r z) = X k b r z := by
  unfold X
  rw [map_add, map_one]
  congr 1
  apply mat_ext e
  intro i j
  rw [mat_apply, Matrix.of_apply, Matrix.of_apply, he, he]

theorem mat_G (he : ∀ i, b (e i) = a i) {g : M k} (hg : g ∈ G k a) :
    mat e k g ∈ G k b := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨r, hr, z, rfl⟩ := hx
    exact Submonoid.subset_closure ⟨r, hr, z, mat_X he r z⟩
  | one => rw [map_one]; exact (G k b).one_mem
  | mul x y _ _ hx hy => rw [map_mul]; exact (G k b).mul_mem hx hy

theorem mat_G_iff (he : ∀ i, b (e i) = a i) (g : M k) :
    mat e k g ∈ G k b ↔ g ∈ G k a := by
  refine ⟨fun h => ?_, mat_G he⟩
  have hi : ∀ i, a (e.symm i) = b i := by
    intro i
    rw [← he (e.symm i), e.apply_symm_apply]
  have hin : (mat e k).symm (mat e k g) ∈ G k a := mat_G hi h
  rwa [AlgEquiv.symm_apply_apply] at hin

theorem pol_apply (e : Equiv.Perm I) (f : R k) :
    pol e k f = MvPolynomial.rename (pairs e) f := rfl

theorem eval_pol (e : Equiv.Perm I) (g : M k) (f : R k) :
    MvPolynomial.eval (coord (mat e k g)) (pol e k f) = MvPolynomial.eval (coord g) f := by
  rw [pol_apply, MvPolynomial.eval_rename, coord_mat]

theorem eval₂_pol [Algebra k S] (e : Equiv.Perm I) (g : M S) (f : R k) :
    MvPolynomial.eval₂Hom (algebraMap k S) (coord (mat e S g)) (pol e k f) =
      MvPolynomial.eval₂Hom (algebraMap k S) (coord g) f := by
  rw [pol_apply, MvPolynomial.eval₂Hom_rename, coord_mat]

end CPMS.Reindex
end
end

section
/- The intersection of evaluation kernels and each family of additional
   generators are carried along by the coordinate algebra equivalence. -/

noncomputable section
namespace CPMS.Reindex

variable {a b : I → H} {e : Equiv.Perm I} {k : Type} [Field k]

theorem in_J (a : I → H) (f : R k) :
    f ∈ J k a ↔ ∀ g : M k, g ∈ G k a → MvPolynomial.eval (coord g) f = 0 := by
  rw [J, Ideal.mem_iInf]
  exact ⟨fun h g hg => RingHom.mem_ker.mp (h ⟨g, hg⟩),
    fun h g => RingHom.mem_ker.mpr (h g.val g.property)⟩

theorem map_J (k : Type) [Field k] (he : ∀ i, b (e i) = a i) :
    (J k a).map (pol e k) = J k b := by
  have h : (J k b).comap (pol e k) = J k a := by
    ext f
    rw [Ideal.mem_comap, in_J, in_J, (mat e k).surjective.forall]
    simp only [mat_G_iff he, eval_pol]
  rw [← h, Ideal.map_comap_of_surjective _ (pol e k).surjective]

theorem w_at (k : Type) [Field k] (he : ∀ i, b (e i) = a i) (i : I) :
    w k b (e i) = w k a i := by
  simp only [w, he]

theorem pol_u (k : Type) [Field k] (he : ∀ i, b (e i) = a i) (i : I) :
    pol e k (u k a i) = u k b (e i) := by
  unfold u
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp e
    (fun j => (MvPolynomial.X (e i, j) : R k) * MvPolynomial.C (w k b j)))
  apply Finset.sum_congr rfl
  intro j _
  rw [pol_apply, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C, w_at k he]
  rfl

theorem image_range_of_equiv {α V : Type} (φ : V → V) (t : α ≃ α) (f g : α → V)
    (h : ∀ i, φ (f i) = g (t i)) : φ '' Set.range f = Set.range g := by
  have he : φ ∘ f = g ∘ t := by funext i; exact h i
  rw [← Set.range_comp, he, t.surjective.range_comp]

theorem pol_C (e : Equiv.Perm I) (c : k) :
    pol e k (MvPolynomial.C c) = MvPolynomial.C c := by
  rw [pol_apply, MvPolynomial.rename_C]

theorem map_A (k : Type) [Field k] (he : ∀ i, b (e i) = a i) :
    (A k a).map (pol e k) = A k b := by
  rw [A, A, Ideal.map_sup, map_J k he, Ideal.map_span]
  congr 2
  apply image_range_of_equiv _ e
  intro i
  rw [map_sub, pol_u k he, pol_C, w_at k he]

theorem map_B (k : Type) [Field k] (he : ∀ i, b (e i) = a i) :
    (B k a).map (pol e k) = B k b := by
  rw [B, B, Ideal.map_sup, map_J k he, Ideal.map_span]
  congr 2
  apply image_range_of_equiv _ (pairs e)
  rintro ⟨i, j⟩
  change pol e k (u k a i * MvPolynomial.C (w k a j) - u k a j * MvPolynomial.C (w k a i)) =
    u k b (e i) * MvPolynomial.C (w k b (e j)) - u k b (e j) * MvPolynomial.C (w k b (e i))
  simp only [map_sub, map_mul, pol_u k he, pol_C, w_at k he]

theorem pol_mem {P Q : Ideal (R k)} (h : P.map (pol e k) = Q) (f : R k) :
    pol e k f ∈ Q ↔ f ∈ P := by
  rw [← h, Ideal.mem_map_iff_of_surjective _ (pol e k).surjective]
  exact ⟨fun ⟨x, hx, he⟩ => (pol e k).injective he ▸ hx, fun hf => ⟨f, hf, rfl⟩⟩

theorem radical (he : ∀ i, b (e i) = a i) (h : (B k a).radical = A k a) :
    (B k b).radical = A k b := by
  ext f
  obtain ⟨f, rfl⟩ := (pol e k).surjective f
  rw [pol_mem (map_A k he), ← h, Ideal.mem_radical_iff, Ideal.mem_radical_iff]
  simp only [← map_pow, pol_mem (map_B k he)]

theorem dimension (k : Type) [Field k] (he : ∀ i, b (e i) = a i) :
    ringKrullDim (R k ⧸ A k a) = ringKrullDim (R k ⧸ A k b) := by
  exact ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientEquivAlg _ _ (pol e k) (map_A k he).symm).toRingEquiv

theorem pt_iff {P Q : Ideal (R k)} (h : P.map (pol e k) = Q)
    {S : Type} [CommRing S] [Algebra k S] (g : M S) :
    pt k Q (mat e S g) ↔ pt k P g := by
  unfold pt
  rw [(pol e k).surjective.forall]
  simp only [pol_mem h, eval₂_pol]

end CPMS.Reindex
end
end

section
/- Reindex the formal coordinate derivatives and the sum over coordinates,
   then transport the full span appearing in the frozen definition. -/

noncomputable section
namespace CPMS.Reindex

variable {e : Equiv.Perm I} {k : Type} [Field k] {P Q : Ideal (R k)}

theorem derivative (e : Equiv.Perm I) (f : R k) (p : I × I) :
    MvPolynomial.eval (coord (1 : M k))
      (MvPolynomial.pderiv (pairs e p) (pol e k f)) =
    MvPolynomial.eval (coord (1 : M k)) (MvPolynomial.pderiv p f) := by
  have he := eval_pol e (1 : M k) (MvPolynomial.pderiv p f)
  rw [map_one] at he
  rw [pol_apply, MvPolynomial.pderiv_rename (pairs e).injective]
  exact he

theorem differential (e : Equiv.Perm I) (f : R k) (Y : M k) :
    (∑ p : I × I, MvPolynomial.eval (coord (1 : M k))
      (MvPolynomial.pderiv p (pol e k f)) * coord (mat e k Y) p) =
    ∑ p : I × I, MvPolynomial.eval (coord (1 : M k))
      (MvPolynomial.pderiv p f) * coord Y p := by
  refine (Equiv.sum_comp (pairs e) (fun p : I × I =>
    MvPolynomial.eval (coord (1 : M k)) (MvPolynomial.pderiv p (pol e k f)) *
    coord (mat e k Y) p)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro p _
  rw [derivative, show coord (mat e k Y) (pairs e p) = coord Y p from
    congrFun (coord_mat e Y) p]

theorem test_iff (h : P.map (pol e k) = Q) (Y : M k) :
    (∀ f ∈ Q, (∑ p : I × I, MvPolynomial.eval (coord (1 : M k))
      (MvPolynomial.pderiv p f) * coord (mat e k Y) p) = 0) ↔
    ∀ f ∈ P, (∑ p : I × I, MvPolynomial.eval (coord (1 : M k))
      (MvPolynomial.pderiv p f) * coord Y p) = 0 := by
  rw [(pol e k).surjective.forall]
  simp only [pol_mem h, differential]

theorem map_tang (h : P.map (pol e k) = Q) :
    (tang k P).map (mat e k).toLinearEquiv.toLinearMap = tang k Q := by
  rw [tang, tang, Submodule.map_span]
  apply congrArg (Submodule.span k)
  ext Y
  obtain ⟨Y, rfl⟩ := (mat e k).surjective Y
  constructor
  · rintro ⟨Z, hZ, he⟩
    have : Z = Y := (mat e k).injective he
    subst Z
    exact (test_iff h Y).mpr hZ
  · exact fun hY => ⟨Y, (test_iff h Y).mp hY, rfl⟩

theorem tang_iff (h : P.map (pol e k) = Q) (Y : M k) :
    mat e k Y ∈ tang k Q ↔ Y ∈ tang k P := by
  rw [← map_tang h, Submodule.mem_map]
  constructor
  · rintro ⟨Z, hZ, he⟩
    have : Z = Y := (mat e k).injective he
    exact this ▸ hZ
  · exact fun hY => ⟨Y, hY, rfl⟩

theorem finrank_tang (h : P.map (pol e k) = Q) :
    Module.finrank k ↥(tang k P) = Module.finrank k ↥(tang k Q) :=
  ((mat e k).toLinearEquiv.ofSubmodules _ _ (map_tang h)).finrank_eq

end CPMS.Reindex
end
end

section
/- Reindexing also transports uniqueness over every commutative k-algebra.
   The scalar coordinate of the decomposing pair is fixed. -/

noncomputable section
namespace CPMS
namespace Reindex

variable {a b : I → H} {e : Equiv.Perm I} {k : Type} [Field k]

theorem unique_iff (k : Type) [Field k] (he : ∀ i, b (e i) = a i)
    {S : Type} [CommRing S] [Algebra k S] (r : H) (g : M S) :
    (∃! p : S × M S, p.1 ^ 2 = 1 ∧ pt k (A k a) p.2 ∧ tor a r p.1 * p.2 = g) ↔
    ∃! p : S × M S, p.1 ^ 2 = 1 ∧ pt k (A k b) p.2 ∧ tor b r p.1 * p.2 = mat e S g := by
  apply (Equiv.prodCongr (Equiv.refl S) (mat e S).toEquiv).existsUnique_congr
  intro p
  change (p.1 ^ 2 = 1 ∧ pt k (A k a) p.2 ∧ tor a r p.1 * p.2 = g) ↔
    (p.1 ^ 2 = 1 ∧ pt k (A k b) (mat e S p.2) ∧
      tor b r p.1 * mat e S p.2 = mat e S g)
  rw [pt_iff (map_A k he), ← mat_tor he, ← map_mul, (mat e S).injective.eq_iff]

theorem torus (he : ∀ i, b (e i) = a i) (h : TorusResult k a) : TorusResult k b := by
  intro r hr hd
  specialize h r hr hd
  let Y : M k := Matrix.diagonal (fun i => if dot r (a i) = 0 then 0 else 1)
  let Z : M k := Matrix.diagonal (fun i => if dot r (b i) = 0 then 0 else 1)
  have hY : mat e k Y = Z := by
    apply mat_diag
    intro i
    rw [he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Z ∈ tang k (B k b)
    rw [← hY, tang_iff (map_B k he)]
    exact h.1
  · change Z ∉ tang k (A k b)
    rw [← hY, tang_iff (map_A k he)]
    exact h.2.1
  · change Z * Z = Z
    rw [← hY, ← map_mul]
    exact congrArg (mat e k) h.2.2.1
  · intro S _ _ g
    obtain ⟨g, rfl⟩ := (mat e S).surjective g
    rw [pt_iff (map_B k he), ← unique_iff k he r g]
    exact h.2.2.2 S g

theorem transfer (he : ∀ i, b (e i) = a i) (h : Result k a) : Result k b :=
  ⟨radical he h.1, (dimension k he).symm.trans h.2.1,
    (finrank_tang (map_A k he)).symm.trans h.2.2.1, torus he h.2.2.2⟩

theorem from_canonical (a : I → H) (hi : Function.Injective a)
    (ha : ∀ x, x ∈ Set.range a ↔ rt x ∧ x 6 + x 7 = 2) :
    ∃ e : Equiv.Perm I, ∀ i, a (e i) = canonical i := by
  have h : ∀ i : I, ∃ j, a j = canonical i :=
    fun i => (ha _).mpr ((canonical_range _).mp ⟨i, rfl⟩)
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i j hij
    apply canonical_injective
    rw [← hf, ← hf, hij]
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi'⟩ := (canonical_range _).mpr ((ha _).mp ⟨j, rfl⟩)
    exact ⟨i, hi ((hf i).trans hi')⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

end Reindex

theorem reindex_result {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    (hc : Result k canonical) (a : I → H) (hi : Function.Injective a)
    (ha : ∀ x, x ∈ Set.range a ↔ rt x ∧ x 6 + x 7 = 2) : Result k a := by
  obtain ⟨e, he⟩ := Reindex.from_canonical a hi ha
  exact Reindex.transfer he hc

end CPMS
end
end
