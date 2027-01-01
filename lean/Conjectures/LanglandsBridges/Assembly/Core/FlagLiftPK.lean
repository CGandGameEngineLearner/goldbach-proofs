import Conjectures.LanglandsBridges.Assembly.Core.AdelicPK
import Conjectures.LanglandsBridges.V22Part3HyperspecialConstantTerm

/-! Local-to-adelic interface for liuxiv:2612.0205v3, Lemma 2.3(1) and
Proposition 2.4. The trivial quotient below is used *only* to project out
the local factorization in V22Part3HyperspecialConstantTerm, not to model
an actual Levi or claim Satake compatibility. -/

open Conjectures.LanglandsBridges
namespace LiuSynthesis

/-- Each finite-stage flag has a lift inside K. The limiting condition is
required only for points contained in every stage. -/
def FlagLiftAt {A : Type} [Group A] [TopologicalSpace A] (K P : Subgroup A) : Prop :=
  ∀ g : A, ∃ flag : ℕ → Set A,
    (∀ n, IsClosed (flag n)) ∧ (∀ n, flag (n+1) ⊆ flag n) ∧
    ((K : Set A) ∩ flag 0).Nonempty ∧
    (∀ n, ((K : Set A) ∩ flag n).Nonempty → ((K : Set A) ∩ flag (n+1)).Nonempty) ∧
    ∀ k ∈ K, (∀ n, k ∈ flag n) → g * k⁻¹ ∈ P

theorem FlagLiftAt.factor {A : Type} [Group A] [TopologicalSpace A]
    {K P : Subgroup A} (lift : FlagLiftAt K P) (hc : IsCompact (K : Set A))
    (closed : IsClosed (P : Set A)) (g : A) : ∃ h ∈ P, h⁻¹ * g ∈ K := by
  classical
  choose flag hclosed hsub hzero hnext hlim using lift
  let J := K.comap P.subtype
  have compactJ : IsCompact (J : Set P) := closed.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  -- With trivial projection all fibre lifts are constant, so no extra
  -- surjectivity or compactness of a genuine Levi fibre needs to be assumed.
  have fac := (V22Part3HyperspecialConstantTerm A P Unit K ⊤ P.subtype
    1 1 flag (fun _ _ => Set.univ) false ⊤
    Subtype.val_injective (fun _ => Subsingleton.elim _ _) hc compactJ
    (fun a => ⟨⟨hclosed a, hsub a, hzero a, hnext a⟩,
      fun k hk hall => ⟨⟨_, hlim a k hk hall⟩, rfl⟩⟩)
    (fun _ _ => Subgroup.mem_top _)
    (fun _ _ => ⟨⟨fun _ => isClosed_univ, fun _ => Set.Subset.rfl,
      ⟨1, J.one_mem, Set.mem_univ _⟩, fun _ h => h⟩, fun _ _ _ => Subsingleton.elim _ _⟩)
    (by simp)).1 g
  obtain ⟨p, k, hk, rfl⟩ := fac
  exact ⟨p.val, p.property, by simpa using hk⟩

/-- A compatible tower of flag reductions supplies the closed test sets. Lifting
is needed only on K; neither convergence of chosen lifts nor a pre-existing
factorization witness is an input. -/
theorem FlagLiftAt.ofReductions {A : Type} [Group A] [TopologicalSpace A]
    {K P : Subgroup A} (X : ℕ → Type) [∀ n, TopologicalSpace (X n)] [∀ n, T1Space (X n)]
    (f : ∀ n, A → X n) (down : ∀ n, X (n+1) → X n)
    (loc : ∀ n, Continuous (f n)) (compat : ∀ n g, down n (f (n+1) g) = f n g)
    (start : ∀ g, ∃ k ∈ K, f 0 k = f 0 g)
    (lift : ∀ g n, ∀ k ∈ K, f n k = f n g → ∃ k' ∈ K, f (n+1) k' = f (n+1) g)
    (sep : ∀ g, ∀ k ∈ K, (∀ n, f n k = f n g) → g * k⁻¹ ∈ P) : FlagLiftAt K P := by
  intro g
  refine ⟨fun n => {k | f n k = f n g}, fun n => (isClosed_singleton (x := f n g)).preimage (loc n),
    ?_, ?_, ?_, sep g⟩
  · intro n k hk
    change f (n+1) k = f (n+1) g at hk
    exact (compat n k).symm.trans ((congrArg (down n) hk).trans (compat n g))
  · obtain ⟨k,hk,he⟩ := start g
    exact ⟨k,hk,he⟩
  · rintro n ⟨k,hk,he⟩
    obtain ⟨k',hk',he'⟩ := lift g n k hk he
    exact ⟨k',hk',he'⟩

variable {I : Type} (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  (K : ∀ i, Subgroup (G i)) [DecidableEq I] (P : Subgroup (Adeles G K)) (U : Set I)

theorem flagLiftLocalPK
    (hc : ∀ v ∈ U, IsCompact (K v : Set (G v)))
    (closed : ∀ v ∈ U, IsClosed (P.comap (RestrictedProduct.mulSingleMonoidHom K v) : Set (G v)))
    (lifts : ∀ v ∈ U, FlagLiftAt (K v) (P.comap (RestrictedProduct.mulSingleMonoidHom K v))) :
    LocalPK G K P U := by
  intro v hv a
  exact (lifts v hv).factor (hc v hv) (closed v hv) a

theorem flagLiftAdelicPK
    (hc : ∀ v ∈ U, IsCompact (K v : Set (G v)))
    (closed : ∀ v ∈ U, IsClosed (P.comap (RestrictedProduct.mulSingleMonoidHom K v) : Set (G v)))
    (lifts : ∀ v ∈ U, FlagLiftAt (K v) (P.comap (RestrictedProduct.mulSingleMonoidHom K v)))
    (g : Adeles G K) :
    ∃ (p : P) (c : Adeles G K) (k : level G K U), g = p.val * c * k.val ∧
      ∀ i ∈ U, c i = 1 :=
  adelicPK G K P U (flagLiftLocalPK G K P U hc closed lifts) g

#print axioms FlagLiftAt.factor
#print axioms FlagLiftAt.ofReductions
#print axioms flagLiftLocalPK
#print axioms flagLiftAdelicPK
end LiuSynthesis
